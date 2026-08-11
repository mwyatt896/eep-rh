#!/usr/bin/env node

/*
 * Exact discovery diagnostic for stopped CAP first-passage code collisions.
 *
 * This is deliberately not part of the trusted Lean proof.  It implements
 * the same four-coordinate ring arithmetic as CAPReturnFourierModule and the
 * same twenty-two occurrence table as CAPSourceDisplacementTable, using only
 * JavaScript BigInt.  At each depth it retains one witness for every
 *
 *   (initial oriented class, exact CAP coefficient, first occurrence edge)
 *
 * triple.  This is the sufficient dynamic-programming quotient: extending a
 * word by one edge depends only on its initial class and coefficient, while a
 * collision is exactly one coefficient shared by two different first edges.
 *
 * Usage:
 *   node scripts/cap_first_passage_code_dp.mjs [maximum-depth]
 */

const MAX_DEPTH = Number.parseInt(process.argv[2] ?? "8", 10);
const MODE = process.argv[3] ?? "single";
if (!Number.isSafeInteger(MAX_DEPTH) || MAX_DEPTH < 1) {
  throw new Error("maximum-depth must be a positive safe integer");
}
if (MODE !== "single" && MODE !== "difference") {
  throw new Error("mode must be either 'single' or 'difference'");
}

const kinds = ["H", "T", "P", "F"];
const substitution = {
  H: ["H", "H", "H", "T", "P", "F", "P", "F", "P", "F"],
  T: ["H"],
  P: ["F", "H", "P", "H", "F"],
  F: ["F", "H", "P", "H", "F", "F"],
};
const relativeOrientation = {
  H: [0, 0, 4, 5, 0, 0, 2, 2, 1, 4],
  T: [0],
  P: [5, 5, 1, 0, 2],
  F: [5, 5, 1, 0, 0, 2],
};
const sourceQ = {
  H: [
    [1, 3, -3, -3], [0, 0, 0, 0], [1, 1, -3, -9],
    [1, -1, -3, -3], [0, -1, -6, -9], [2, 2, -6, -6],
    [3, 4, -3, -6], [2, 1, 0, -3], [-1, -4, -3, -6],
    [-1, 0, -3, -6],
  ],
  T: [[1, 4, 3, 6]],
  P: [
    [1, 3, -3, -3], [2, 5, 0, -3], [3, 4, -3, -6],
    [4, 8, 0, 0], [6, 9, 0, -3],
  ],
  F: [
    [1, 3, -3, -3], [2, 5, 0, -3], [3, 4, -3, -6],
    [4, 8, 0, 0], [5, 7, -3, -3], [6, 9, 0, -3],
  ],
};

const B = BigInt;
const add = (x, y) => x.map((v, i) => v + y[i]);
const sub = (x, y) => x.map((v, i) => v - y[i]);
const zero = [0n, 0n, 0n, 0n];
const isZero = (x) => x.every((coordinate) => coordinate === 0n);

// Multiplication by eta, using eta^2 = 3 eta - 1.
const inflate = ([a, b, c, d]) => [-b, a + 3n * b, -d, c + 3n * d];

// Multiplication by xi, using xi^2 = xi - 1.
const mulXi = ([a, b, c, d]) => [-c, -d, a + c, b + d];
const mulXiPow = (x, exponent) => {
  let result = x;
  for (let i = 0; i < exponent; i += 1) result = mulXi(result);
  return result;
};

const capQCoefficient = ([a0, b0, c0, d0]) => {
  const [a, b, c, d] = [B(a0), B(b0), B(c0), B(d0)];
  const firstNumerator = a + c - b - d;
  const secondNumerator = b + d;
  if (firstNumerator % 2n !== 0n || secondNumerator % 2n !== 0n) {
    throw new Error(`nonintegral Q coefficient: ${[a0, b0, c0, d0]}`);
  }
  return [firstNumerator / 2n, secondNumerator / 2n, b - a, -b];
};

const classKey = ({ kind, orientation }) => `${kind}${orientation}`;
const edgeKey = (edge) => `${classKey(edge.source)}:${edge.slot}`;
const coeffKey = (x) => x.join(",");
const stateKey = (initial, coefficient, firstEdge) =>
  `${classKey(initial)}|${coeffKey(coefficient)}|${edgeKey(firstEdge)}`;
const collisionKey = (initial, coefficient) =>
  `${classKey(initial)}|${coeffKey(coefficient)}`;

const edges = [];
const outgoing = new Map();
for (const kind of kinds) {
  for (let orientation = 0; orientation < 6; orientation += 1) {
    const source = { kind, orientation };
    const list = [];
    for (let slot = 0; slot < substitution[kind].length; slot += 1) {
      const target = {
        kind: substitution[kind][slot],
        orientation: (orientation + relativeOrientation[kind][slot]) % 6,
      };
      const base = capQCoefficient(sourceQ[kind][slot]);
      const digit = mulXiPow(base, orientation);
      const edge = { source, target, slot, digit };
      edges.push(edge);
      list.push(edge);
    }
    outgoing.set(classKey(source), list);
  }
}

const f0 = { kind: "F", orientation: 0 };
const sameClass = (x, y) => x.kind === y.kind && x.orientation === y.orientation;
const renderCoeff = (x) => `(${x.join(", ")})`;
const renderEdge = (edge) =>
  `${classKey(edge.source)}[${edge.slot}] -> ${classKey(edge.target)}` +
  ` digit=${renderCoeff(edge.digit)}`;

const collisionAtDepth = (states) => {
  const seen = new Map();
  for (const state of states.values()) {
    const key = collisionKey(state.initial, state.coefficient);
    const old = seen.get(key);
    if (old !== undefined && edgeKey(old.firstEdge) !== edgeKey(state.firstEdge)) {
      return { left: old, right: state };
    }
    seen.set(key, state);
  }
  return undefined;
};

const renderWitness = (state) => ({
  initial: classKey(state.initial),
  coefficient: state.coefficient.map(String),
  firstEdge: renderEdge(state.firstEdge),
  path: state.path.map(renderEdge),
});

console.log(JSON.stringify({
  diagnostic: "exact CAP stopped first-passage code DP",
  mode: MODE,
  capEdges: edges.length,
  maximumDepth: MAX_DEPTH,
  arithmetic: "BigInt coordinates in Z[xi,eta]/(xi^2-xi+1,eta^2-3eta+1)",
}));

if (MODE === "single") {
  let states = new Map();
  for (const edge of outgoing.get(classKey(f0))) {
    const state = {
      initial: edge.target,
      coefficient: edge.digit,
      firstEdge: edge,
      path: [edge],
    };
    states.set(stateKey(state.initial, state.coefficient, state.firstEdge), state);
  }

  for (let depth = 1; depth <= MAX_DEPTH; depth += 1) {
    const collision = collisionAtDepth(states);
    const byInitial = new Map();
    for (const state of states.values()) {
      const key = classKey(state.initial);
      byInitial.set(key, (byInitial.get(key) ?? 0) + 1);
    }
    console.log(JSON.stringify({
      depth,
      quotientStates: states.size,
      initialClasses: byInitial.size,
      collision: collision !== undefined,
    }));
    if (collision !== undefined) {
      console.log(JSON.stringify({
        exactCollisionWitness: {
          depth,
          left: renderWitness(collision.left),
          right: renderWitness(collision.right),
        },
      }, null, 2));
      process.exitCode = 2;
      break;
    }
    if (depth === MAX_DEPTH) break;

    const next = new Map();
    for (const tail of states.values()) {
      // Extending a path that has already returned to F0 would violate the
      // first-passage condition.
      if (sameClass(tail.initial, f0)) continue;
      for (const edge of outgoing.get(classKey(tail.initial))) {
        const coefficient = add(edge.digit, inflate(tail.coefficient));
        const state = {
          initial: edge.target,
          coefficient,
          firstEdge: edge,
          path: [edge, ...tail.path],
        };
        const key = stateKey(state.initial, coefficient, edge);
        if (!next.has(key)) next.set(key, state);
      }
    }
    states = next;
  }
} else {
  // The difference quotient is stronger than enumerating two independent
  // word tables.  Once the two current classes and exact coefficient
  // difference are fixed, every future prepend operation is fixed by the
  // next edge pair; previous path history cannot influence reachability of
  // zero.  Thus one witness per difference state preserves all collisions.
  const differenceKey = (state) =>
    `${classKey(state.leftCurrent)}|${classKey(state.rightCurrent)}` +
    `|${coeffKey(state.difference)}`;
  const renderDifferenceWitness = (state) => ({
    leftInitial: classKey(state.leftCurrent),
    rightInitial: classKey(state.rightCurrent),
    difference: state.difference.map(String),
    leftPath: state.leftPath.map(renderEdge),
    rightPath: state.rightPath.map(renderEdge),
  });
  const initialEdges = outgoing.get(classKey(f0));
  let states = new Map();
  let collision;
  for (const leftEdge of initialEdges) {
    for (const rightEdge of initialEdges) {
      const state = {
        leftCurrent: leftEdge.target,
        rightCurrent: rightEdge.target,
        difference: sub(leftEdge.digit, rightEdge.digit),
        leftPath: [leftEdge],
        rightPath: [rightEdge],
      };
      if (sameClass(state.leftCurrent, state.rightCurrent) &&
          isZero(state.difference) && edgeKey(leftEdge) !== edgeKey(rightEdge)) {
        collision = state;
        break;
      }
      const key = differenceKey(state);
      if (!states.has(key)) states.set(key, state);
    }
    if (collision !== undefined) break;
  }

  for (let depth = 1; depth <= MAX_DEPTH; depth += 1) {
    console.log(JSON.stringify({
      depth,
      quotientStates: states.size,
      collision: collision !== undefined,
    }));
    if (collision !== undefined) {
      console.log(JSON.stringify({
        exactCollisionWitness: {
          depth,
          ...renderDifferenceWitness(collision),
        },
      }, null, 2));
      process.exitCode = 2;
      break;
    }
    if (depth === MAX_DEPTH) break;

    const next = new Map();
    outer:
    for (const tail of states.values()) {
      if (sameClass(tail.leftCurrent, f0) ||
          sameClass(tail.rightCurrent, f0)) continue;
      const leftEdges = outgoing.get(classKey(tail.leftCurrent));
      const rightEdges = outgoing.get(classKey(tail.rightCurrent));
      for (const leftEdge of leftEdges) {
        for (const rightEdge of rightEdges) {
          const difference = add(
            sub(leftEdge.digit, rightEdge.digit),
            inflate(tail.difference),
          );
          const state = {
            leftCurrent: leftEdge.target,
            rightCurrent: rightEdge.target,
            difference,
            leftPath: [leftEdge, ...tail.leftPath],
            rightPath: [rightEdge, ...tail.rightPath],
          };
          if (sameClass(state.leftCurrent, state.rightCurrent) &&
              isZero(difference) &&
              edgeKey(leftEdge) !== edgeKey(rightEdge)) {
            collision = state;
            break outer;
          }
          const key = differenceKey(state);
          if (!next.has(key)) next.set(key, state);
        }
      }
    }
    states = next;
  }
}
