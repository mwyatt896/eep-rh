# Exhaustive EEP/RH audit protocol

## Objective

Determine whether the repository contains a closed, unconditional Lean proof
of Mathlib's `RiemannHypothesis`, and, independently, whether every
project-specific premise in that proof has the mathematical meaning claimed
for it.

The audit must return one of three conclusions:

1. **Unconditional proof:** a closed theorem of exact type
   `RiemannHypothesis` is built from Mathlib plus authenticated Hat/CAP
   theorems, with no unproved project premise equivalent to RH.
2. **Conditional reduction:** the chain to `RiemannHypothesis` is checked, but
   at least one required premise has not been constructed from weaker facts.
3. **Invalid chain:** a definition mismatch, circular dependency, false
   semantic identification, or formal gap prevents even the claimed
   conditional reduction.

Compilation alone is not an acceptance criterion.

## Measured scope

At the start of this audit the relevant repository contains approximately:

- 365 analytic Lean modules;
- 117,170 lines of analytic Lean;
- 4,135 lines of focused Lean tests; and
- 21,580 lines of Markdown documentation.

Documentation is evidence of intent, not proof.  Lean declarations are the
primary source for the formal claim; published mathematical sources and
explicit derivations are the primary source for the semantics of primitive
Hat/CAP assumptions.

## Audit invariants

1. Freeze proof development during the audit.  Audit files may be added, but
   no theorem should be repaired while it is being reviewed.
2. Never infer unconditionality from a theorem whose displayed conclusion is
   `RiemannHypothesis`; inspect every explicit and implicit argument.
3. Expand definitions of all admission, closure, completion, passivity,
   realization, correlation, and selection predicates.
4. An equivalence `P ↔ RH` is not a proof of `P`.
5. A structure containing an RH-equivalent field does not construct that
   field.
6. `Classical.choice` may select from an independently proved nonempty fibre;
   it cannot prove the fibre nonempty or make the selection equivariant.
7. Definitions may specify a mathematical object, but consistency and
   existence of an inhabitant must be proved without the target conclusion.
8. No paper statement may override the compiled Lean dependency graph.

## Phase 0: immutable inventory

Record:

- repository revision and dirty files;
- all Lean modules and documentation artifacts;
- module import graph;
- all declarations whose type mentions `RiemannHypothesis`,
  `NativeXiCriticalLineLaw`, Xi-zero admission, weighted completion,
  passivity, graph admission, determinant realization, or endpoint closure;
- all local `axiom`, `opaque`, `sorry`, and `admit` declarations; and
- every `#print axioms` result for a candidate terminal theorem.

Deliverable: `audit/00_INVENTORY.md` and a machine-readable declaration list.

## Phase 1: terminal-theorem census

For every theorem concluding `RiemannHypothesis`, record:

| Field | Required content |
|---|---|
| theorem | Fully qualified name |
| exact type | All explicit and implicit arguments |
| closed? | Whether it has no mathematical premise beyond established instances |
| axioms | Complete `#print axioms` output |
| immediate premise | Admission/closure/realization predicate, if any |
| premise status | Constructed, equivalent to RH, refuted, or unresolved |
| route family | Which historical construction produced it |

The primary target is a theorem definitionally equivalent to:

```lean
theorem eep_riemannHypothesis : RiemannHypothesis := by
  ...
```

with no hidden project instance carrying an RH-equivalent field.

Deliverable: `audit/01_TERMINAL_THEOREMS.md`.

## Phase 2: dependency closure

Choose each apparently closed candidate and compute its complete declaration
dependency closure.  Classify every project declaration as:

- **G:** authenticated geometric/Hat/CAP fact;
- **E:** native EEP arithmetic fact;
- **A:** standard analytic or number-theoretic fact;
- **B:** arithmetic--geometry bridge;
- **C:** conditional consequence or equivalence;
- **O:** obstruction/counterexample;
- **D:** diagnostic packaging only.

Deep-read every declaration in the transitive closure.  Modules outside that
closure receive a route/status audit but cannot establish the candidate
theorem.

Deliverable: `audit/02_DEPENDENCY_CLOSURE.md` and a graph artifact.

## Phase 3: circularity and assumption audit

Search and expand every predicate with names or meanings involving:

- `Admission`;
- `WeightedCompletion`;
- `CriticalLine`;
- `MellinSelection`;
- `CorrelationIdentified`;
- `PositiveLift`;
- `GraphAdmission`;
- `EndpointClosure`;
- `ThetaRealization`;
- `EnergyMatch`; and
- `DeterminantXiAgreement`.

For each predicate `P`, answer:

1. Is `P` defined using Xi zeros or centeredness?
2. Is `P` proved equivalent to the critical-line law?
3. Is there a closed constructor of `P`?
4. Does that constructor use another RH-equivalent predicate?
5. Does an apparently primitive structure contain `P` as a field?
6. Is nonemptiness proved before `Classical.choice` is used?

Deliverable: `audit/03_ASSUMPTION_LEDGER.md`.

## Phase 4: Hat/CAP semantic authentication

For every primitive used by the dependency closure, record its provenance:

- exact theorem from published Hat/Spectre/CAP literature;
- exact internal finite symbolic derivation;
- project definition chosen as part of EEP; or
- additional conjectural arithmetic decoration/routing law.

In particular, distinguish:

1. legal geometric incidence and substitution;
2. arbitrary scalar data stored on a legal geometry;
3. arithmetic data definitionally generated by the geometry; and
4. a weighted Euler--Mellin law imposed as part of a subtype.

The audit must verify that any law excluding off-critical parameters is
derived from category 1 or 3 rather than inserted through category 4.

Deliverable: `audit/04_GEOMETRY_AUTHENTICATION.md`.

## Phase 5: analytic and operator audit

Independently verify:

- native Euler product and classical agreement;
- theta/Gamma/pole completion;
- Mellin transforms and analytic continuation;
- interchange of limits, sums, integrals, and determinants;
- domains, closure, density, symmetry, and self-adjointness of unbounded
  operators;
- distinction between ordinary and generalized eigenmodes;
- finite-to-infinite resolvent or determinant convergence;
- nonvanishing of normalization factors; and
- exact identification of the native zero set with Mathlib's formulation.

Deliverable: `audit/05_ANALYTIC_OPERATOR_REVIEW.md`.

## Phase 6: route genealogy

Map every intended-proof document to:

- the modules that implemented it;
- the strongest theorem actually obtained;
- its first failed or conditional gate;
- later routes that merely reformulate the same gate; and
- any genuinely new primitive introduced later.

The existing `EEP_RH_PRIOR_ROUTE_CROSSWALK.md` is the seed for this phase,
covering the fifteen supplied diagrams and their direct descendants.

Deliverable: `audit/06_ROUTE_GENEALOGY.md`.

## Phase 7: adversarial reconstruction

Attempt to reconstruct the final proof using only declarations marked G, E,
A, and independently proved B.  Do not import conditional route-summary
modules wholesale.

Then perform two red-team tests:

1. construct an off-critical abstract state satisfying all allegedly
   primitive premises; and
2. remove each bridge theorem in turn and determine whether RH can still be
   recovered through a definitionally equivalent alias.

Deliverable: `audit/07_ADVERSARIAL_RECONSTRUCTION.md`.

## Phase 8: final verdict

The final report must contain:

- the exact strongest unconditional theorem;
- the exact strongest conditional RH theorem;
- the shortest dependency path to each;
- every unresolved premise, stated without euphemism;
- every proved obstruction relevant to those premises;
- whether the paper matches the verified boundary; and
- a reproducible command/check list.

Deliverable: `audit/FINAL_VERDICT.md`.

## Recommended reviewer split

Use independent tasks with nonoverlapping output files.

1. **Formal dependency reviewer:** phases 0--3.
2. **Hat/CAP geometry reviewer:** phase 4 plus the geometric portions of
   phase 6.
3. **Analytic/operator reviewer:** phase 5.
4. **Adversarial reviewer:** phase 7, without reading the authors' desired
   conclusion first.
5. **Lead reconciler:** resolves disagreements and writes phase 8.

No reviewer should modify proof code during the first pass.  Proposed repairs
belong in a separate post-audit branch or task.

## Completion criterion

The audit is complete only when every terminal RH theorem has a row, every
declaration in the shortest candidate dependency closure has been read, every
project premise has a provenance classification, and an independent reviewer
can reproduce the final verdict from the ledgers without relying on chat
history.
