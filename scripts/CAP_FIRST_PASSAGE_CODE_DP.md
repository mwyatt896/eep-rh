# Exact CAP first-passage code diagnostic

## Purpose and proof boundary

The two programs in this directory test the remaining stopped-code
injectivity obligation using the exact published CAP occurrence table.  They
use no floating-point coordinates, geometric sampling, or depth-dependent
tolerance.

They are **discovery diagnostics**, not the all-depth Lean proof.  A finite
run can produce an exact counterexample, and an absence of collisions is a
falsification result only through the reported depth.

## Exact state quotient

For a stopped first-passage word

\[
  w=(e_0,\ldots,e_{d-1})
\]

from an initial oriented CAP class to `F0`, the exact code is

\[
  c(w)=d(e_0)+\eta d(e_1)+\cdots+\eta^{d-1}d(e_{d-1})
       \in \mathbb Z[\xi,\eta],
\]

where `xi^2 - xi + 1 = 0` and `eta^2 - 3 eta + 1 = 0`.

At a fixed depth the JavaScript program retains one witness for each triple

\[
  (\text{initial class},c(w),e_0).
\]

This quotient is complete for first-edge collisions.  If a tail has initial
class `i` and code `c`, prepending an occurrence edge `e` with source `i`
produces

\[
  (\operatorname{target}(e),d(e)+\eta c,e).
\]

No other path data can affect a future extension or the identity of the new
first edge.

The compact C++ program uses the stronger quotient

\[
  (\text{initial class},c(w))\longmapsto e_0.
\]

An attempted insertion with a different `e0` is therefore an exact
collision.  It separately evolves the raw 24-component path-count vector.
Equality of the raw word count and the number of quotient states proves that
**all** typed codes at that reported depth are distinct, including words
with the same first edge.

All C++ coefficient operations are performed first in signed 128-bit
arithmetic and checked before conversion to signed 64-bit coordinates.
Overflow aborts the run rather than changing the ring.

## Results

The compact exact run gave:

| depth | first-passage words | distinct `(initial, code)` states | collision |
|---:|---:|---:|:---:|
| 1 | 6 | 6 | no |
| 2 | 37 | 37 | no |
| 3 | 239 | 239 | no |
| 4 | 1,553 | 1,553 | no |
| 5 | 10,077 | 10,077 | no |
| 6 | 65,417 | 65,417 | no |
| 7 | 424,665 | 424,665 | no |
| 8 | 2,756,805 | 2,756,805 | no |
| 9 | 17,896,375 | 17,896,375 | no |
| 10 | 116,178,057 | 116,178,057 | no |

Thus every typed stopped first-passage code is distinct through depth ten.
This tests over 116 million words at the last level and gives no collision.

## Commands

```sh
node scripts/cap_first_passage_code_dp.mjs 8 single
node scripts/cap_first_passage_code_dp.mjs 4 difference

c++ -O3 -std=c++20 scripts/cap_first_passage_code_dp.cpp \
  -o /tmp/cap_first_passage_code_dp
/tmp/cap_first_passage_code_dp 10
```

The JavaScript `difference` mode keeps one witness for each exact paired
state `(left class, right class, code difference)`.  It is useful for
inspecting shallow witnesses but, without geometric contact pruning, the set
of algebraic differences grows rapidly.

## Finite carry/contact carrier for the theorem

The correct all-depth carrier is not the set of every algebraically reachable
difference.  It is the already-formalized stopped contact set

\[
  \left\{z:\;
    \operatorname{SynchronouslyReachableShift}(z)\ \wedge\
    \operatorname{FirstPassageStoppedTriangleContact}(z)
  \right\}.
\]

The Lean theorem
`finite_firstPassageStoppedContactShifts` proves this set is finite by
bounding both Minkowski projections:

- physical coordinates contract under exact CAP deflation; and
- a genuine overlap of the compact terminal cylinders uniformly bounds the
  internal coordinates.

The full symbolic certificate can therefore be an explicit finite table on

\[
  (\text{left class},\text{right class},z,\text{terminal mode}),
\]

with transitions

\[
  z' = \eta^{-1}\bigl(z+d(e_R)-d(e_L)\bigr).
\]

To close the theorem, that table must be generated from an explicit exact
description of the bounded Minkowski candidate set and exact polygon/contact
membership, then checked in Lean.  The depth-ten result strongly supports
the expected zero-free terminal table, but does not substitute for it.

## Saturated reverse-carry certificate diagnostic

`cap_first_passage_carry_box.cpp` implements the complementary all-depth
finite-state search.  It starts at `(F0,F0,0,false)` and applies the exact
reverse recurrence

\[
  z_{\rm parent}=d(e_L)-d(e_R)+\eta z_{\rm child}.
\]

It retains only the integral coordinate box

\[
  |a|,|c|\le160,\qquad |b|,|d|\le40,
\]

and never extends a positive-depth state after either side reaches `F0`.
The `diverged` bit records whether the two edge sequences differ.  Therefore
a state with equal classes, zero carry, and `diverged=true` is precisely the
forbidden stopped-code collision.

The exact graph saturates as follows:

| reverse round | new states | total states | divergent same-class zero |
|---:|---:|---:|:---:|
| 1 | 35 | 36 | no |
| 2 | 1,267 | 1,303 | no |
| 3 | 27,991 | 29,294 | no |
| 4 | 98,894 | 128,188 | no |
| 5 | 42,322 | 170,510 | no |
| 6 | 1,790 | 172,300 | no |
| 7 | 0 | 172,300 | no |

Build and run it with:

```sh
c++ -O3 -std=c++20 scripts/cap_first_passage_carry_box.cpp \
  -o /tmp/cap_first_passage_carry_box
/tmp/cap_first_passage_carry_box
```

The Lean module
`EEPRH.HatHull.CAPFWindowFirstPassageCarryCertificate` now proves the
all-depth soundness theorem behind this calculation.  In particular it
formalizes:

1. the exact reverse recurrence and its inverse relation with contact
   descent;
2. a uniform internal bound for every carry that can still reach zero;
3. finiteness from simultaneous forward physical and backward internal
   bounds;
4. a generic finite reverse-closure certificate; and
5. the coordinate-box specialization
   `firstPassageFiniteWordCodeInjective_of_coordinateBoxCertificate`.

Thus the remaining proof-engineering boundary is explicit: kernel-check the
analytic real-to-integral box lemma and import/check the saturated finite
table.  The C++ result is exact evidence for the latter, while the Lean
soundness theorem already establishes that those two certificate components
imply injectivity at every depth.
