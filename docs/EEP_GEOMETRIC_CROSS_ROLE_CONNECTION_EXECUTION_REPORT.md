# Execution report: geometric cross-role AP connection

## Executive result

The approved construction was executed in its required finite-first order.
The first authentication gate does not pass for a connection derived solely
from the currently role-blind AP geometry.

Lean now proves:

1. every role-permutation transport that is attached to AP edges and natural
   under every relabeling of the five arithmetic roles is the identity;
2. consequently no such geometry-only transport genuinely mixes roles;
3. the existing role-indexed AP boundary is equivariant under every
   arithmetic-role relabeling;
4. the occurrence-derived AP face substitution is equivariant under every
   arithmetic-role relabeling;
5. the parameter-free nonlinear Fold law retains at least the exact symmetry
   exchanging its prime and Archimedean inputs; and
6. the existing positive occurrence connection remains strictly role-local.

Therefore the present AP incidence, occurrence coarsening, and abstract Fold
form do not canonically determine which named arithmetic role belongs to
which geometric AP seam.  A genuinely mixing seam connection must add
authenticated arithmetic-role data beyond the current role-blind AP edge and
face tables.

The result is a no-go theorem for the proposed geometry-only permutation
connection.  It does not rule out every nonlinear enriched EEP connection.
It states exactly what such a connection must add and prevents that extra
data from being described as already forced by the existing AP tables.

## Why the previous constructions were close but insufficient

The project already proves all of the following:

- the nonlinear Fold mixes the five arithmetic roles;
- the canonical Euler source satisfies the typed Fold junction;
- each role is lifted through all twenty-two authenticated CAP occurrences;
- occurrence coarsening recovers the next hierarchy layer;
- normalized decoding recovers the same typed Fold source;
- AP face substitution is an exact cellular chain map; and
- the joint occurrence connection is positive and contractive.

However, the arithmetic-role coordinate is preserved through occurrence
coarsening and AP refinement.  The current connection has the form

\[
  \partial_{\mathrm{AP}}\otimes I_R,
  \qquad R=\operatorname{span}\{p,a,o,c,b\}.
\]

The five roles meet at a separate Fold junction, but a geometric AP seam does
not itself determine an off-diagonal role transition.

## Formal first-gate theorem

For each AP edge, suppose geometry supplies a permutation

\[
  \Phi_e\in\operatorname{Sym}(R).
\]

If the rule is truly role-blind, changing the names of all arithmetic roles
must commute with the construction:

\[
  \Phi_e\rho=\rho\Phi_e
  \qquad\text{for every }\rho\in\operatorname{Sym}(R).
\]

Lean proves that every such `Φ_e` is the identity.  The proof selects a third
role, fixes the input role, and swaps the alleged output with that third
role.  Naturality would force two distinct roles to be equal.

Thus

\[
  \text{role-blind geometric naturality}
  \Longrightarrow
  \Phi_e=I_R
  \Longrightarrow
  \text{no genuine role mixing}.
\]

## Residual symmetry after adding the Fold form

The parameter-free Fold equations are

\[
  c=a\,p,
  \qquad
  b=o\,c.
\]

Because multiplication is commutative, exchanging `p` and `a` preserves
these equations exactly.  Lean proves this equivalence.  AP boundary and
substitution are also equivariant under the same role exchange.

Consequently the abstract Fold form plus role-local AP geometry still does
not decide which geometric seam carries the prime input and which carries
the Archimedean input.  The concrete source values name those inputs
arithmetically, but the current geometric seam table contains no map from
those names to AP edge types.

## Acceptance-test outcome

| Gate | Result |
|---|---|
| Existing positive occurrence connection audited | Passed; role-local |
| AP boundary relabeling equivariance | Passed |
| AP substitution relabeling equivariance | Passed |
| Geometry-only seam permutation can mix roles canonically | Refuted |
| Abstract Fold form removes all role-label ambiguity | Refuted; `p ↔ a` remains |
| Enriched candidate must contain additional role data | Proved |
| Face flatness for a nontrivial authenticated seam | Not entered; no authenticated seam exists |
| Fold naturality and local Green identity | Not entered; first gate failed |
| Euler-current admission and completion | Not entered; first gate failed |
| Unconditional RH conclusion | Not proved |

## Formal artifacts

Primary module:

- `EEPRH/AnalyticEEP/NativeEulerCAPGeometricCrossRoleConnectionExecution.lean`

Focused audit:

- `EEPRH/Tests/NativeEulerCAPGeometricCrossRoleConnectionExecutionAudit.lean`

Verification:

- focused construction and audit: passed, 3,991 jobs;
- aggregate `EEPRH` build: passed, 4,379 jobs;
- reported axioms: `propext`, `Classical.choice`, and `Quot.sound` only;
- no million-state or numerical frontier run was invoked;
- no `sorry`, local `axiom`, `admit`, or `opaque` declaration was added.

Visuals:

- `docs/assets/eep-cross-role-seam-existing-vs-missing-v1.png`
- `docs/assets/eep-one-local-mixed-cell-global-theorem-v1.png`

## Exact continuation

A continuation must enrich the authenticated seam type with arithmetic data,
for example a local junction-role label derived from a source occurrence and
proved invariant under legal Hat/CAP moves.  It must then prove:

1. the enriched label is unique from its stated primitive data;
2. its role transition is genuinely off-diagonal;
3. reversal, chirality, and substitution covariance;
4. zero face holonomy;
5. Fold naturality;
6. a local positive/oriented Green law; and
7. canonical Euler-current admission without a zero or centeredness premise.

Calling an arbitrarily selected edge-to-role dictionary “geometric” would
not pass the authentication gate.  If the role dictionary is instead added
as part of the definition of an enriched EEP, all downstream conclusions
must be stated relative to that additional rule until its consistency and
Euler admission have been independently proved.
