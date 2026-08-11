# Execution report: oriented/Krein common-colligation repair

## Executive result

The approved repair was executed in its required falsification-first order.
It resolves the positive-prism sign obstruction, but the currently
authenticated Fold-by-scale incidence does not supply the missing common
arithmetic--scale colligation.

The new oriented adjacent-degree carrier is

\[
\kappa_m(x)=
\left(
  \sqrt 2\,m\,W x,
  \sqrt 2\,m^2\,W x
\right),
\qquad
J=\operatorname{diag}(I,-I).
\]

Lean proves, without a zero or critical-line premise,

\[
[\kappa_m(x),\kappa_m(x)]_J
=
2m^2(1-m^2)\lVert x\rVert^2.
\]

The right-hand side is exactly the previously authenticated signed Green
flux of the graded degree-two CAP collar. In particular, the new carrier
correctly represents negative strict-right flux. The obstruction from Wave
68 was therefore a carrier-sign problem, and that problem is now repaired.

The next finite gate does not pass. At a closed arithmetic exterior and on
a nonzero state, Lean proves

\[
\text{oriented arithmetic/scale flux match}
\quad\Longleftrightarrow\quad
\sigma=\tfrac12.
\]

The independently authenticated Fold-by-scale prism has boundary trace

\[
\left(
  (1-m)\,\mathrm{collar},
  \text{boundary contribution}
\right).
\]

When the Euler exterior is closed and the collar is nonzero, Lean proves

\[
\text{primitive prism trace}=0
\quad\Longleftrightarrow\quad
\sigma=\tfrac12.
\]

Thus the primitive prism and the oriented interface encode the same finite
selection condition; the prism does not independently force it.

## What was constructed

### 1. Fixed oriented adjacent-degree carrier

The carrier retains two authenticated hierarchy degrees of the same
degree-two Hat occurrence state. Nothing is projected to a scalar readout.
Its metric is fixed and parameter-independent; the hierarchy multiplier
enters only through the state.

### 2. Exact CAP flux identification

The oriented energy was proved equal to the existing graded signed Green
flux. This is an equality between two independently defined objects, not a
definition of one from the other.

### 3. Common-colligation finite gate

The new oriented flux was compared with the independently constructed Euler
source port and with the existing Fold-by-scale prism boundary. The
comparison retains the complete degree-two occurrence state.

### 4. Typed-junction escape audit

The canonical Euler source already satisfies the nonlinear typed junction
rules. Nonetheless, its primitive scale-prism closure remains equivalent to
centeredness. Therefore adding the existing typed legality predicate does
not establish the missing colligation.

### 5. Circularity boundary

Lean also proves that a universal rule declaring the primitive prism closed
at every closed Euler exterior forces centeredness whenever the collar is
nonzero. Such a rule cannot be postulated as an additional constructor; it
must arise from new independently authenticated incidence data.

## Acceptance-test outcome

| Gate | Result |
|---|---|
| Fixed oriented carrier | Passed |
| Exact all-plane signed CAP flux | Passed |
| Negative strict-right flux representable | Passed |
| Existing Fold-by-scale prism supplies common closure | Failed |
| Existing nonlinear Euler junction supplies the missing closure | Failed |
| Analytic telescoping/completion entered | No; finite prerequisite failed |
| Unconditional RH conclusion | Not proved |

## Formal artifacts

Primary modules:

- `EEPRH/AnalyticEEP/NativeEulerCAPOrientedDegreePair.lean`
- `EEPRH/AnalyticEEP/NativeEulerCAPOrientedCommonColligationExecution.lean`

Focused audit:

- `EEPRH/Tests/NativeEulerCAPOrientedCommonColligationExecutionAudit.lean`

Verification:

- focused construction and axiom audit: passed, 3,906 jobs;
- aggregate `EEPRH` package build: passed, 4,375 jobs;
- reported axioms: `propext`, `Classical.choice`, and `Quot.sound` only;
- no million-state or numerical frontier run was invoked;
- no `sorry`, local `axiom`, `admit`, or `opaque` declaration was added.

Visual proof plan:

- `docs/assets/eep-positive-prism-oriented-repair-v1.png`
- `docs/assets/eep-oriented-krein-proof-roadmap-v1.png`

## Exact remaining mathematical object

A continuation would need a genuinely new authenticated cross-role
scale-incidence complex whose boundary operator produces both the arithmetic
Euler exterior and the oriented adjacent-degree scale port and whose local
cell map is `J`-conservative. It must be derived from primitive Hat/CAP
incidence, Fold, chirality, and source coefficients before any zero is
assumed.

The present table does not contain that row. Declaring its boundary closed
at Euler zeros would insert the critical-line statement, as the new Lean
equivalence theorem makes explicit.
