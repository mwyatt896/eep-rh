# Execution report: authenticated mixed cross-role/scale incidence

## Executive result

The approved finite construction was executed before entering analytic
completion.  The mapping-cone/product complex exists, its total boundary
squares to zero, and the published AP face substitution is an exact chain
map.  Those facts are now machine checked.

The execution also proves that the strongest mixed complex forced by the
currently authenticated data is not a new arithmetic--scale coupling.  On
the canonical hierarchy interval, its vertical memory current is exactly the
previously constructed primitive reservoir side:

\[
  \mathsf{memory}
  =\mathsf{graded\ hierarchy}-\mathsf{uniform\ hierarchy}.
\]

Its cellular boundary is therefore the already authenticated
collar/exterior trace.  At a closed Euler exterior and with a nonzero collar,
Lean proves

\[
  \mathsf{canonical\ mixed\ cell\ closes}
  \quad\Longleftrightarrow\quad
  \sigma=\tfrac12.
\]

The AP substitution does not change this conclusion.  Its canonical
extension over the five arithmetic roles is role-diagonal: the boundary and
substitution of one role depend only on that same role.  It consequently
supplies geometric refinement within each role, but no independently forced
incidence row coupling prime, Archimedean, pole, collar, and exterior roles.

Thus the finite product identity succeeds, but the proposed new gluing law
does not follow from the current authenticated incidence tables.  Analytic
completion was correctly not entered, because the finite acceptance gate
did not pass.

## What was constructed

### 1. Authenticated mixed hierarchy interval

Two adjacent five-role, twenty-two-occurrence hierarchy faces are retained:
a lower face and an upper face.  Their oriented vertical side is defined by

\[
  M=\text{upper}-\text{lower}.
\]

No zero location, norm defect, or spectral conclusion occurs in this
definition.

### 2. Exact mapping-cone boundary law

Linearity of the existing nonlinear-Fold incidence gives

\[
  \partial_{\mathrm{Fold}}M
  =
  \partial_{\mathrm{Fold}}(\text{upper})
  -
  \partial_{\mathrm{Fold}}(\text{lower}).
\]

Hence the finite total boundary defect vanishes identically:

\[
  D_{\mathrm{mix}}^2=0.
\]

This is the exact cellular product identity proposed in the proof plan.

### 3. Canonical Fold-by-scale specialization

For the canonical interval, the lower face is uniform hierarchy transport
and the upper face is Fold-graded transport.  Lean proves definitionally

\[
  M=\mathsf{primitiveReservoirSideCurrent},
\]

and proves occurrence by occurrence that its boundary is

\[
  \mathsf{primitiveReservoirBoundaryTrace}.
\]

This shows that the new mapping-cone packaging faithfully reconstructs the
existing primitive prism; it does not manufacture a second coupling.

### 4. Exact finite closure test

With the exterior Euler boundary closed and the collar current nonzero, the
canonical mixed cell closes exactly when the spectral point is centered.
This theorem uses the independently authenticated primitive boundary trace;
it does not assume RH or universal admission.

### 5. Role-indexed AP substitution

The occurrence-derived AP face substitution was lifted to the arithmetic
role carrier.  Lean proves the chain-map identity

\[
  \partial_2\,\Sigma_2=\Sigma_1\,\partial_2
\]

in every role.  It also proves role locality for both the AP boundary and AP
face refinement.  Therefore this lift preserves every arithmetic role
rather than mixing different roles.

## Acceptance-test outcome

| Gate | Result |
|---|---|
| Mixed product/mapping-cone carrier | Passed |
| Total boundary identity `D_mix² = 0` | Passed |
| Canonical memory equals primitive reservoir side | Passed |
| Canonical boundary equals primitive collar/exterior trace | Passed |
| Published AP face substitution is a chain map | Passed |
| Role-indexed AP boundary/refinement is role-local | Passed |
| Current AP data independently create cross-role coupling | Failed |
| Canonical mixed closure follows without centeredness | Failed |
| Analytic completion entered | No; finite prerequisite failed |
| Unconditional RH conclusion | Not proved |

## Formal artifacts

Primary module:

- `EEPRH/AnalyticEEP/NativeEulerCAPMixedCrossRoleScaleIncidenceExecution.lean`

Focused audit:

- `EEPRH/Tests/NativeEulerCAPMixedCrossRoleScaleIncidenceExecutionAudit.lean`

Verification:

- focused construction and axiom audit: passed, 3,915 jobs;
- aggregate `EEPRH` package build: passed, 4,377 jobs;
- reported axioms: `propext`, `Classical.choice`, and `Quot.sound` only;
- no million-state or numerical frontier run was invoked;
- no `sorry`, local `axiom`, `admit`, or `opaque` declaration was added.

Proof-plan visuals:

- `docs/assets/eep-mixed-cross-role-repair-overview-v1.png`
- `docs/assets/eep-mixed-incidence-proof-roadmap-v1.png`

## Exact remaining mathematical object

The remaining object is not another product boundary, sign choice, norm, or
completion.  It is an independently authenticated arithmetic-role-to-AP-seam
assignment whose incidence row genuinely mixes the five arithmetic roles
and whose boundary is forced by primitive source/collar geometry before any
zero or centeredness premise is introduced.

The currently authenticated AP data contain geometric face and edge labels,
and their substitution respects those labels.  They do not contain the
additional arithmetic semantics needed to decide that a given AP seam
transports a prime, Archimedean, pole, collar, or exterior current into a
different role.  Adding coefficients chosen merely to close the canonical
Euler cell would encode the critical-line condition rather than derive it.

Accordingly, this execution closes the proposed finite audit completely.  A
valid continuation requires new independently motivated incidence data (or
a theorem deriving such data from a richer authenticated Hat/CAP structure),
not further repackaging of the present role-local tables.
