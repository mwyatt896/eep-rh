# Execution report: role-labelled typed EEP hyperseam

## Executive result

The approved role-labelled hyperseam construction is implemented and machine
checked.  Arithmetic role, Hat chirality, and authenticated CAP occurrence
are now bound in one dependent local type.  The only nonlinear inter-role
constructors are

\[
  (\mathsf{prime},\mathsf{Archimedean})\longrightarrow\mathsf{collar},
  \qquad
  (\mathsf{pole},\mathsf{collar})\longrightarrow\mathsf{boundary}.
\]

Illegal signatures have no constructor.  Reflection changes the chirality
index, refinement and recovery preserve the complete role signature, and
forgetting the indices recovers authenticated CAP occurrence data.  The
canonical finite Euler source satisfies every legal atom at every hierarchy
depth.

The finite acceptance gate also gives a decisive result.  The tangent of the
two typed Fold atoms is exactly the previously authenticated two-coordinate
Fold tangent.  Adding explicit typed Fold witnesses to the canonical mixed
scale cell is conservative:

\[
  \mathsf{TypedClosure}
  \quad\Longleftrightarrow\quad
  \mathsf{ExistingMixedCellClosure}.
\]

Consequently, with closed exterior boundary and nonzero collar,

\[
  \mathsf{TypedClosure}
  \quad\Longleftrightarrow\quad
  \operatorname{Re}(s)=\tfrac12.
\]

Thus the construction succeeds as a type-level authentication and prevents
the earlier role/geometry separation.  It does **not** add a new local
arithmetic--scale incidence equation.  The proposed finite Green and Euler
admission steps cannot be entered from these constructors alone without
using a condition already equivalent to centeredness.

## What was constructed

### 1. Named dependent role ports

`EEPPortRole` contains the five native arithmetic roles.  A
`TypedEEPPort chi role` retains one authenticated CAP occurrence while its
chirality and arithmetic role are type indices rather than mutable labels.

### 2. Legal atomic hyperseams

`EEPAtomicHyperseam chi inputs output` is an indexed inductive family.  Its
constructors are carry, the two nonlinear Folds, inflation, and recovery.
Every constructor retains a real CAP occurrence.  Lean proves directly that
examples such as

\[
  (\mathsf{prime},\mathsf{pole})\to\mathsf{collar}
\]

are impossible because the type has no constructor.

### 3. Geometry projection and chirality

Every atom has a geometry projection to its CAP parent/orientation
signature.  Reflection preserves this projection, flips the chirality
index, and is involutive up to dependent equality.

### 4. Arithmetic semantics and source admission

The two Fold constructors evaluate to

\[
  c=ap,
  \qquad
  b=oc.
\]

The existing canonical finite Euler junction is re-read in this named chart,
and Lean proves it satisfies every typed atom without a zero, centeredness,
norm, or RH premise.

### 5. Hierarchy coherence

The typed atom is placed at an explicit hierarchy depth.  Refinement and
recovery preserve it exactly, normalized arithmetic evaluation is invariant
under refinement, and reflection preserves the legal role signature.  A
combined theorem packages authenticated occurrence refinement with typed
arithmetic legality.

### 6. Tangent comparison

The linearized defect of the prime--Archimedean Fold is definitionally the
first coordinate of the old Fold tangent; the pole--collar Fold is the
second.  Every Fold-generated tangent therefore satisfies every typed atom.

### 7. Finite acceptance gate

A canonical pair of typed Fold atoms is attached to the existing mixed
Fold-by-scale cell at a shared CAP occurrence.  Lean proves that the new
witnesses always exist and satisfy their equations, so the typed closure
predicate is equivalent to the old closure predicate.  This is the required
non-circular acceptance test: syntax has been strengthened, but no new
semantic law was silently introduced.

## Acceptance-test outcome

| Gate | Result |
|---|---|
| Role and chirality are type indices | Passed |
| Every atom carries an authenticated CAP occurrence | Passed |
| Illegal role signatures are uninhabited | Passed |
| Reflection preserves geometry and is involutive | Passed |
| Inflation/recovery preserve the complete signature | Passed |
| Canonical Euler source satisfies every legal atom | Passed |
| Typed Fold tangent equals existing Fold tangent | Passed |
| Typed witnesses survive refinement | Passed |
| Typed mixed closure is stronger than old closure | **No; proved equivalent** |
| Typed closure follows independently of centeredness | **Failed** |
| Finite Green/passivity theorem entered | No; semantic gate failed |
| Unconditional RH conclusion | Not proved |

## Formal artifacts

Primary modules:

- `EEPRH/AnalyticEEP/NativeEEPRoleLabelledHyperseam.lean`
- `EEPRH/AnalyticEEP/NativeEEPRoleLabelledHyperseamFiniteGate.lean`

Focused audits:

- `EEPRH/Tests/NativeEEPRoleLabelledHyperseamAudit.lean`
- `EEPRH/Tests/NativeEEPRoleLabelledHyperseamFiniteGateAudit.lean`

Proof plan and visuals:

- `docs/EEP_ROLE_LABELLED_TYPED_HYPERSEAM_INTENDED_PROOF.md`
- `docs/assets/eep-typed-hyperseam-upgrade-v1.png`
- `docs/assets/eep-role-labelled-hyperseam-proof-roadmap-v1.png`

Verification:

- focused construction and axiom audits: passed;
- the finite gate build completed 3,917 jobs;
- aggregate `EEPRH` package build: passed, 4,383 jobs;
- reported axioms are only `propext`, `Classical.choice`, and `Quot.sound`;
- no million-state or numerical frontier run was invoked;
- the new source and audits contain no `sorry`, local `axiom`, `admit`, or
  `opaque` declaration.

## Exact conclusion

The role-labelled dependent carrier is the correct repair for **type
discipline**.  It proves that the arithmetic operation and the geometric CAP
address can no longer be pulled apart or relabelled independently.

But the constructors are conservative over the two existing Fold equations.
They do not determine a further arithmetic--scale Green row.  Therefore a
valid continuation cannot be another wrapper around the same Fold atoms.  It
would need an additional independently authenticated local constructor or
incidence identity whose semantics are not already equivalent to closure on
the critical line.  Choosing such a constructor solely because it closes the
Euler state would encode the conclusion rather than derive it.
