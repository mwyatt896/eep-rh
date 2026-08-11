# Primitive positive CAP/Mellin factorization — execution result

## Objective

The intended final local step was to derive, from authenticated Hat/CAP
incidence alone, a positive factorization of the already constructed signed
scale flux

\[
\mathcal F_s(f)
=
\bigl(1-m_s^2\bigr)\,
\|\operatorname{read}(f)\|^2,
\qquad
m_s=\eta^{\operatorname{Re}(s)-1/2},
\]

as the squared norm of a primitive detail current.

## What was constructed

Lean now contains the exact predicate

\[
\mathsf{HasCAPMellinPositiveSquare}(s,f)
\;:\Longleftrightarrow\;
\exists d,\;\mathcal F_s(f)=\|d\|^2.
\]

The following statements are machine checked:

1. any such factorization makes \(\mathcal F_s(f)\ge 0\);
2. for a nonzero visible current, no such factorization exists when
   \(\operatorname{Re}(s)>1/2\);
3. at a native Xi zero, the factorization for the canonical Euler--Mellin
   state is equivalent to \(\operatorname{Re}(s)\le 1/2\);
4. reflection turns universal forward factorization into the native
   critical-line law;
5. the universal factorization therefore implies Mathlib's exact
   `RiemannHypothesis` proposition;
6. the converse existential square can be manufactured from a square root
   only after nonnegativity is known, so it is explicitly classified as a
   diagnostic and not as an incidence-derived construction.

## Authenticated boundary-seed test

The existing primitive boundary detail was tested directly.  At a closed
Euler boundary it vanishes.  If its energy is identified with
\(\mathcal F_s(f)\) for a nonzero visible current, Lean proves

\[
m_s=1
\quad\Longrightarrow\quad
\operatorname{Re}(s)=\frac12.
\]

Thus the boundary-only seed cannot supply the missing positive square in the
strict right half-plane.  The proposed identification already has the
critical-line strength that it was meant to prove.

## Centered-pencil audit

The existing centered-pencil and self-adjoint-completion modules do not
close this gap:

- `CenteredThetaCAPPencil` stores `mode_equation` and `symmetric` as fields;
- `FullScaleEulerThetaHilbertCompletion` stores `mode_equation` and
  `symmetric` as fields;
- `intrinsicEulerCenteredThetaCAPPencil` requires
  `HasIntrinsicEulerPencilEquation` and
  `HasIntrinsicEulerPencilSymmetry` as arguments;
- the local CAP companion generator is explicitly shown not to be the needed
  global logarithmic-scale generator.

These are exact conditional reductions, not primitive constructions of the
positive factorization.

## Result

The planned finite factorization cannot be derived from the currently
authenticated occurrence table or its boundary-only detail.  The project now
contains a formal theorem establishing the exact boundary:

\[
\boxed{
\text{universal positive CAP/Mellin factorization at native Xi zeros}
\iff
\text{native Xi critical-line law}
}
\]

Consequently, a valid continuation needs genuinely new arithmetic-geometric
input: an independently justified positive cross-role Green kernel or
self-adjoint scale generator.  Repackaging mode selection, symmetry, or the
sign of \(1-m_s^2\) as an EEP legality field would assume the desired
conclusion.

## Verification

Primary module:

- `EEPRH/AnalyticEEP/NativeEulerCAPPrimitivePositiveFactorizationBoundary.lean`

Focused audit:

- `EEPRH/Tests/NativeEulerCAPPrimitivePositiveFactorizationBoundaryAudit.lean`

The focused build passes.  The audited theorems use only Mathlib's standard
logical axioms `propext`, `Classical.choice`, and `Quot.sound`; there are no
project-specific axioms or admitted proofs in the new module.
