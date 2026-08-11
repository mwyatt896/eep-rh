# Continuous theta/CAP Green-defect execution

## Result

The proposed positive closed continuous theta/CAP realization has passed its
first acceptance gate in the useful negative sense: the exact local Green
defect is now known, machine-checked, and narrower than the earlier generic
“self-adjointness” obligation.

Write the visible state as \(f=Kr\), where \(K\) is the positive centered
theta kernel. The normalized gauge and generator are

\[
Lr=-iK^2r',
\]

\[
Gr=-K^2r''-KK'r'+Vr,
\qquad
V=(K')^2-KK''.
\]

For the natural \(K^{-2}\)-weighted output pairing, Lean proves

\[
\langle Gr,Ls\rangle-\langle Lr,Gs\rangle
=
\partial_x\!\left[
 i\left(K^2\overline{r'}s'-V\overline r s\right)
\right]
+iV'\overline r s,
\]

where

\[
V'=K'K''-KK'''.
\]

The final term is an interior potential flux. It is not an outer boundary
term and therefore does not disappear merely by compact support or by
telescoping ordinary shared CAP edges.

## CAP lift audit

The existing positive CAP embedding has bilinear matrix

\[
\begin{pmatrix}3&2\\2&3\end{pmatrix}.
\]

Applying the scalar identity to all four positive CAP channels preserves the
same bulk potential flux, multiplied by this positive pairing. A single
nonzero channel already detects it. Thus the finite chiral lift supplies a
positive metric but not the missing continuous Green cancellation.

## Scalar-correction audit

Adding a scalar potential \(C\) to the visible generator changes the defect
to

\[
\partial_x\!\left[B-iC\overline r s\right]
+i(V'+C')\overline r s.
\]

So pure-boundary symmetry requires \(C'=-V'\). But the same modification
changes the exact centered theta pencil residual by \(Cr\). For a nonzero
theta mode, preserving the existing pencil therefore forces \(C=0\). Lean
proves the combined implication: a scalar correction that preserves a
nonzero mode and gives pure-boundary Green symmetry can exist only where the
original potential is already stationary.

## Exact remaining construction

The viable completion must add an independently derived CAP
potential/reservoir channel \(R_K\), rather than altering the visible
generator. It must satisfy both:

1. its local Green flux is \(-iV'\overline r s\), cancelling the bulk term;
2. its mode component closes internally, leaving the already-proved visible
   equation \(G r+\alpha Lr=0\) unchanged.

Neither condition may be defined using a zero location, passivity, or the
critical-line conclusion. The repository contains finite signed reservoirs,
but the present audit found no authenticated theorem identifying any of them
with this continuous \(V'\)-flux.

## Formal artifacts

- EEPRH/AnalyticEEP/NativeContinuousThetaCAPGreenDefect.lean
- EEPRH/Tests/NativeContinuousThetaCAPGreenDefectAudit.lean
- EEPRH/AnalyticEEP/NativeContinuousThetaCAPPotentialCorrectionBoundary.lean
- EEPRH/Tests/NativeContinuousThetaCAPPotentialCorrectionBoundaryAudit.lean

Both focused audits build. Their unconditional algebraic theorems use only
Lean’s standard quotient/extensionality infrastructure (propext,
Classical.choice, and Quot.sound), not an EEP admission axiom or an RH
premise.

## Claim boundary

This execution does not prove RH or construct the final positive closed
Hilbert pencil. It proves the exact local obstruction and rules out the
obvious scalar repair. The scientific target is now the concrete
authenticated reservoir identity above.
