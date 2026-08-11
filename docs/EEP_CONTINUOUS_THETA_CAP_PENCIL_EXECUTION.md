# Continuous theta--CAP pencil: execution result

## Result

The bounded-discrete-generator obstruction has been removed at the analytic
equation level.  The project now contains an explicit continuous
logarithmic-scale realization in which the centered spectral parameter is
carried by differentiation on the whole real line:

\[
x=\log t,\qquad D=-i\frac{d}{dx}.
\]

For every complex parameter \(\alpha\), the lower and upper centered-theta
channels satisfy

\[
(D+\alpha)u_\alpha^\pm=-iK
\]

and the strictly positive theta kernel \(K\) is the null direction of the
theta gauge.  Consequently both channels solve the same division-free
operator pencil

\[
\widetilde L_K(Du_\alpha^\pm)
+\alpha\widetilde L_K(u_\alpha^\pm)=0,
\qquad
\widetilde L_Ku=KDu-uDK.
\]

This construction is valid for unbounded imaginary ordinates because
\(D\) is the infinitesimal generator of continuous log-scale translation,
not a bounded finite adjacency matrix.

![Continuous rather than bounded scale motion](figures/continuous-scale-generator-vs-discrete-audit.png)

## Machine-checked components

| Component | Status | Main artifact |
|---|---|---|
| Strict positivity of \(K\) on all logarithmic scales | Proved | `NativeCenteredThetaKernelRegularity.lean` |
| Global differentiability of \(K\) | Proved | `NativeCenteredThetaKernelRegularity.lean` |
| Lower primitive derivative | Proved | `NativeCenteredThetaModeDifferential.lean` |
| Upper primitive derivative | Proved | `NativeCenteredThetaModeDifferential.lean` |
| Lower and upper transport law | Proved | `NativeCenteredThetaModeDifferential.lean` |
| Division-free theta gauge | Constructed | `NativeDivisionFreeThetaCAPPencil.lean` |
| Equivalence with the logarithmic gauge | Proved using \(K>0\) | `NativeDivisionFreeThetaCAPPencil.lean` |
| Lower and upper pointwise pencil equations | Proved | `NativeDivisionFreeThetaCAPPencil.lean` |
| Bilateral two-channel CAP pencil | Proved | `NativeDivisionFreeThetaCAPPencil.lean` |
| Xi-zero seam closure plus channelwise pencil | Proved | `NativeDivisionFreeThetaCAPPencil.lean` |
| Parameter-independent differentiable graph domain | Constructed | `NativeContinuousThetaGraphDomain.lean` |
| Lower and upper graph-domain membership | Proved | `NativeContinuousThetaGraphDomain.lean` |
| Nonzero lower and upper profiles | Proved | `NativeContinuousThetaGraphDomain.lean` |
| Nonzero visible division-free gauges | Proved | `NativeContinuousThetaVisibility.lean` |
| Axiom audit | Passed with standard project axioms only | `NativeContinuousThetaPencilAudit.lean` |

The axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`,
the standard Mathlib foundations already used throughout the project.  It
contains no admission, passivity, critical-line, weighted-completion, or RH
axiom.

## The visibility theorem

The new visibility proof removes a separate possible failure mode.  Suppose
the division-free gauge vanished:

\[
KDu-uDK=0.
\]

Since \(K>0\), the quotient \(u/K\) would have zero derivative and hence be
constant.  Substituting \(u=CK\) into the already-proved transport equation
would force \(K'\) to vanish everywhere.  The even kernel would therefore be
a constant.  But \(K\) is a strictly positive integrable function on the
real line, while a nonzero constant is not Lebesgue-integrable there.  This
contradiction proves

\[
\widetilde L_Ku_\alpha^-\ne0,
\qquad
\widetilde L_Ku_\alpha^+\ne0
\]

for every complex \(\alpha\), without using a zero or a critical-line
condition.

## What is no longer missing

The following are not remaining research obligations:

- a carrier for unbounded zero ordinates;
- the explicit lower or upper differential equation;
- theta-kernel positivity;
- pointwise Fold/gauge closure;
- the lower/upper Xi seam;
- a parameter-independent differentiability domain; or
- visible nondegeneracy of the explicit modes.

## Exact remaining theorem

The remaining load-bearing object is a **positive Hilbert completion of the
continuous gauge image** on which the generalized pair is symmetric:

\[
\langle GDf,Lg\rangle
=\langle Lf,GDg\rangle,
\]

in the notation of the abstract centered pencil, or equivalently

\[
\langle \widetilde L_KDf,\widetilde L_Kg\rangle_{
\mathcal H}
=
\langle \widetilde L_Kf,\widetilde L_KDg\rangle_{
\mathcal H}
\]

after choosing the intended positive continuous CAP metric and closed
operator domain.

Three items belong to this one completion theorem:

1. define the positive function-space norm and its parameter-independent
   closed graph domain;
2. prove the explicit bilateral modes have finite graph norm; and
3. derive the Green symmetry from the continuous scale boundary form plus
   authenticated CAP seam cancellation.

The finite chiral CAP metric and its substitution symmetry are already
proved.  The positive CAP lift also preserves the symmetry of any symmetric
coefficient-scale operator.  However, that theorem requires coefficient-scale
symmetry as an input; finite-fibre positivity does not manufacture the
continuous Green identity.

This distinction agrees with the source analytic construction: the theta
paper derives the differential pencil and then explicitly poses the search
for a positive sesquilinear form making the pair self-adjoint.  The present
work advances beyond that source by proving the kernel regularity, both
channel equations, the Xi seam, a common graph predicate, and visible
nondegeneracy.  It does not yet provide the positive self-adjoint completion.

## Consequence if the completion is constructed

The final algebraic deduction is already machine checked.  At a Xi zero,
the two channels glue and solve

\[
G\Psi_\alpha+\alpha L\Psi_\alpha=0.
\]

If the positive completion proves symmetry, the nonzero visible gauge gives

\[
(\alpha-\overline\alpha)\|L\Psi_\alpha\|^2=0,
\]

so \(\alpha\) is real.  Since

\[
\operatorname{Im}\alpha(\sigma,\tau)=\frac12-\sigma,
\]

this yields the critical line and then Mathlib's exact
`RiemannHypothesis`.  That implication is complete; the positive completion
is the remaining RH-strength theorem.

![Execution boundary of the continuous theta--CAP route](figures/continuous-theta-cap-pencil-proof-route.png)

