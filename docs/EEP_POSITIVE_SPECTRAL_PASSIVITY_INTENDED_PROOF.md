# From the proved theta–Xi bridge to positive spectral passivity

## Executive conclusion

The audit confirms that most of the proposed passivity argument is already
formalized.  The remaining object is one cross-carrier theorem, not another
representation of Xi and not another completion theorem.

The project now proves separately that:

1. the centered theta Mellin seam is the intrinsic Euler/Xi boundary;
2. the Hat/CAP occurrence carrier has a positive chiral metric;
3. the graded scale collar has an exact signed Green colligation;
4. the authenticated theta router has the required source, collar, and
   exterior traces;
5. finite collar interfaces telescope and both analytic tails vanish;
6. the Mellin zero mode is nonzero; and
7. forward passivity plus reflection gives the critical line and then
   Mathlib's `RiemannHypothesis`.

What is not yet proved is that the *same canonical Euler theta/CAP current*
simultaneously realizes the visible graded transfer, positive detail port,
and now-authenticated Xi exterior seam in one positive Green identity.

![Passivity roadmap](figures/eep-positive-spectral-passivity-proof-plan.png)

## 1. Why this sounds familiar

Several earlier constructions reached one side of the required identity:

| Existing component | Status | Principal theorem |
|---|---:|---|
| Global theta–Xi identity | Proved | `normalizedCenteredThetaMellinTransform_eq_centeredXiEEP` |
| Analytic seam equals intrinsic CAP boundary | Proved | `analyticCAPExteriorMismatch_eq_intrinsicCAPOuterBoundary_unconditional` |
| Chiral CAP form is positive | Proved | `chirality_mul_lorentz_eq_positiveMetric` |
| One-cell graded Green identity | Proved | `gradedGreen_oneCellIdentity` |
| Authenticated theta router boundary | Proved | `authenticatedThetaCAPRouter_boundaryAt` |
| Collar coefficient equals graded Green flux | Proved | `thetaCAPCollarCoefficient_eq_gradedGreenFlux` |
| Lower and upper analytic tails vanish | Proved | `centeredThetaLowerSeamPrimitive_tendsto_zero`, `centeredThetaUpperPrimitive_tendsto_zero` |
| Zero-mode nonvanishing | Proved | `pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero` |
| Paired positive fibre implies centeredness | Proved | `centered_of_pairedClosedEulerRestrictedPositiveFibre` |

The reason these results have not yet produced passivity is a type-level
separation.  Lean currently has:

\[
\text{an arithmetic current with boundary }\Xi(s)
\]

and, separately,

\[
\text{a lossless positive colligation for a graded scale state}.
\]

It does not yet have a theorem saying that the arithmetic current is the
input state of that colligation and that its analytic Xi seam is the
colligation's exterior Green coordinate.

## 2. Physical interpretation

Think of the complete EEP current as a tiled lossless junction.

- Prime-power, Archimedean, and pole-compensation flows enter the junction.
- The visible channel is the parameter-weighted Mellin flow.
- Internal mismatches are routed into an orthogonal chiral detail reservoir.
- The only communication with the exterior is the completed theta/Xi seam.

The already-proved theta–Xi theorem labels the exterior pressure gauge.  The
already-proved Green theorem accounts for energy inside a generic junction.
The missing theorem certifies that these are the gauge and energy ledger of
one and the same physical junction.

At a zero of Xi, the exterior seam is closed.  The detail reservoir need not
vanish; it retains nonnegative energy.  Losslessness should then force

\[
\|T_s\psi_s\|^2+\|D_s\psi_s\|^2=\|\psi_s\|^2,
\]

and hence

\[
\|T_s\psi_s\|\leq\|\psi_s\|.
\]

This is passivity: the visible flow cannot carry more energy than entered a
closed lossless junction.

## 3. The exact finite construction

Fix an arithmetic cutoff `N`, a hierarchy cell `n`, and a centered spectral
parameter `alpha`.  Construct a single finite state

\[
\Psi_{\alpha,N,n}
\]

directly from the authenticated theta/CAP router.  It must contain:

- the prime-power cell integral;
- the Archimedean theta cell integral;
- the pole-compensation cell integral;
- the Fold-generated collar current;
- the exterior lower/upper primitive mismatch; and
- the authenticated occurrence and chirality labels.

No zero of Xi and no half-plane condition may appear in this constructor.

From this same state define four projections:

\[
\begin{aligned}
I_{\alpha,N,n}&=\text{incoming positive CAP current},\\
T_{\alpha,N,n}&=\text{visible graded Mellin current},\\
D_{\alpha,N,n}&=\text{orthogonal incidence-detail current},\\
B_{\alpha,N,n}&=\text{exterior analytic theta/Xi seam}.
\end{aligned}
\]

The normal boundary companion

\[
Q_{\alpha,N,n}
\]

must be the oriented collar trace extracted from the same finite incidence
current.  It may not be defined from a desired norm deficit.

## 4. The load-bearing one-cell identity

The theorem to prove by expanding the authenticated finite incidence table is

\[
\boxed{
\|I_{\alpha,N,n}\|^2-\|T_{\alpha,N,n}\|^2
=\|D_{\alpha,N,n}\|^2
+2\operatorname{Re}\langle Q_{\alpha,N,n},B_{\alpha,N,n}\rangle
+\Phi_{\alpha,N,n+1}-\Phi_{\alpha,N,n}.}
\tag{P1}
\]

Here `Phi` is the oriented interface potential shared by adjacent hierarchy
cells.  The positive term is an actual squared Hilbert norm on explicit CAP
detail coordinates.

The proof should proceed as follows:

1. unfold the 66 authenticated theta-to-CAP seam coefficients;
2. use the Fold tangent chain rule to derive collar and boundary coordinates;
3. pair opposite orientations and chiral partners;
4. use `chirality × Lorentz = positive CAP metric`;
5. separate the visible projection from the orthogonal occurrence detail;
6. identify the remaining external term with the lower/upper analytic seam;
7. collect the two internal collar endpoints into the difference
   `Phi (n+1) - Phi n`; and
8. close the finite equality by ring and finite-sum identities.

This is a symbolic finite proof.  It does not require the former million-case
frontier computation.

## 5. Finite telescoping

Sum (P1) over a symmetric hierarchy window `-M,…,M` and over the arithmetic
cutoff cells.  Every internal interface occurs twice with opposite
orientation, so

\[
\sum_n\bigl(\Phi_{n+1}-\Phi_n\bigr)
=\Phi_{M+1}-\Phi_{-M}.
\]

The finite theorem becomes

\[
\|I_{\alpha,N,M}\|^2-\|T_{\alpha,N,M}\|^2
=\|D_{\alpha,N,M}\|^2
+2\operatorname{Re}\langle Q_{\alpha,N,M},B_{\alpha,N,M}\rangle
+\Phi_{M+1}-\Phi_{-M}.
\tag{P2}
\]

The existing refinement and telescoping theorems should discharge the
internal cancellation once the new cell is connected to their types.

## 6. Analytic and hierarchy completion

Pass first through the arithmetic cutoff and then through both hierarchy
tails.  Reuse the proved facts that:

- the bilateral theta density is integrable for every complex parameter;
- the lower and upper primitives vanish at their native ends;
- the normalized transform is entire;
- its global value is `centeredXiEEP`; and
- the analytic CAP seam is the intrinsic Euler/Xi boundary.

The resulting global theorem should be

\[
\boxed{
\|\psi_s\|^2-\|T_s\psi_s\|^2
=\|D_s\psi_s\|^2
+2\operatorname{Re}\langle q_s,\Xi_{\mathrm{EEP}}(s)\rangle.}
\tag{P3}
\]

The boundary companion `q_s` need only be the limit of the authenticated
collar traces.  At a Xi zero, the boundary pairing vanishes regardless of
whether `q_s` itself vanishes.

This is important: the proof must not demand that the positive detail
reservoir disappear.  It is the mechanism that absorbs the difference
between input and visible energy.

## 7. Passivity and reflection

If

\[
\Xi_{\mathrm{EEP}}(s)=0,
\]

then (P3) gives

\[
\|T_s\psi_s\|^2+\|D_s\psi_s\|^2=\|\psi_s\|^2.
\]

Therefore `T_s` is contractive on the concrete zero mode.  The existing
nonvanishing theorem supplies `psi_s ≠ 0`, while the scale law supplies

\[
\|T_s\psi_s\|=m(s)^d\|\psi_s\|
\]

for the authenticated Fold degree `d`.  Since `m(s)>0`, passivity gives

\[
\operatorname{Re}(s)\leq\frac12.
\]

Apply the same theorem to the reflected/chiral zero to get the reverse
inequality.  The existing reduction then produces Mathlib's exact
`RiemannHypothesis` statement.

## 8. Proposed Lean interface

The new construction should live in one module importing the already-proved
router, Green, completion, and theta–Xi modules.  Its central declarations
should look schematically like:

```lean
structure FiniteEulerThetaCAPGreenCell
    (cutoff : ℕ) (alpha : ℂ) (level : ℤ) where
  current : AuthenticatedEulerThetaCAPCurrent cutoff alpha level
  input : PositiveCAPHilbert
  visible : PositiveCAPHilbert
  detail : PositiveCAPHilbert
  boundaryValue : PhaseScalar
  boundaryFlux : PhaseScalar
  interfacePotential : PhaseScalar

theorem finiteEulerThetaCAPGreenCell_identity
    (cutoff : ℕ) (alpha : ℂ) (level : ℤ) :
    ‖cell.input‖ ^ 2 - ‖cell.visible‖ ^ 2 =
      ‖cell.detail‖ ^ 2 +
      2 * reInner cell.boundaryFlux cell.boundaryValue +
      flux (level + 1) - flux level := by
  -- authenticated finite incidence calculation only

theorem completedEulerThetaCAPGreenIdentity
    (sigma tau : ℝ) :
    ‖pairedMellinHatMode sigma tau‖ ^ 2 -
        ‖spectralForwardHierarchyTransfer (sigma, tau)
          (pairedMellinHatMode sigma tau)‖ ^ 2 =
      ‖completedEulerThetaCAPDetail sigma tau‖ ^ 2 +
      2 * reInner (completedCAPNormalFlux sigma tau)
        (intrinsicCAPOuterBoundary sigma tau) := by
  -- finite identity, telescoping, cutoff limit, hierarchy completion

theorem nativeXiZeroModePassivity
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    ‖spectralForwardHierarchyTransfer (sigma, tau)
        (pairedMellinHatMode sigma tau)‖ ≤
      ‖pairedMellinHatMode sigma tau‖ := by
  -- completed Green identity plus nonnegative detail energy
```

Names and carrier types may be adjusted to reuse the existing interfaces,
but the dependency direction must remain the same.

## 9. Non-circular acceptance tests

The result is accepted only if all of the following hold:

1. The finite current is constructed before any zero is assumed.
2. No constructor contains `sigma ≤ 1/2`, centeredness, passivity, RH, or an
   admitted-fibre hypothesis.
3. The detail map contains no `sqrt` of a norm defect and no positive-part
   operation.
4. The exterior value is the independently proved theta/Xi seam.
5. The boundary companion is extracted from the same primitive CAP current.
6. The one-cell identity is proved before any limit or zero argument.
7. Tail limits are derived from integrability, not from a zero.
8. The global boundary pairing vanishes by rewriting with `hzero`, not by a
   separately assumed admission law.
9. An axiom audit reports no project-specific admission, critical-line, or RH
   premise.

## 10. Scientific decision point

If the finite identity (P1) closes from the authenticated incidence and Fold
tables, the remaining analytic and logical steps are already available and
should yield the intended passivity/reflection chain.

If (P1) fails, the residual matrix gives a concrete obstruction: it identifies
the exact additional local CAP edge or arithmetic coupling that the present
EEP rules do not contain.  In either case, this one finite symbolic identity
is now the decisive construction test.

## 11. Execution result

The construction test has now been executed in
`NativeEulerCAPSameCurrentPositiveGreen.lean`.

The authenticated theta router was serialized on the genuine five-role,
twenty-two-occurrence positive Hilbert carrier.  Lean proves, for the same
finite routed current,

\[
W(P\Psi)+D\Psi=\Psi,
\qquad
\langle W(P\Psi),D\Psi\rangle=0,
\]

and therefore

\[
\boxed{
\|\Psi\|^2=\|P\Psi\|^2+\|D\Psi\|^2.}
\]

The router's exterior and collar traces were also placed in one signed Green
port.  At a finite Euler boundary zero, the exterior value vanishes and hence
the signed boundary pairing vanishes; the internal collar is not discarded.

The finite test therefore succeeds through the genuine positive occurrence
ledger and the independently constructed Xi boundary.  It stops at one exact
intertwining statement:

\[
\boxed{
\text{the completed positive visible projection of the routed current}
=T_s\psi_s.}
\]

The module names the resulting completed identity
`HasCompletedSameCurrentPositiveGreenIdentity` and proves that it gives
zero-mode passivity and then Mathlib's exact `RiemannHypothesis` through the
existing reflection reduction.

It also proves the exact diagnostic classification

\[
\mathsf{EveryCompletedSameCurrentPositiveGreen}
\iff
\mathsf{NativeXiMellinModeSelection}.
\]

The reverse implication deliberately uses a radial detail built from the
square root of the desired norm defect.  It is included only to prove logical
equivalence; it is not accepted as a primitive incidence construction.

Thus the execution does **not** independently prove RH.  It proves that the
positive router, exterior Xi seam, and analytic completion are all available,
and that their remaining cross-carrier identification has exactly RH strength.
The obstruction is no longer a missing positive metric, missing tail, or
missing boundary.  It is the absence of a primitive arithmetic incidence law
whose positive coarsening is the parameter-weighted Mellin transfer rather
than the geometry-only unitary Hat shift.

The focused axiom audit reports only Lean/Mathlib's standard
`propext`, `Classical.choice`, and `Quot.sound` for the unconditional finite
ledger and boundary theorems.  The full project build succeeds with 4,191
jobs.
