# Intended proof of the Euler–theta spectral-state realization

![Proof roadmap](figures/euler-theta-spectral-state-proof-roadmap.png)

![Physical intuition](figures/euler-theta-spectral-state-physical-intuition.png)

> **Execution update (Wave 56).** The finite theta-source connection is now
> lifted to the actual positive CAP Hilbert fibre and proved symmetric.  The
> exact assembly test shows that the raw CAP companion does not preserve a
> nonzero closed diagonal seam.  The correction is also constructed: the
> positive-metric orthogonal compression to that seam is canonical and acts
> by the real scalar `3/2`.  The explicit bilateral theta source state is
> proved to enter this seam at every centered Xi zero.  Accordingly, the
> operator below must use the seam-compressed companion; simply adding the
> source connection to the uncompressed Wave-55 operator is ruled out.

> **Execution correction (Wave 57).** The natural full three-role assembly
> and the generalized pencil have now been calculated exactly.  Affine theta
> transport closes the reservoir row, and Xi-zero gluing makes the complete
> lower and upper port residuals agree.  Neither open three-role state is an
> ordinary vector eigenmode.  Applying the native division-free gauge does
> produce a nonzero generalized mode, but it does so for every complex
> parameter—including `I`.  Therefore Sections 5–10 below record the
> historical ordinary/rigged-Hilbert proposal, not a completed route.  The
> corrected remaining theorem is an independently constructed positive
> self-adjoint admission law that excludes the explicit nonreal generalized
> modes without assuming the critical-line conclusion.

## 0. Wave-57 acceptance result

The exact pointwise object is

\[
\mathcal L_K(Du)+\alpha\mathcal L_K(u)=0,
\qquad
\mathcal L_K(u)=-i\bigl(u'K-uK'\bigr).
\]

Both \(u=r_-\) and \(u=r_+\) satisfy this equation and have nonzero gauge
image for every \(\alpha\in\mathbb C\).  At a centered Xi zero they also
satisfy \(r_-=r_+\) at every logarithmic scale.  This is a rigorous closed
bilateral generalized mode.

However, setting \(\alpha=i\) gives an explicit nonreal generalized mode.
Consequently the implication

\[
\text{nonzero generalized mode}\Longrightarrow\alpha\in\mathbb R
\]

is false for the bare pencil.  A valid next construction must prove that the
Xi-zero mode belongs to a smaller positive self-adjoint spectral domain while
the nonreal modes do not.  Merely placing the pointwise solution in a dual
space or calling it a generalized eigenvector cannot supply that separation.

## 1. Executive target

Wave 55 proves that the parameter-free logarithmic theta/CAP transport
backbone

\[
\mathcal A_0=-i\frac{d}{dt}+S_{\mathrm{CAP}}
\]

has a unique self-adjoint closure on the completed positive chiral CAP
Hilbert carrier.  The remaining theorem must place the already constructed
bilateral Euler–theta port into the spectral representation of its
**canonically seam-compressed closed geometric system**.

For

\[
\alpha(\sigma,\tau)
=\tau+i\left(\frac12-\sigma\right),
\]

the desired conclusion is a nonzero legal state \(\Psi_{\sigma,\tau}\) such
that, whenever the intrinsic completed boundary vanishes,

\[
\Xi_{\mathrm{EEP}}(\sigma,\tau)=0,
\]

the full source-extended operator satisfies

\[
\mathcal A_\theta\Psi_{\sigma,\tau}
=-\alpha(\sigma,\tau)\Psi_{\sigma,\tau}.
\tag{1}
\]

The sign in (1) follows the current pencil convention and is immaterial for
spectral reality.  If \(\mathcal A_\theta\) is self-adjoint and
\(\Psi_{\sigma,\tau}\neq0\), then \(\alpha(\sigma,\tau)\) is real, hence

\[
\sigma=\frac12.
\tag{2}
\]

The existing native/classical Xi comparison then yields the formal
Riemann-hypothesis implication.

## 2. Why the remaining step sounds familiar

It is assembled from results already proved at separate levels:

| Component | Current status | Remaining use |
|---|---|---|
| Lower and upper centered theta modes | Proved | Build the two chiral scale profiles |
| Affine differential transport for both modes | Proved | Supply the reservoir row of (1) |
| Positive visible/source/reservoir port | Proved locally | Lift it to the completed `L²` carrier |
| Off-diagonal connection has zero Green defect | Proved locally | Preserve symmetry after adding the source coupling |
| Return seam is a fixed image of the Mellin seam | Proved | Close the auxiliary rows at a Xi zero |
| Bilateral seam closes at every centered Xi zero | Proved | Turn two open ports into one closed state |
| Theta/Mellin integrability and primitive tails vanish | Proved | Starting point for quantitative `L²` bounds |
| Positive transport backbone is self-adjoint | Proved unconditionally | Supply spectral reality once (1) is established |
| Full coupled state is in the closed domain | Not proved | Main analytic membership theorem |
| Full homogeneous vector equation (1) | Not proved | Main coupling/intertwining theorem |

Thus this is not another search for an operator.  It is a dependency-inversion
step: the arithmetic state must be constructed from the primitive tile port,
proved finite-energy, and then admitted to the already-closed geometric
operator.

## 3. The exact tile current

Let

\[
K(t)=\mathsf{centeredThetaKernelComplex}(t),
\]

and let \(p'(t)\) be the primitive pair-potential derivative already derived
from the authenticated finite theta atoms.  Define

\[
r_-(t)=\mathsf{centeredThetaMode}(\alpha)(t),
\qquad
r_+(t)=\mathsf{centeredThetaUpperMode}(\alpha)(t).
\]

The two three-role port states are

\[
Y_-(t)=(r_-(t),K(t),r_-(t)),
\qquad
Y_+(t)=(r_+(t),K(t),r_+(t)).
\tag{3}
\]

The full chiral current is

\[
\Psi_\alpha(t)=(Y_-(t),Y_+(t)).
\tag{4}
\]

Equation (3) is not an arbitrary encoding.  It is exactly the diagonal
polarization of the previously constructed positive source port: visible
and reservoir carry the same theta wave, while the source coordinate is the
native theta kernel.

At a centered Xi zero, the proved bilateral identity gives

\[
r_-(t)=r_+(t)\quad\text{for every }t,
\tag{5}
\]

and the adjoint-return seam vanishes.  Consequently the two open chiral
ports in (4) glue into one closed tile current.

## 4. Construct the full source-extended operator

### 4.1 Lift the finite source connection

The local source connection is

\[
C_{p'}(r,\kappa,\rho)
=\left(
i\frac{p'}2\rho,
-i\rho,
-i\frac{p'}2r+i\kappa
\right).
\tag{6}
\]

Its Green defect is already proved to vanish.  The next Lean construction
turns (6), with \(p'=p'(t)\), into a pointwise multiplication operator

\[
V_\theta:\mathcal H\to\mathcal H.
\tag{7}
\]

The required estimates are:

\[
p'\in L^\infty(\mathbb R),
\qquad
\|V_\theta\|\le C(1+\|p'\|_\infty),
\tag{8}
\]

and

\[
\langle V_\theta u,v\rangle
=\langle u,V_\theta v\rangle.
\tag{9}
\]

Boundedness should follow from the already proved smooth rapidly decaying
theta-atom formulas; (9) is the global integral lift of the finite zero-Green-
defect identity.

### 4.2 Compress the companion and preserve self-adjointness

The initially proposed uncompressed definition was

\[
\mathcal A_\theta
=\mathcal A_0+V_\theta,
\qquad
\mathcal D(\mathcal A_\theta)=\mathcal D(\mathcal A_0).
\tag{10}
\]

Wave 56 proves that this cannot be the final operator: the raw companion maps
a nonzero diagonal seam out of that seam.  Let
\(P_{\mathrm{seam}}\) be the now-proved positive-metric orthogonal projection
onto equal lower/upper CAP channels.  The corrected companion is

\[
S_{\mathrm{closed}}
=P_{\mathrm{seam}}S_{\mathrm{CAP}}P_{\mathrm{seam}}.
\]

On a closed state \((u,u)\),

\[
S_{\mathrm{closed}}(u,u)=\frac32(u,u).
\]

The source connection preserves the same seam.  The corrected operator must
therefore use this compressed companion.  Once the full three-role
differential/source part is constructed and proved symmetric, bounded
perturbation or a direct deficiency-index calculation must give

\[
\mathcal A_\theta^*=\mathcal A_\theta.
\tag{11}
\]

If the exact lift of (6) is not bounded, the replacement gate is a
Kato–Rellich estimate

\[
\|V_\theta u\|
\le a\|\mathcal A_0u\|+b\|u\|,
\qquad a<1.
\tag{12}
\]

No spectral parameter, zero, or critical-line statement may occur in
(7)–(12).

### 4.3 Close the chiral return seam

The local source port has auxiliary visible/source return rows.  The
bilateral construction cancels them between the two opposite chiral copies.
Formally, define a bounded seam map \(\Gamma\) and the closed legal subspace

\[
\mathcal H_{\rm seam}=\ker\Gamma.
\tag{13}
\]

Wave 56 already constructs \(P_{\mathrm{seam}}\), proves it orthogonal and
idempotent, and proves that the explicit Xi-zero state belongs to its range.
The remaining continuous-domain theorem must prove either:

1. \(\mathcal H_{\rm seam}\) reduces \(\mathcal A_\theta\), so restriction
   remains self-adjoint; or
2. the coupled graph is a self-adjoint linear relation on the seam quotient.

The first route is preferable.  The second remains mathematically exact if
the gauge has a nontrivial kernel.

## 5. Prove the Xi-zero state is finite energy

This is the first place where the Xi-zero hypothesis is allowed.

Without seam closure, the lower primitive can retain a nonzero far-field
constant, and multiplication by \(e^{-i\alpha t}\) need not give an `L²`
state.  At a zero, (5) rewrites the lower primitive as the negative upper
tail on the right and the upper primitive as the negative lower tail on the
left.  The constant far-field part disappears.

The intended estimates are, for suitable \(c,C_m>0\),

\[
|K^{(m)}(t)|\le C_m e^{-c e^{2|t|}},
\tag{14}
\]

and therefore, at a zero,

\[
|r_\pm(t)|+|r_\pm'(t)|
\le C_{\alpha}e^{|\operatorname{Im}\alpha||t|}
e^{-c e^{2|t|}}.
\tag{15}
\]

The double-exponential theta decay dominates every fixed exponential factor,
so

\[
\Psi_\alpha\in L^2,
\qquad
\Psi_\alpha'\in L^2,
\qquad
V_\theta\Psi_\alpha\in L^2.
\tag{16}
\]

This is stronger than the existing qualitative tail limits.  It is the
quantitative theorem needed to turn the closed port into a Hilbert state.

## 6. Prove domain membership

Wave 55 already proves that the minimal closure equals the maximal operator.
Accordingly, it is enough to prove the concrete maximal-domain conditions:

1. \(\Psi_\alpha\in L^2\);
2. \(\Psi_\alpha\) is locally absolutely continuous;
3. the weak derivative agrees with the existing pointwise derivative;
4. \((-i\partial_t+S_{\rm CAP}+V_\theta)\Psi_\alpha\in L^2\); and
5. the seam condition \(\Gamma\Psi_\alpha=0\) holds.

Then

\[
\Psi_\alpha\in\mathcal D(\mathcal A_\theta).
\tag{17}
\]

The current derivative theorems supply items 2–3; estimates (15)–(16) supply
items 1 and 4; the existing Mellin-seam theorem supplies item 5.

## 7. Prove the homogeneous spectral equation

The lower and upper modes already satisfy

\[
r_\pm'=-i\alpha r_\pm+K.
\tag{18}
\]

The proved local port identity converts (18) into the reservoir row of the
homogeneous coupled equation.  The visible and source rows are precisely the
adjoint returns; after imposing the bilateral seam relation, those returns
cancel.  Summing the two chiral copies therefore gives

\[
(\mathcal A_\theta+\alpha)\Psi_\alpha=0
\tag{19}
\]

in `L²`, not merely pointwise in one selected row.

The acceptance test is important: (19) must be obtained by expanding the
primitive connection (6), applying (18), and using the already proved seam
identity.  It must not be installed as a field of a completion structure.

## 8. Prove nonvanishing

The source coordinate in (3) is \(K\), and the native theta kernel is
strictly positive at the central scale.  Thus

\[
\Psi_\alpha\neq0.
\tag{20}
\]

Alternatively the existing division-free gauge visibility theorem gives a
coordinate-free nonvanishing proof.

## 9. Spectral reality and the final implication

From (11), (17), (19), and (20),

\[
\begin{aligned}
-\alpha\|\Psi_\alpha\|^2
&=\langle\mathcal A_\theta\Psi_\alpha,
            \Psi_\alpha\rangle\\
&=\langle\Psi_\alpha,
            \mathcal A_\theta\Psi_\alpha\rangle\\
&=-\overline\alpha\|\Psi_\alpha\|^2.
\end{aligned}
\]

Nonvanishing gives \(\alpha=\overline\alpha\), hence

\[
\operatorname{Im}\alpha
=\frac12-\sigma=0.
\tag{21}
\]

Therefore every native Xi zero lies on \(\sigma=1/2\).  Only after (21) is
proved should the existing native/classical Xi equivalence and Mathlib
reduction be invoked.

## 10. Rigged-Hilbert fallback

The `L²` route should be attempted first because Xi-zero tail cancellation
may actually localize the mode.  If a required estimate in (15)–(16) fails,
use the rigged triple

\[
\Phi=\mathcal S(\mathbb R;\mathbb C^{12})
\subset\mathcal H
\subset\Phi'.
\tag{22}
\]

Then:

1. prove \(\mathcal A_\theta\Phi\subseteq\Phi\);
2. define the port as a continuous functional in \(\Phi'\);
3. prove the weak equation
   \(\Psi_\alpha((\mathcal A_\theta+\alpha)\varphi)=0\) for every
   \(\varphi\in\Phi\);
4. prove the nonreal resolvent preserves \(\Phi\); and
5. use the resolvent to show a nonzero generalized eigenfunctional cannot
   have nonreal parameter.

This fallback is legitimate only after the test-space invariance and
resolvent action are proved.  Merely calling a pointwise solution a
“generalized eigenvector” is insufficient.

## 11. Lean implementation sequence

1. `NativeContinuousThetaSourceCouplingLift.lean`
   - lift (6) to `L²`; prove boundedness and symmetry.
2. `NativeContinuousThetaFullSelfAdjoint.lean`
   - define (10); prove self-adjointness by bounded perturbation.
3. `NativeContinuousThetaSeamSubspace.lean`
   - define (13); prove reducing-subspace or self-adjoint-relation closure.
4. `NativeContinuousThetaModeTailBounds.lean`
   - prove (14)–(16) at a centered Xi zero.
5. `NativeContinuousThetaEulerModeDomain.lean`
   - construct (3)–(4) in `L²`; prove (17) and (20).
6. `NativeContinuousThetaEulerModeEquation.lean`
   - derive the full vector equation (19) from primitive port identities.
7. `NativeContinuousThetaSpectralReality.lean`
   - prove (21), the native critical-line law, and the existing formal RH
     implication.
8. If and only if step 4 fails:
   `NativeContinuousThetaRiggedSpectralMode.lean`
   - implement the fallback (22).

## 12. Non-circular acceptance tests

- \(\mathcal A_\theta\) and its domain are defined before a zero or spectral
  parameter appears.
- The source coupling is derived from the authenticated primitive theta/CAP
  incidence, not from a desired eigen-equation.
- Self-adjointness is proved by operator theory, not declared in a structure.
- The Xi-zero hypothesis is used only for bilateral seam and tail
  cancellation.
- `L²` or distributional membership is proved quantitatively.
- The complete vector equation is proved; a single reservoir row is not
  substituted for it.
- The mode is proved nonzero.
- No critical-line, passivity, weighted-admission, or RH-equivalent premise
  appears upstream of spectral reality.

## 13. Zoomed-out physical intuition

The self-adjoint backbone is the lossless tiled waveguide.  The theta source
connection is a set of local valves coupling the visible wave to an elastic
reservoir.  One lower-boundary solution and one upper-boundary solution are
open waves: each can retain a far-field tail and therefore need not store
finite total energy.

At a Xi zero, the two chiral completions meet with exactly opposite return
seams.  Their far-field components cancel, leaving a localized wave packet
inside the infinite Hat hierarchy.  Quantitative theta decay is what proves
that the stored energy is finite.  Once that packet belongs to a genuinely
self-adjoint guide, it cannot grow or decay exponentially with logarithmic
scale.  Its scale frequency is real, which is precisely the centered
critical-line condition.
