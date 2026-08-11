# The continuous logarithmic-scale theta--CAP pencil

## Purpose

The discrete bilateral Hat-scale model has completed its audit role.  Its
normalized adjacency

\[
A_{\mathbb Z}=\frac{U+U^{-1}}2
\]

is symmetric and contractive, but bounded.  It therefore cannot be the final
operator whose spectral parameters contain the unbounded ordinates of the
zeros of the completed zeta function.

The required replacement is not a different tiling construction.  It is the
infinitesimal version of the same inflation hierarchy.  Write

\[
x=\log t\in\mathbb R,
\qquad
D=-i\frac d{dx}.
\]

Integer inflation levels remain the discrete skeleton, while translation in
the continuous variable `x` records arbitrary motion between scales.  The
operator `D` is unbounded, as a generator carrying unbounded spectral
frequencies must be.

![Why the scale generator must be continuous](figures/continuous-scale-generator-vs-discrete-audit.png)

## What is already available

The project already contains the following independent pieces.

1. The explicit centered theta kernel `K(x)` and the lower and upper theta
   primitives.
2. The bilateral seam theorem: the lower and upper modes differ by the full
   centered Mellin transform.
3. The unconditional normalization of that Mellin transform to the completed
   Xi function.
4. The positive four-channel chiral CAP embedding and its injectivity.
5. The authenticated finite CAP companion/orientation laws.
6. The abstract spectral lemma: a nonzero mode of a positive symmetric pencil
   has real centered parameter.
7. The conversion

   \[
   \alpha(\sigma,\tau)
   =\tau+i\left(\frac12-\sigma\right),
   \qquad
   \operatorname{Im}\alpha=0
   \Longleftrightarrow
   \sigma=\frac12.
   \]

The pointwise continuous pencil has now been constructed from explicit
formulas, together with strict kernel positivity, a parameter-independent
differentiability domain, Xi-seam gluing, and visible nondegeneracy.  The
execution result is recorded in
`EEP_CONTINUOUS_THETA_CAP_PENCIL_EXECUTION.md`.  What remains is the positive
Hilbert completion and Green symmetry of this explicit function-space pair.

## The proposed carrier

Let `E_CAP` be the two-channel lower/upper CAP fibre.  Its positive
four-channel readout is the already constructed injective map

\[
\mathcal E_P:E_{\mathrm{CAP}}\longrightarrow E_P,
\]

where the induced Gram matrix is positive definite.

The coefficient Hilbert space is

\[
\mathcal H=L^2(\mathbb R,dx;E_P).
\]

The operator domain must be chosen before any zero or spectral parameter is
mentioned.  Start with smooth compactly supported two-channel CAP currents
obeying the authenticated local incidence relations, and close them in the
graph norm controlling the gauge and gauged derivative:

\[
\|u\|_{\mathcal D}^2
=\|\mathcal L_\Theta u\|_{\mathcal H}^2
+\|\mathcal L_\Theta D u\|_{\mathcal H}^2.
\]

This produces a parameter-independent domain `D_CAP,Theta`.  It cannot be
defined as the span of Xi modes, and it cannot include critical-line
admission as a field.

## The explicit bilateral mode

For a centered parameter `alpha`, set

\[
F^-_\alpha(x)
=\int_{-\infty}^{x}e^{i\alpha y}K(y)\,dy,
\qquad
F^+_\alpha(x)
=-\int_x^{\infty}e^{i\alpha y}K(y)\,dy,
\]

and

\[
u^-_\alpha(x)=e^{-i\alpha x}F^-_\alpha(x),
\qquad
u^+_\alpha(x)=e^{-i\alpha x}F^+_\alpha(x).
\]

The two-channel current is

\[
\Psi_\alpha(x)=\bigl(u^-_\alpha(x),u^+_\alpha(x)\bigr).
\]

The existing seam identity is

\[
u^-_\alpha(x)-u^+_\alpha(x)
=e^{-i\alpha x}\int_{\mathbb R}e^{i\alpha y}K(y)\,dy.
\]

After the proved normalization of the integral, a Xi zero makes the two
channels glue at one cut and hence at every cut.  This creates one bilateral
mode; it does not assume that `alpha` is real.

## The local differential identity

Let

\[
\phi(x)=-\log K(x),
\qquad
\mathcal L_\Theta f
=Df+(D\phi)f
=e^{-\phi}D(e^\phi f)
=K D\!\left(\frac fK\right).
\]

The calculation to formalize is short but load-bearing.

### Lemma 1: derivative of the primitive

For either the lower or upper primitive,

\[
\frac d{dx}u^\pm_\alpha(x)
=-i\alpha u^\pm_\alpha(x)+K(x).
\]

Therefore

\[
(D+\alpha)u^\pm_\alpha=-iK.
\tag{1}
\]

This uses differentiation of the `Iic` and `Ioi` integrals and the
super-exponential theta bounds.  It does not use `Xi(alpha)=0`.

### Lemma 2: the theta kernel is the gauge-null direction

Because `phi=-log K` and `K>0`,

\[
\mathcal L_\Theta K
=DK+(D\phi)K
=0.
\tag{2}
\]

### Lemma 3: the pointwise pencil equation

Apply `L_Theta` to (1) and use (2):

\[
\mathcal L_\Theta D u^\pm_\alpha
+\alpha\mathcal L_\Theta u^\pm_\alpha
=-i\mathcal L_\Theta K
=0.
\tag{3}
\]

After channelwise CAP embedding, define

\[
L=\mathcal E_P\mathcal L_\Theta,
\qquad
G=\mathcal E_P\mathcal L_\Theta D.
\]

Equation (3) becomes

\[
G\Psi_\alpha+\alpha L\Psi_\alpha=0.
\tag{4}
\]

The derivation contains no division by Xi, no square root of a desired
defect, and no critical-line premise.

## From a pointwise identity to an operator theorem

Equation (4) is not sufficient by itself.  Four domain statements must be
proved.

### 1. Theta regularity and positivity — proved

Strict positivity and global differentiability are now derived directly from
the Jacobi/theta series and reciprocal symmetry.  They no longer occur as a
field of `CenteredThetaGaugeAnalyticLaws` in the concrete route.

### 2. Bilateral domain membership

For every zero parameter in the classical critical strip, prove that the
closed bilateral mode satisfies

\[
L\Psi_\alpha\in\mathcal H,
\qquad
G\Psi_\alpha\in\mathcal H,
\]

and is the graph-norm limit of compactly supported legal CAP currents.  The
lower tail, upper tail and Xi seam theorems already provide the required
decomposition; this step packages their estimates into membership in one
operator domain.

### 3. Symmetry on the completed domain

On compactly supported test currents prove the finite Green identity

\[
\langle Gf,Lg\rangle_{\mathcal H}
-\langle Lf,Gg\rangle_{\mathcal H}
=\text{outer log-scale boundary}
+\text{internal CAP seams}.
\tag{5}
\]

The CAP incidence/orientation laws cancel all internal seams.  Compact
support kills the outer boundary.  Continuity in the graph norm then extends
the identity to the closed domain:

\[
\langle Gf,Lg\rangle
=\langle Lf,Gg\rangle.
\tag{6}
\]

The project already has the fibre metric, orientation and abstract symmetry
machinery.  What remains here is its instantiation on the unbounded
log-scale graph domain.  This is part of constructing the continuous
realization, rather than a new search for a metric.

### 4. Visible nondegeneracy — proved

Prove

\[
L\Psi_\alpha\ne0.
\tag{7}
\]

Since `L_Theta f=K D(f/K)`, equality to zero makes `f/K` constant.  Lean now
combines the explicit transport equation, evenness at the central scale,
strict positivity, and global integrability of `K` to derive a contradiction.
The proof applies independently to both lower and upper modes.

## The completed spectral deduction

At a Xi zero, (4), (6), and (7) give

\[
\begin{aligned}
\langle G\Psi_\alpha,L\Psi_\alpha\rangle
&=\langle L\Psi_\alpha,G\Psi_\alpha\rangle,\\
-\overline\alpha\,\|L\Psi_\alpha\|^2
&=-\alpha\,\|L\Psi_\alpha\|^2.
\end{aligned}
\]

Consequently

\[
(\alpha-\overline\alpha)\|L\Psi_\alpha\|^2=0.
\]

Visible nondegeneracy forces `Im(alpha)=0`.  Since

\[
\operatorname{Im}\alpha(\sigma,\tau)=\frac12-\sigma,
\]

the zero has `sigma=1/2`.  The already proved native/classical Xi agreement
then supplies Mathlib's exact `RiemannHypothesis` conclusion.

This final deduction is already formalized abstractly.  The open task is to
construct the concrete continuous inhabitant satisfying its premises.

![Constructing the continuous theta--CAP pencil](figures/continuous-theta-cap-pencil-proof-route.png)

## Lean implementation sequence

| File | Construction or theorem | Acceptance condition |
|---|---|---|
| `NativeCenteredThetaKernelRegularity.lean` | Strict positivity and global differentiability of `K` | **Complete** |
| `NativeCenteredThetaModeDifferential.lean` | Primitive derivatives and lower/upper transport | **Complete** |
| `NativeDivisionFreeThetaCAPPencil.lean` | Pointwise lower/upper and bilateral pencil | **Complete** |
| `NativeContinuousThetaGraphDomain.lean` | Parameter-independent differentiability domain | **Complete** |
| `NativeContinuousThetaVisibility.lean` | Nonzero visible lower/upper gauge | **Complete** |
| `NativeContinuousLogScaleCAPCarrier.lean` | Positive function-space norm and closed graph domain | Remaining |
| `NativeBilateralThetaModeDomain.lean` | Finite graph norm and closure approximation | Remaining |
| `NativeContinuousThetaCAPGreen.lean` | Green identity and extension of symmetry | Remaining decisive theorem |
| `NativeContinuousEulerThetaPencil.lean` | Inhabitant of `CenteredThetaCAPPencil` | Follows from the three preceding completion items |
| `NativeContinuousEulerThetaRH.lean` | `theorem eep_riemannHypothesis : RiemannHypothesis` | Conditional implication already proved; unconditional theorem awaits completion |

## Non-circular acceptance tests

The construction passes only if all of the following hold.

1. `K`, the operator domain, `L`, and `G` are defined without a zero or a
   critical-line condition.
2. The differential identity is obtained by differentiation and the gauge
   null identity, never by dividing by Xi.
3. The CAP contribution to the Green identity is derived from authenticated
   incidence/orientation data.
4. The operator domain is independent of `alpha`.
5. The bilateral mode is proved square-integrable and visible; these are not
   fields added to the definition.
6. The final theorem has no hypothesis named admission, passivity,
   critical-line law, weighted completion, or RH.

## Physical interpretation

The discrete construction tells us which supertile ring is adjacent to the
next.  It is the plumbing diagram.  The continuous construction describes
flow through that plumbing at every intermediate logarithmic scale.  The
theta kernel is the equilibrium profile; `L_Theta` measures departure from
that profile.  The lower and upper currents enter from opposite ends of the
infinite hierarchy.  A Xi zero is exactly the condition that their seam
closes.

The positive CAP metric measures the remaining visible current after local
chiral seams cancel.  Symmetry says that the same current ledger is obtained
whether scale motion is applied before or after observation.  If the seam is
closed and the current is nonzero, a complex growth component would make the
two ledgers disagree.  Hence a mode admitted by the completed symmetric
carrier must have real `alpha`.

That is the precise sense in which the proposed fix is innate to the tiling
picture: the Hat/CAP system supplies the positive oriented fibre and seam
cancellation; continuous log-scale translation supplies the unbounded Euler
motion; the bilateral theta current ties the two together.
