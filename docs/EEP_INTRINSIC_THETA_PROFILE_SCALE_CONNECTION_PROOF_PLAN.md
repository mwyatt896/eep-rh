# The intrinsic theta-profile scale connection

## Execution result

The carrier-first part of this plan is now implemented and machine checked.
The fixed logarithmic translation acts unitarily on the complete continuous
theta/CAP profile, lifts coordinatewise to authenticated Hat occurrences, and
commutes with both legal refinement and its adjoint coarsening.  The centered
Mellin factor is produced only at readout:

\[
  M_{R,\alpha}(S_af)
  =e^{i\alpha a}
    \bigl(C^-_{R,a,\alpha}(f)+M_{R,\alpha}(f)
      +C^+_{R,a,\alpha}(f)\bigr).
\]

The proposed next Green step was then tested against the primitive
visible/detail split.  Define

\[
  \Delta_{n,a,\lambda}(p)
  =\widehat S_{a,n+1}W_np-\lambda W_np.
\]

Because full-profile translation commutes with legal refinement, Lean proves

\[
  \Delta_{n,a,\lambda}(p)
  =W_n(S_ap-\lambda p).
\]

Consequently,

\[
  D_n\Delta_{n,a,\lambda}(p)=0,
  \qquad
  P_n\Delta_{n,a,\lambda}(p)=S_ap-\lambda p.
\]

This also holds when `p` is the genuine finite canonical Euler--theta
profile.  Thus the existing occurrence-detail projector cannot provide the
positive Green remainder envisioned in Section 5: the entire scale defect is
still in the visible refinement range.  Exact state-level replacement by

\[
  S_ap=e^{i\alpha a}p,
  \qquad p\ne0,
\]

would not be a harmless transport law.  Unitarity forces
`|exp(i alpha a)| = 1`, hence `Im(alpha)=0` for `a != 0`; in classical
coordinates this is already `Re(s)=1/2`.

Therefore Sections 1--4 are complete, while the proposed positive local
identity in Section 5 is refuted for the present refinement/detail split.
No telescoping or completion was entered.  A viable continuation needs an
independently authenticated arithmetic/scale connection that routes the
canonical scale defect into a genuine orthogonal or oriented reservoir; it
cannot be obtained from the existing conditional-expectation detail
projector alone.

Machine-checked sources:

- `EEPRH/AnalyticEEP/NativeThetaProfileLogShift.lean`
- `EEPRH/AnalyticEEP/NativeThetaProfileOccurrenceScaleAction.lean`
- `EEPRH/AnalyticEEP/NativeFiniteThetaMellinTranslationCovariance.lean`
- `EEPRH/AnalyticEEP/NativeThetaProfileScaleGreenAudit.lean`
- `EEPRH/Tests/NativeThetaProfileScaleGreenAudit.lean`

## Executive correction

The preceding audit proved that the existing source node has the exact law

\[
  P_n(W_n p+d_\theta)=p,
\]

because the theta source is placed in the orthogonal detail space
`ker(P_n)`.  This is correct source routing, but it cannot create the Mellin
multiplier.  Requiring the same coarsening to satisfy

\[
  P_n(W_n p+d_\theta)=m_s p
\]

on a nonzero parent is equivalent to `Re(s)=1/2`.

The repair is not another source detail and is not a modified scalar
normalization.  The coefficient of every Hat occurrence is already a complete
function of logarithmic scale.  A fixed logarithmic translation must act on
that function **before** occurrence coarsening.  The multiplier then appears
only after the Mellin readout by a change of variables.

![Corrected intrinsic profile-translation plan](assets/eep-corrected-profile-translation-proof-plan-v1.png)

![Physical intuition for the moving scale profile](assets/eep-moving-scale-profile-physical-intuition-v1.png)

## 1. Fixed logarithmic-scale action

Let

\[
  a=\log\eta,
  \qquad
  (S_af)(t)=f(t-a),
\]

where `eta` is the Hat inflation factor.  On the unweighted logarithmic
`L^2` carrier, `S_a` is a parameter-independent unitary.  It acts on every
prime, Archimedean, pole, source, reservoir, collar, boundary, and chiral
coordinate simultaneously.  It therefore preserves the entire current; it
is not a scalar gauge readout.

Lean objects to construct:

```lean
def thetaProfileLogShift (a : R) :
    ContinuousThetaCAPCoefficientHilbert ≃L[C]
      ContinuousThetaCAPCoefficientHilbert

theorem thetaProfileLogShift_norm ...
theorem thetaProfileLogShift_add ...
theorem thetaProfileLogShift_comp ...
```

The first implementation should use the translation invariance of Lebesgue
measure on the existing `Lp` carrier.  No spectral parameter occurs here.

## 2. Lift the scale action to authenticated Hat occurrences

Apply `S_a` pointwise to the coefficient profile at every legal occurrence:

\[
  (\widehat S_{a,n}X)(o)=S_a(X(o)).
\]

Combine it with the fixed role, orientation, chirality, and source routing
already authenticated by the Hat/CAP incidence tables.  Denote the resulting
operator by

\[
  \widehat A_n=C_n\widehat S_{a,n}.
\]

`C_n` may permute or sign the existing typed roles, but it may not depend on
`s`, a Xi zero, a desired norm defect, or the critical line.

First commuting theorem:

\[
  P_n\widehat S_{a,n}=S_aP_n.
\]

This should follow because `P_n` acts on Hat occurrence addresses while
`S_a` acts on their coefficient profiles.  The theorem is useful but not yet
RH-strength: it says that the full profile is transported correctly.

## 3. Construct the canonical Euler--theta current in this carrier

For each parameter `s`, level `n`, and authenticated occurrence `o`, define

\[
  \Theta_{s,n,o}(t)
\]

directly from the already formalized prime-power, centered-theta/gamma, pole,
source, reservoir, collar, and exterior-boundary formulas.  Then set

\[
  \Theta_{s,n}=\sum_o\Theta_{s,n,o}.
\]

The spectral parameter belongs only to this canonical vector.  The carrier,
incidence maps, scale translation, and positive metric remain fixed.

Required source theorems:

1. source readout recovers the existing finite Euler source values;
2. profile readout recovers the existing bilateral theta profile;
3. refinement preserves the authenticated role and chirality labels;
4. the cutoff boundary is an explicit collar current, not an arbitrary
   witness.

## 4. Mellin covariance: where the multiplier actually belongs

Define the finite Mellin port on the canonical profile by

\[
  \mathcal M_{s,R}(f)
  =\int_{-R}^{R}
      e^{(s-1/2)t}\,\rho(f(t))\,dt,
\]

where `rho` is the fixed arithmetic-role readout.  Put

\[
  \lambda_s=e^{a(s-1/2)}=\eta^{s-1/2},
  \qquad |\lambda_s|=m_s.
\]

A direct translation of the integration variable must prove

\[
  \mathcal M_{s,R}(S_af)
  =\lambda_s\mathcal M_{s,R}(f)
   +E_{s,R+a}(f)-E_{s,R}(f).
\]

This is the precise replacement for the refuted state equation.  It does
**not** say `S_a f = lambda_s f`; it says that one fixed translation has the
expected covariance under the Mellin port.  At finite cutoff the two endpoint
terms must remain visible.

## 5. The non-circular local theorem: a polarized Green identity

A scalar energy identity is too easy to reverse-engineer.  The decisive
theorem should be proved simultaneously for two parameters `s` and `w`:

\[
\boxed{
  (1-\lambda_s\overline{\lambda_w})K_n(s,w)
  =G_n(s,w)+B_{n+1}(s,w)-B_n(s,w).}
\]

Here

\[
  K_n(s,w)=\langle\Psi_{s,n},\Psi_{w,n}\rangle,
  \qquad
  G_n(s,w)=\langle D_{s,n},D_{w,n}\rangle,
\]

and

\[
  D_{s,n}=(I-W_nP_n)\widehat A_n\Theta_{s,n+1}.
\]

`B_n` is the explicit collar/exterior boundary pairing.  The identity must be
derived occurrence by occurrence from the fixed cross-role CAP incidence and
the theta source decomposition.

Why polarization matters:

- `G_n` is automatically a positive-semidefinite kernel because it is a
  Gram pairing of constructed detail currents;
- the off-diagonal identity prevents defining a convenient nonnegative
  scalar separately for each `s`;
- the operator and its feature map are fixed before any zero is selected;
- setting `w=s` gives the required positive diagonal law

\[
  (1-|\lambda_s|^2)K_n(s,s)
  =\|D_{s,n}\|^2+B_{n+1}(s,s)-B_n(s,s).
\]

This is the first genuinely load-bearing theorem.  If the primitive
incidence calculation does not produce it, this route fails locally and no
completion should be attempted.

## 6. Telescope and complete

Sum the polarized finite identity through hierarchy depth `N`.  Every
internal collar appears with opposite orientations at adjacent levels, hence
cancels:

\[
  (1-\lambda_s\overline{\lambda_w})K_{<N}(s,w)
  =\sum_{n<N}G_n(s,w)+B_N(s,w)-B_0(s,w).
\]

Pass to the inverse-limit EEP current using the already constructed coherent
Hat tower.  Separately prove that the two logarithmic cutoff tails vanish for
the canonical theta current.  Completion must yield

\[
  (1-\lambda_s\overline{\lambda_w})K(s,w)
  =G(s,w)+B_\infty(s,w).
\]

The completion cannot be used to conceal a failed finite identity.

## 7. Xi-zero closure and the critical line

Prove that the completed exterior boundary factors through the completed
Euler/Xi seam.  At a Xi zero,

\[
  B_\infty(s,s)=0.
\]

The diagonal polarized identity then gives

\[
  (1-|\lambda_s|^2)K(s,s)=G(s,s)\ge0.
\]

The existing nonvanishing theorem must supply `K(s,s)>0`.  Hence

\[
  |\lambda_s|\le1
  \quad\Longrightarrow\quad
  \operatorname{Re}(s)\le\tfrac12.
\]

Critical reflection gives the opposite inequality and therefore
`Re(s)=1/2`.

## Exact Lean dependency order

1. `NativeThetaProfileLogShift`
2. `NativeThetaProfileOccurrenceScaleAction`
3. `NativeCanonicalEulerThetaOccurrenceCurrent`
4. `NativeFiniteThetaMellinTranslationCovariance`
5. `NativePolarizedEulerThetaCAPGreenIdentity`
6. `NativePolarizedEulerThetaCAPTelescoping`
7. `NativeCompletedEulerThetaCAPGreenIdentity`
8. `NativeXiZeroEulerThetaBoundaryClosure`
9. `NativeEulerThetaCriticalLineDeduction`

Each module receives a focused axiom audit before the next analytic layer is
entered.

## Non-circular acceptance tests

The route succeeds only if all of the following hold:

1. `S_a`, `A_hat,n`, the metric, and every role map are fixed before `s`;
2. `lambda_s` is obtained by change of variables in the Mellin port, not
   inserted into the occurrence operator;
3. the local Green identity is proved for two independent parameters;
4. its positive kernel is a Gram kernel of explicit detail currents;
5. boundary terms are explicit finite collars and telescope algebraically;
6. Xi-zero closure is used only after the finite identity and completion;
7. no graph-admission, passivity, critical-line, or RH-equivalent premise is
   present in the final theorem dependencies.

## Scientific boundary

Steps 1--4 are concrete extensions of infrastructure already present in the
project.  Step 5 is the decisive new theorem.  Its diagonal is strong enough
to imply the forward critical-line inequality after boundary closure, so it
cannot be assumed, defined as a desired defect, or inferred merely from the
fact that the Hat and Mellin objects share a parameter.  The purpose of the
polarized construction is to make its success or failure objectively
auditable at one finite Hat/CAP cell before any global RH claim is made.
