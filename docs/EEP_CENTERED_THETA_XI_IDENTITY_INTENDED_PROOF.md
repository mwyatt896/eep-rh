# The centered theta–Xi bridge: completed formal proof

## Executive result

The formerly assumed centered theta–Xi identity is now proved globally in
Lean.  With

\[
s=\frac12+i\alpha
\]

and the differentiated theta kernel

\[
K(t)=\pi t^{9/2}\sum_{n\ge1}n^2
\bigl(2\pi n^2-3t^{-2}\bigr)e^{-\pi n^2t^2},
\]

the verified theorem is

\[
\boxed{
2\int_{-\infty}^{\infty}K(e^x)e^{i\alpha x}\,dx
=\Xi_{\mathrm{EEP}}(\alpha)
}
\qquad(\alpha\in\mathbb C).
\]

The factor two is derived from the explicit Gamma calculation.  It is not a
convention inserted into an analytic-law structure.

The formal endpoint is:

```lean
theorem normalizedCenteredThetaMellinTransform_eq_centeredXiEEP :
    normalizedCenteredThetaMellinTransform = centeredXiEEP
```

and its pointwise form:

```lean
theorem normalizedCenteredThetaMellinTransform_eq_centeredXiEEP_apply
    (alpha : ℂ) :
    normalizedCenteredThetaMellinTransform alpha = centeredXiEEP alpha
```

![Completed bridge](figures/centered-theta-xi-proof-roadmap-v2.png)

## 1. Primitive arithmetic source

The proof begins with the full arithmetic theta clock

\[
\Theta(y)=1+2\sum_{n\ge1}e^{-\pi n^2y}.
\]

The existing arithmetic Poisson theorem gives its reciprocal-scale law

\[
\Theta(y)=y^{-1/2}\Theta(1/y).
\]

Lean first proves termwise differentiability of the Gaussian series using a
summable local majorant.  Differentiating the reciprocal identity twice then
constructs the invariant current

\[
\mathcal I(y)
=y^{9/4}\Theta''(y)+\frac32y^{5/4}\Theta'(y)
\]

and proves

\[
\mathcal I(y)=\mathcal I(1/y).
\]

At square scale this current is exactly the published centered kernel:

\[
\mathcal I(t^2)=K(t).
\]

Therefore

\[
K(t)=K(1/t),
\qquad
K(e^{-x})=K(e^x).
\]

This is the authenticated arithmetic-source decomposition: the kernel is
derived from the primitive theta source and its scale derivatives, not added
as an unrelated analytic readout.

## 2. Exact half-plane normalization

For \(\operatorname{Re}(s)>1\), Lean justifies the infinite sum and Mellin
integral interchange by summable \(L^1\)-norms.  Each mode reduces to two
Gamma integrals.  Their recurrence collapses to

\[
\Gamma\!\left(\frac{s}{2}+2\right)
-\frac32\Gamma\!\left(\frac{s}{2}+1\right)
=\frac{s(s-1)}4\Gamma\!\left(\frac{s}{2}\right).
\]

Summing the Dirichlet modes proves

\[
\int_{-\infty}^{\infty}K(e^x)e^{i\alpha x}\,dx
=\frac14s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s).
\]

Under the project's normalization

\[
\xi(s)=\frac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s),
\]

this is exactly \(2T(\alpha)=\Xi_{\mathrm{EEP}}(\alpha)\).

## 3. Genuine bilateral convergence

The proof does not rely on Mathlib's total value for a divergent integral.
It proves:

```lean
theorem integrable_centeredThetaMellinDensity
    (alpha : ℂ) : Integrable (...)
```

for every complex \(\alpha\).

The positive logarithmic tail is controlled by arbitrarily strong real
Mellin weights.  The negative tail is folded onto the positive tail using
the proved identity \(K(e^{-x})=K(e^x)\).  Thus both directions of the Hat
scale hierarchy are genuine Bochner integrals for every parameter.

## 4. Entire dependence on the spectral parameter

For each center in the complex plane, the derivative density is dominated on
the unit parameter ball by the sum of two pure-imaginary endpoint densities.
Those two densities are globally integrable by the preceding two-tail result.
Differentiation under the integral therefore proves:

```lean
theorem differentiable_centeredThetaMellinTransform :
    Differentiable ℂ centeredThetaMellinTransform

theorem differentiable_normalizedCenteredThetaMellinTransform :
    Differentiable ℂ normalizedCenteredThetaMellinTransform
```

Hence the normalized bilateral transform is entire.

## 5. Global identity

`centeredXiEEP` is independently entire.  The two entire functions agree on
the nonempty open Euler half-plane established by the termwise calculation.
Analytic uniqueness therefore extends their equality to every complex
parameter.  No statement about zeros, critical-line admission, passivity, or
RH is used in this continuation.

## 6. CAP seam integration

The downstream CAP module now proves unconditionally:

```lean
theorem centeredThetaMellinIntegrable_all (alpha : ℂ) :
    CenteredThetaMellinIntegrable alpha

theorem analyticCAPExteriorMismatch_eq_intrinsicCAPOuterBoundary_unconditional
    (sigma tau : ℝ) (level : ℤ) :
    2 * analyticCAPExteriorMismatch
        (centeredSpectralParameter sigma tau) level =
      intrinsicCAPOuterBoundary sigma tau

theorem centeredThetaXiCAPComparison_proved :
    CenteredThetaXiCAPComparison
```

Thus the lower and upper CAP collar charts, their cut-independent seam, and
the intrinsic Euler/Xi outer boundary are now connected without a
`CenteredThetaGaugeAnalyticLaws.mellin_identity` premise.

## 7. What this closes—and what it does not

This work closes the precise analytic blocker identified in the earlier
audit:

- the source theta clock is explicit;
- reciprocal scale symmetry is derived;
- the differentiated kernel is derived;
- both analytic tails converge;
- the transform is entire;
- the factor two is machine checked;
- the global transform equals the completed Euler/Xi boundary;
- the analytic CAP seam equals the intrinsic CAP boundary unconditionally.

This theorem is an exact representation theorem for Xi.  By itself it does
not prove a new zero-location or passivity theorem.  Any later RH argument
must still derive its spectral/positive admission claim independently; the
theta–Xi comparison is no longer the missing step.

## 8. Verification

The principal checked modules are:

- `EEPRH/AnalyticEEP/NativeCenteredThetaXiNormalization.lean`
- `EEPRH/AnalyticEEP/NativeEulerCAPAnalyticCompletion.lean`

Both compile directly with Lean.  The proof uses no `sorry` and introduces no
new axiom, zero-location hypothesis, or RH premise.

An explicit `#print axioms` audit of the three endpoint theorems reports only
Lean/Mathlib's standard foundational dependencies:

- `propext`;
- `Classical.choice`; and
- `Quot.sound`.

In particular, the audit contains no `CenteredThetaGaugeAnalyticLaws`,
project-specific admission axiom, critical-line premise, or RH premise.
