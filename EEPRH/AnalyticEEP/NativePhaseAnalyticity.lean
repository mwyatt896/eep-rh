import EEPRH.AnalyticEEP.NativeSpectralThetaMellinBridge
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Real analyticity of the native EEP phase kernels

The faithful phase carrier used by the native Euler and Mellin constructions
has the intrinsic coordinates `x + yι`, with `ι² = -1`, but carries the
complete `ℓ¹` norm required by the convergence proofs.  This file proves
analytic parameter dependence directly in that carrier.  It does not define
the analytic objects in `ℂ` and then project them back.

The current `ℓ¹` norm is deliberately only submultiplicative.  Consequently
`PhaseScalar` cannot itself be a `NormedField`: multiplication by
`phaseMk 1 1` already witnesses failure of multiplicativity of the norm.
Holomorphic calculus *over* the phase carrier would therefore require a
topologically equivalent Euclidean-norm phase-field wrapper.  The results
below establish the stronger statement currently available without changing
the convergence carrier: joint real analyticity of the native rotation and
inverse-power kernels, together with their exact identification with the
existing Euler term.

No classical Gamma, zeta, Xi, analytic continuation, or RH API is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePhaseAnalyticity

open scoped Topology QuadraticAlgebra
open NativePositiveRealEuler
open NativeSpectralEulerHalfPlane
open NativeSpectralGammaEEP
open NativeSpectralThetaMellinBridge

noncomputable section

/-! ## The native coordinate insertion is a continuous real-linear map -/

/-- Simultaneous insertion of two real coordinates into the native phase
carrier. -/
noncomputable def phaseMkContinuousLinearMap :
    (ℝ × ℝ) →L[ℝ] PhaseScalar :=
  LinearMap.mkContinuous
    { toFun := fun point => phaseMk point.1 point.2
      map_add' := fun left right => by
        exact
          phaseMk_add left.1 left.2 right.1 right.2
      map_smul' := fun scalar point => by
        change
          phaseMk (scalar * point.1) (scalar * point.2) =
            phaseMk (scalar * point.1) (scalar * point.2)
        rfl }
    2
    (fun point => by
      rw [phaseNorm_eq]
      simp only [Prod.norm_def, Real.norm_eq_abs]
      calc
        |point.1| + |point.2| ≤
            ‖point‖ + ‖point‖ :=
          add_le_add (norm_fst_le point) (norm_snd_le point)
        _ = 2 * ‖point‖ := by ring)

@[simp]
theorem phaseMkContinuousLinearMap_apply
    (point : ℝ × ℝ) :
    phaseMkContinuousLinearMap point =
      phaseMk point.1 point.2 :=
  rfl

/-! ## Native phase rotations -/

/-- The native unit-phase rotation is real analytic at every angle. -/
theorem analyticAt_nativePhaseRotation
    (angle : ℝ) :
    AnalyticAt ℝ nativePhaseRotation angle := by
  rw [show
      nativePhaseRotation =
        phaseMkContinuousLinearMap ∘
          (fun x : ℝ => (Real.cos x, Real.sin x)) by
    funext x
    rfl]
  exact
    (phaseMkContinuousLinearMap.analyticAt _).comp
      (Real.analyticAt_cos.prod Real.analyticAt_sin)

/-! ## Jointly analytic inverse-power kernels -/

/--
The native analytic inverse-power kernel for a fixed positive arithmetic
label, written wholly in EEP phase coordinates.
-/
def nativeAnalyticPowerKernel
    (label : ℕ)
    (point : ℝ × ℝ) :
    PhaseScalar :=
  let logLabel := Real.log label
  let magnitude := Real.exp (-(point.1 * logLabel))
  phaseMk
    (magnitude * Real.cos (point.2 * logLabel))
    (-(magnitude * Real.sin (point.2 * logLabel)))

/-- Every positive-label native inverse-power kernel is jointly real
analytic in `(σ, τ)`. -/
theorem analyticAt_nativeAnalyticPowerKernel
    (label : ℕ)
    (point : ℝ × ℝ) :
    AnalyticAt ℝ (nativeAnalyticPowerKernel label) point := by
  unfold nativeAnalyticPowerKernel
  have hσ : AnalyticAt ℝ
      (fun p : ℝ × ℝ =>
        Real.exp (-(p.1 * Real.log label))) point := by
    exact analyticAt_rexp.comp
      ((analyticAt_fst.mul analyticAt_const).neg)
  have hτ : AnalyticAt ℝ
      (fun p : ℝ × ℝ =>
        p.2 * Real.log label) point :=
    analyticAt_snd.mul analyticAt_const
  have hre : AnalyticAt ℝ
      (fun p : ℝ × ℝ =>
        Real.exp (-(p.1 * Real.log label)) *
          Real.cos (p.2 * Real.log label)) point :=
    hσ.mul (Real.analyticAt_cos.comp hτ)
  have him : AnalyticAt ℝ
      (fun p : ℝ × ℝ =>
        -(Real.exp (-(p.1 * Real.log label)) *
          Real.sin (p.2 * Real.log label))) point :=
    (hσ.mul (Real.analyticAt_sin.comp hτ)).neg
  rw [show
      (fun p : ℝ × ℝ =>
        phaseMk
          (Real.exp (-(p.1 * Real.log label)) *
            Real.cos (p.2 * Real.log label))
          (-(Real.exp (-(p.1 * Real.log label)) *
            Real.sin (p.2 * Real.log label)))) =
        phaseMkContinuousLinearMap ∘
          (fun p : ℝ × ℝ =>
            (Real.exp (-(p.1 * Real.log label)) *
                Real.cos (p.2 * Real.log label),
              -(Real.exp (-(p.1 * Real.log label)) *
                Real.sin (p.2 * Real.log label)))) by
    rfl]
  exact
    (phaseMkContinuousLinearMap.analyticAt _).comp
      (hre.prod him)

/-- For every nonzero natural label, the analytic kernel is exactly the
existing native Euler inverse-power term. -/
theorem nativeAnalyticPowerKernel_eq_spectralPowerTerm
    {label : ℕ}
    (hlabel : label ≠ 0)
    (point : ℝ × ℝ) :
    nativeAnalyticPowerKernel label point =
      spectralPowerTerm point.1 point.2 label := by
  have hpos : 0 < (label : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlabel)
  have hmag :
      Real.exp (-(point.1 * Real.log label)) =
        realPowerTerm point.1 label := by
    unfold realPowerTerm
    rw [Real.rpow_def_of_pos hpos]
    rw [← Real.exp_neg]
    congr 1
    ring
  simp only [nativeAnalyticPowerKernel,
    spectralPowerTerm, if_neg hlabel]
  rw [hmag]

/-- Consequently, every fixed nonzero native Euler term is jointly real
analytic in its intrinsic spectral coordinates. -/
theorem analyticAt_spectralPowerTerm
    {label : ℕ}
    (hlabel : label ≠ 0)
    (point : ℝ × ℝ) :
    AnalyticAt ℝ
      (fun p : ℝ × ℝ =>
        spectralPowerTerm p.1 p.2 label)
      point := by
  rw [show
      (fun p : ℝ × ℝ =>
        spectralPowerTerm p.1 p.2 label) =
        nativeAnalyticPowerKernel label by
    funext p
    exact
      (nativeAnalyticPowerKernel_eq_spectralPowerTerm
        hlabel p).symm]
  exact analyticAt_nativeAnalyticPowerKernel label point

/-! ## Pointwise analyticity of the native spectral Gamma ray -/

/--
The spectral Gamma heat ray with its positive-time power written in native
analytic exponential form.  The parameter remains the intrinsic pair
`(σ, τ)` and the value remains in `PhaseScalar`.
-/
def nativeAnalyticGammaKernel
    (time : ℝ)
    (point : ℝ × ℝ) :
    PhaseScalar :=
  let logTime := Real.log time
  let amplitude :=
    Real.exp (logTime * (point.1 - 1)) *
      Real.exp (-time)
  phaseMk
    (amplitude * Real.cos (point.2 * logTime))
    (amplitude * Real.sin (point.2 * logTime))

/-- At every fixed hierarchy time, the native Gamma heat ray is jointly
real analytic in its two spectral coordinates. -/
theorem analyticAt_nativeAnalyticGammaKernel
    (time : ℝ)
    (point : ℝ × ℝ) :
    AnalyticAt ℝ
      (nativeAnalyticGammaKernel time)
      point := by
  unfold nativeAnalyticGammaKernel
  have hamplitude : AnalyticAt ℝ
      (fun p : ℝ × ℝ =>
        Real.exp
            (Real.log time * (p.1 - 1)) *
          Real.exp (-time)) point := by
    exact
      (analyticAt_rexp.comp
          (analyticAt_const.mul
            (analyticAt_fst.sub analyticAt_const))).mul
        analyticAt_const
  have hangle : AnalyticAt ℝ
      (fun p : ℝ × ℝ =>
        p.2 * Real.log time) point :=
    analyticAt_snd.mul analyticAt_const
  have hre : AnalyticAt ℝ
      (fun p : ℝ × ℝ =>
        (Real.exp
            (Real.log time * (p.1 - 1)) *
              Real.exp (-time)) *
          Real.cos (p.2 * Real.log time)) point :=
    hamplitude.mul (Real.analyticAt_cos.comp hangle)
  have him : AnalyticAt ℝ
      (fun p : ℝ × ℝ =>
        (Real.exp
            (Real.log time * (p.1 - 1)) *
              Real.exp (-time)) *
          Real.sin (p.2 * Real.log time)) point :=
    hamplitude.mul (Real.analyticAt_sin.comp hangle)
  rw [show
      (fun p : ℝ × ℝ =>
        phaseMk
          ((Real.exp
              (Real.log time * (p.1 - 1)) *
                Real.exp (-time)) *
            Real.cos (p.2 * Real.log time))
          ((Real.exp
              (Real.log time * (p.1 - 1)) *
                Real.exp (-time)) *
            Real.sin (p.2 * Real.log time))) =
        phaseMkContinuousLinearMap ∘
          (fun p : ℝ × ℝ =>
            ((Real.exp
                (Real.log time * (p.1 - 1)) *
                  Real.exp (-time)) *
              Real.cos (p.2 * Real.log time),
             (Real.exp
                (Real.log time * (p.1 - 1)) *
                  Real.exp (-time)) *
              Real.sin (p.2 * Real.log time))) by
    rfl]
  exact
    (phaseMkContinuousLinearMap.analyticAt _).comp
      (hre.prod him)

/-- On positive hierarchy time, the analytic Gamma kernel is exactly the
previously constructed native spectral Gamma integrand. -/
theorem nativeAnalyticGammaKernel_eq_integrand
    {time : ℝ}
    (htime : 0 < time)
    (point : ℝ × ℝ) :
    nativeAnalyticGammaKernel time point =
      nativeSpectralGammaIntegrand
        point.1 point.2 time := by
  have hrpow :
      time ^ (point.1 - 1) =
        Real.exp
          (Real.log time * (point.1 - 1)) :=
    Real.rpow_def_of_pos htime _
  simp only [nativeAnalyticGammaKernel,
    nativeSpectralGammaIntegrand,
    nativeRealGammaIntegrand, heatDamping]
  rw [hrpow]

/-- The existing positive-time native spectral Gamma integrand is jointly
real analytic in `(σ, τ)`, without a detour through complex coordinates. -/
theorem analyticAt_nativeSpectralGammaIntegrand_parameters
    {time : ℝ}
    (htime : 0 < time)
    (point : ℝ × ℝ) :
    AnalyticAt ℝ
      (fun p : ℝ × ℝ =>
        nativeSpectralGammaIntegrand
          p.1 p.2 time)
      point := by
  rw [show
      (fun p : ℝ × ℝ =>
        nativeSpectralGammaIntegrand
          p.1 p.2 time) =
        nativeAnalyticGammaKernel time by
    funext p
    exact
      (nativeAnalyticGammaKernel_eq_integrand
        htime p).symm]
  exact
    analyticAt_nativeAnalyticGammaKernel time point

/-! ## Why the present convergence norm is not a phase normed field -/

/-- The `ℓ¹` convergence norm is not multiplicative.  This is the precise
reason complex-differentiability cannot simply be requested over the current
`PhaseScalar` type. -/
theorem phaseNorm_not_multiplicative :
    ‖phaseMk 1 1 * phaseMk 1 1‖ ≠
      ‖phaseMk 1 1‖ * ‖phaseMk 1 1‖ := by
  norm_num [phaseMk_mul, phaseNorm_eq]

end

end NativePhaseAnalyticity
end AnalyticEEP
end HatHull
end EEPRH
