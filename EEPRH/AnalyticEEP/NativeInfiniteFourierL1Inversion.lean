import EEPRH.AnalyticEEP.NativeInfiniteFourierL1Extension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sets.Compacts

/-!
# Coefficient recovery for the native `ℓ¹` Fourier transform

`NativeInfiniteFourierL1Extension` constructs an absolutely convergent
two-channel Fourier transform

`ℓ¹(ℤ, Hat.RealEnergySector) → C_b(ℝ, Hat.RealEnergySector²)`.

This module proves the exact inverse coefficient formula on that source
space.  For a frequency `k`, the recovery kernel pairs the cosine output
channel with `cos(kθ)` and the sine output channel with `sin(kθ)`.  Native
real trigonometric orthogonality over one period then gives

`∫₀²ᵖⁱ kernel(k, Fourier(a)(θ)) dθ = 2π • a(k)`.

The exchange of the infinite sum and interval integral is justified by the
`ℓ¹` norm bound, rather than assumed.  Consequently, both the pointwise and
bundled bounded-continuous transforms are injective.

The result uses only the native two-channel real phase carrier and real
integration.  It does not import a complex Fourier carrier, Gamma, zeta, Xi,
or an RH statement.  It is coefficient recovery on `ℓ¹`; it is not a
Plancherel theorem or a unitary extension to `ℓ²`.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeInfiniteFourierL1Inversion

open scoped Classical lp ENNReal Interval
open MeasureTheory
open NativeInfiniteFourierL1Extension

noncomputable section

/-! ## The native real recovery kernel -/

/--
Pair one native two-channel phase value with the frequency-`k` cosine and
sine channels.
-/
def recoveryKernel
    (frequency : ℤ)
    (phase : ℝ)
    (value : NativePhaseValue) :
    Hat.RealEnergySector :=
  Real.cos (phase * (frequency : ℝ)) • value.1 +
    Real.sin (phase * (frequency : ℝ)) • value.2

/-- The recovery kernel at a fixed phase, bundled as a continuous linear map. -/
def recoveryKernelCLM
    (frequency : ℤ)
    (phase : ℝ) :
    NativePhaseValue →L[ℝ] Hat.RealEnergySector :=
  Real.cos (phase * (frequency : ℝ)) •
      ContinuousLinearMap.fst
        ℝ Hat.RealEnergySector Hat.RealEnergySector +
    Real.sin (phase * (frequency : ℝ)) •
      ContinuousLinearMap.snd
        ℝ Hat.RealEnergySector Hat.RealEnergySector

@[simp]
theorem recoveryKernelCLM_apply
    (frequency : ℤ)
    (phase : ℝ)
    (value : NativePhaseValue) :
    recoveryKernelCLM frequency phase value =
      recoveryKernel frequency phase value :=
  rfl

/--
Pairing frequency `k` against the scale-`n` Fourier summand gives the
difference character `cos((n-k)θ)`.
-/
theorem recoveryKernel_term
    (source : InfiniteFourierL1Source)
    (frequency scale : ℤ)
    (phase : ℝ) :
    recoveryKernel frequency phase
        (l1FourierTerm source scale phase) =
      Real.cos
          (((scale - frequency : ℤ) : ℝ) * phase) •
        source scale := by
  simp only [recoveryKernel, l1FourierTerm, smul_smul]
  rw [← add_smul]
  congr 1
  rw [show
    Real.cos (phase * (frequency : ℝ)) *
          Real.cos (phase * (scale : ℝ)) +
        Real.sin (phase * (frequency : ℝ)) *
          Real.sin (phase * (scale : ℝ)) =
      Real.cos
        (phase * (scale : ℝ) -
          phase * (frequency : ℝ)) by
      rw [Real.cos_sub]
      ring]
  congr 1
  push_cast
  ring

/-! ## Real-period orthogonality -/

/-- Every nonzero integral-frequency cosine has zero integral over one period. -/
theorem integral_cos_int_mul_two_pi
    (frequency : ℤ)
    (hfrequency : frequency ≠ 0) :
    (∫ phase : ℝ in 0..2 * Real.pi,
      Real.cos ((frequency : ℝ) * phase)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left
    (fun value : ℝ => Real.cos value)
    (Int.cast_ne_zero.mpr hfrequency)]
  rw [integral_cos]
  have hsine :
      Real.sin
        ((frequency : ℝ) * (2 * Real.pi)) = 0 := by
    simpa using
      (Real.sin_add_int_mul_two_pi 0 frequency)
  simp [hsine]

/--
Exact orthogonality for one source summand: only the requested frequency
survives the period integral.
-/
theorem integral_recoveryKernel_term
    (source : InfiniteFourierL1Source)
    (frequency scale : ℤ) :
    (∫ phase : ℝ in 0..2 * Real.pi,
      recoveryKernel frequency phase
        (l1FourierTerm source scale phase)) =
      if scale = frequency then
        (2 * Real.pi) • source scale
      else
        0 := by
  simp_rw [recoveryKernel_term]
  rw [intervalIntegral.integral_smul_const]
  by_cases hscale : scale = frequency
  · subst scale
    simp
  · have hdifference :
        scale - frequency ≠ 0 :=
      sub_ne_zero.mpr hscale
    rw [integral_cos_int_mul_two_pi
      (scale - frequency) hdifference]
    simp [hscale]

/-! ## Justified exchange of the `ℓ¹` sum and the period integral -/

/-- A fixed recovery kernel maps the Fourier sum term by term. -/
theorem recoveryKernel_l1FourierFunction_eq_tsum
    (source : InfiniteFourierL1Source)
    (frequency : ℤ)
    (phase : ℝ) :
    recoveryKernel frequency phase
        (l1FourierFunction source phase) =
      ∑' scale : ℤ,
        recoveryKernel frequency phase
          (l1FourierTerm source scale phase) := by
  rw [← recoveryKernelCLM_apply]
  rw [l1FourierFunction]
  exact
    (recoveryKernelCLM frequency phase).map_tsum
      (summable_l1FourierTerm source phase)

/-- One recovery summand, bundled as a continuous real-phase function. -/
def recoveryTermContinuous
    (source : InfiniteFourierL1Source)
    (frequency scale : ℤ) :
    C(ℝ, Hat.RealEnergySector) :=
  ⟨fun phase =>
      recoveryKernel frequency phase
        (l1FourierTerm source scale phase),
    by
      simpa only [recoveryKernel_term] using
        (by
          fun_prop :
          Continuous (fun phase : ℝ =>
            Real.cos
                (((scale - frequency : ℤ) : ℝ) *
                  phase) •
              source scale))⟩

/--
On the integration interval, the uniform norm of one recovery summand is
bounded by the norm of its source coefficient.
-/
theorem norm_recoveryTermContinuous_restrict_le
    (source : InfiniteFourierL1Source)
    (frequency scale : ℤ) :
    ‖(recoveryTermContinuous source frequency scale).restrict
        (⟨Set.uIcc 0 (2 * Real.pi),
          isCompact_uIcc⟩ :
          TopologicalSpace.Compacts ℝ)‖ ≤
      ‖source scale‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro phase
  rw [ContinuousMap.restrict_apply]
  change
    ‖recoveryKernel frequency (phase : ℝ)
      (l1FourierTerm source scale (phase : ℝ))‖ ≤
        ‖source scale‖
  rw [recoveryKernel_term, norm_smul,
    Real.norm_eq_abs]
  exact
    mul_le_of_le_one_left
      (norm_nonneg _)
      (Real.abs_cos_le_one _)

/-- The uniform norms of all recovery summands are summable. -/
theorem summable_recoveryTermContinuous_restrict_norm
    (source : InfiniteFourierL1Source)
    (frequency : ℤ) :
    Summable (fun scale : ℤ =>
      ‖(recoveryTermContinuous
          source frequency scale).restrict
        (⟨Set.uIcc 0 (2 * Real.pi),
          isCompact_uIcc⟩ :
          TopologicalSpace.Compacts ℝ)‖) :=
  Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _)
    (fun scale =>
      norm_recoveryTermContinuous_restrict_le
        source frequency scale)
    (summable_l1Source_norm source)

/-- The `ℓ¹` bound permits the Fourier sum and period integral to commute. -/
theorem integral_recoveryKernel_l1FourierFunction_eq_tsum
    (source : InfiniteFourierL1Source)
    (frequency : ℤ) :
    (∫ phase : ℝ in 0..2 * Real.pi,
      recoveryKernel frequency phase
        (l1FourierFunction source phase)) =
      ∑' scale : ℤ,
        ∫ phase : ℝ in 0..2 * Real.pi,
          recoveryKernel frequency phase
            (l1FourierTerm source scale phase) := by
  calc
    (∫ phase : ℝ in 0..2 * Real.pi,
      recoveryKernel frequency phase
        (l1FourierFunction source phase)) =
        ∫ phase : ℝ in 0..2 * Real.pi,
          ∑' scale : ℤ,
            (recoveryTermContinuous
              source frequency scale) phase := by
      apply intervalIntegral.integral_congr
      intro phase _
      exact
        recoveryKernel_l1FourierFunction_eq_tsum
          source frequency phase
    _ = ∑' scale : ℤ,
        ∫ phase : ℝ in 0..2 * Real.pi,
          (recoveryTermContinuous
            source frequency scale) phase :=
      (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
        (summable_recoveryTermContinuous_restrict_norm
          source frequency)).symm
    _ = ∑' scale : ℤ,
        ∫ phase : ℝ in 0..2 * Real.pi,
          recoveryKernel frequency phase
            (l1FourierTerm source scale phase) :=
      rfl

/-! ## Exact coefficient recovery and injectivity -/

/-- Exact Fourier coefficient recovery before period normalization. -/
theorem integral_recoveryKernel_l1FourierFunction
    (source : InfiniteFourierL1Source)
    (frequency : ℤ) :
    (∫ phase : ℝ in 0..2 * Real.pi,
      recoveryKernel frequency phase
        (l1FourierFunction source phase)) =
      (2 * Real.pi) • source frequency := by
  rw [integral_recoveryKernel_l1FourierFunction_eq_tsum]
  simp_rw [integral_recoveryKernel_term]
  simp

/-- Normalized coefficient extraction from a two-channel real phase function. -/
def recoverCoefficient
    (frequency : ℤ)
    (dual : ℝ → NativePhaseValue) :
    Hat.RealEnergySector :=
  (2 * Real.pi)⁻¹ •
    ∫ phase : ℝ in 0..2 * Real.pi,
      recoveryKernel frequency phase (dual phase)

/-- Every coefficient of an absolutely summable source is recovered exactly. -/
theorem recoverCoefficient_l1FourierFunction
    (source : InfiniteFourierL1Source)
    (frequency : ℤ) :
    recoverCoefficient frequency
        (l1FourierFunction source) =
      source frequency := by
  rw [recoverCoefficient,
    integral_recoveryKernel_l1FourierFunction]
  rw [← mul_smul]
  field_simp
  exact one_smul ℝ (source frequency)

/-- The pointwise native real two-channel Fourier transform on `ℓ¹` is injective. -/
theorem l1FourierFunction_injective :
    Function.Injective l1FourierFunction := by
  intro left right hequal
  apply lp.ext
  funext frequency
  rw [← recoverCoefficient_l1FourierFunction
      left frequency,
    ← recoverCoefficient_l1FourierFunction
      right frequency,
    hequal]

/-- The bundled bounded-continuous transform is injective as well. -/
theorem l1Fourier_injective :
    Function.Injective l1Fourier := by
  intro left right hequal
  apply l1FourierFunction_injective
  funext phase
  exact congrArg (fun dual => dual phase) hequal

end

end NativeInfiniteFourierL1Inversion
end AnalyticEEP
end HatHull
end EEPRH
