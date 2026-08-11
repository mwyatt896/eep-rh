import EEPRH.AnalyticEEP.NativeSpectralGammaEEP
import EEPRH.AnalyticEEP.NativeRenormalizedEulerThetaBridge
import EEPRH.AnalyticEEP.NativeArithmeticThetaReciprocity

/-!
# The phase-aware native Euler--theta Mellin bridge

This module joins the intrinsic two-channel spectral Gamma factor to the
native arithmetic theta remainder.  At `s = σ + τι`, the Mellin phase is
represented internally by

`cos ((τ/2) log t) + ι sin ((τ/2) log t)`.

For `σ > 1`, the Bochner integral of this phase against the
constant-mode-subtracted arithmetic theta is proved to be

`2 Γ_EEP(s/2) Σ n⁻ˢ`

inside `PhaseScalar`.  Every integral and sum interchange is justified by
the positive-real majorant already established in the native EEP
development.  No classical Gamma, zeta, Xi, analytic-continuation, or
Riemann-hypothesis API is imported or used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeSpectralThetaMellinBridge

open scoped BigOperators Topology QuadraticAlgebra
open Filter MeasureTheory Set
open NativeSpectralEulerHalfPlane
open NativeSpectralGammaEEP
open NativeRenormalizedEulerThetaBridge
open NativeArithmeticThetaReciprocity
open NativePositiveRealEuler

noncomputable section

/-! ## Intrinsic phase rotations -/

/-- The unit phase `cos(angle) + ι sin(angle)` in the native phase carrier. -/
def nativePhaseRotation (angle : ℝ) : PhaseScalar :=
  phaseMk (Real.cos angle) (Real.sin angle)

@[simp]
theorem nativePhaseRotation_zero :
    nativePhaseRotation 0 = 1 := by
  simp [nativePhaseRotation]

/-- Native phase rotations add their angles under EEP multiplication. -/
theorem nativePhaseRotation_add
    (left right : ℝ) :
    nativePhaseRotation (left + right) =
      nativePhaseRotation left *
        nativePhaseRotation right := by
  simp only [nativePhaseRotation, phaseMk_mul,
    Real.cos_add, Real.sin_add]
  congr 1 <;> ring

/-- Reversing a native phase gives its multiplicative inverse. -/
theorem nativePhaseRotation_neg_mul
    (angle : ℝ) :
    nativePhaseRotation (-angle) *
        nativePhaseRotation angle = 1 := by
  rw [← nativePhaseRotation_add]
  simp

/-! ## Continuous left multiplication -/

/--
Left multiplication by a fixed native phase value, viewed as a continuous
real-linear map.  This is the operator needed to transport the positive-time
change of variables through a Bochner integral.
-/
noncomputable def phaseMulLeftCLM
    (left : PhaseScalar) :
    PhaseScalar →L[ℝ] PhaseScalar :=
  LinearMap.mkContinuous
    { toFun := fun right => left * right
      map_add' := fun x y => mul_add left x y
      map_smul' := fun scalar value => by
        rw [eq_phaseMk_coordinates left,
          eq_phaseMk_coordinates value]
        change
          phaseMk (phaseRe left) (phaseIm left) *
              phaseMk (scalar * phaseRe value)
                (scalar * phaseIm value) =
            phaseMk
                (scalar *
                  phaseRe
                    (phaseMk (phaseRe left) (phaseIm left) *
                      phaseMk (phaseRe value) (phaseIm value)))
                (scalar *
                  phaseIm
                    (phaseMk (phaseRe left) (phaseIm left) *
                      phaseMk (phaseRe value) (phaseIm value)))
        simp only [phaseMk_mul, phaseRe_mk, phaseIm_mk]
        congr 1 <;> ring }
    ‖left‖
    (fun value => norm_mul_le left value)

@[simp]
theorem phaseMulLeftCLM_apply
    (left value : PhaseScalar) :
    phaseMulLeftCLM left value = left * value :=
  rfl

/-! ## One spectral theta mode -/

/--
The `mode`-th spectral Mellin heat channel at `s = σ + τι`.
-/
def spectralThetaMellinMode
    (σ τ : ℝ)
    (mode : ℕ)
    (time : ℝ) :
    PhaseScalar :=
  realToPhaseHom
      (time ^ (σ / 2 - 1) *
        arithmeticThetaMode time mode) *
    nativePhaseRotation ((τ / 2) * Real.log time)

/--
The full phase-aware Mellin integrand of the renormalized arithmetic theta.
-/
def renormalizedSpectralThetaMellin
    (σ τ time : ℝ) :
    PhaseScalar :=
  realToPhaseHom
      (time ^ (σ / 2 - 1) *
        renormalizedArithmeticTheta time) *
    nativePhaseRotation ((τ / 2) * Real.log time)

/--
The exact descaling factor taking a Gamma heat ray at the quadratic mode
frequency back to the corresponding theta mode.
-/
def spectralModeDescalingFactor
    (σ τ : ℝ)
    (mode : ℕ) :
    PhaseScalar :=
  realToPhaseHom
      ((arithmeticModeRate mode) ^ (1 - σ / 2)) *
    nativePhaseRotation
      (-((τ / 2) * Real.log (arithmeticModeRate mode)))

/--
Pointwise, a spectral theta mode is a fixed native phase multiple of the
spectral Gamma ray evaluated at the quadratic mode frequency.
-/
theorem spectralThetaMellinMode_eq_descaledGamma
    {σ τ time : ℝ}
    (mode : ℕ)
    (htime : 0 < time) :
    spectralThetaMellinMode σ τ mode time =
      spectralModeDescalingFactor σ τ mode *
        nativeSpectralGammaIntegrand
          (σ / 2) (τ / 2)
          (arithmeticModeRate mode * time) := by
  have hrate : 0 < arithmeticModeRate mode :=
    arithmeticModeRate_pos mode
  have hlog :
      Real.log (arithmeticModeRate mode * time) =
        Real.log (arithmeticModeRate mode) +
          Real.log time :=
    Real.log_mul (ne_of_gt hrate) (ne_of_gt htime)
  have hrpow :
      (arithmeticModeRate mode * time) ^ (σ / 2 - 1) =
        (arithmeticModeRate mode) ^ (σ / 2 - 1) *
          time ^ (σ / 2 - 1) :=
    Real.mul_rpow hrate.le htime.le
  unfold spectralThetaMellinMode spectralModeDescalingFactor
    nativeSpectralGammaIntegrand nativeRealGammaIntegrand
    arithmeticThetaMode heatDamping
  rw [hlog, hrpow]
  simp only [realToPhaseHom_apply, nativePhaseRotation,
    phaseMk_mul, phaseRe_mk, phaseIm_mk]
  have hfactor :
      (arithmeticModeRate mode) ^ (1 - σ / 2) *
          (arithmeticModeRate mode) ^ (σ / 2 - 1) =
        1 := by
    rw [← Real.rpow_add hrate]
    norm_num
  have hangle :
      τ / 2 *
          (Real.log (arithmeticModeRate mode) + Real.log time) =
        (τ / 2 * Real.log (arithmeticModeRate mode)) +
          (τ / 2 * Real.log time) := by
    ring
  rw [hangle, Real.cos_add, Real.sin_add]
  congr 1 <;>
    simp only [zero_mul, sub_zero, add_zero,
      Real.cos_neg, Real.sin_neg] <;>
    ring_nf at hfactor ⊢ <;>
    rw [hfactor] <;>
    simp only [one_mul] <;>
    rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]

/-- Real scaling agrees with multiplication by the native scalar line. -/
theorem real_smul_phase_eq_mul
    (scalar : ℝ)
    (value : PhaseScalar) :
    scalar • value = realToPhaseHom scalar * value := by
  rw [eq_phaseMk_coordinates value]
  change
    phaseMk (scalar * phaseRe value)
        (scalar * phaseIm value) =
      phaseMk scalar 0 *
        phaseMk (phaseRe value) (phaseIm value)
  simp only [phaseMk_mul]
  congr 1 <;> ring

/--
The descaling amplitude and phase are exactly the native inverse power of
the positive arithmetic mode label.
-/
theorem spectralModeDescalingFactor_inv_eq_powerTerm
    (σ τ : ℝ)
    (mode : ℕ) :
    spectralModeDescalingFactor σ τ mode *
        realToPhaseHom (arithmeticModeRate mode)⁻¹ =
      spectralPowerTerm σ τ (mode + 1) := by
  have hrate : 0 < arithmeticModeRate mode :=
    arithmeticModeRate_pos mode
  have hlabel : mode + 1 ≠ 0 := Nat.succ_ne_zero mode
  have hlog :
      (τ / 2) * Real.log (arithmeticModeRate mode) =
        τ * Real.log ((mode + 1 : ℕ) : ℝ) := by
    unfold arithmeticModeRate
    rw [Real.log_pow]
    push_cast
    ring
  have hamplitude :
      (arithmeticModeRate mode) ^ (1 - σ / 2) *
          (arithmeticModeRate mode)⁻¹ =
        realPowerTerm σ (mode + 1) := by
    rw [← Real.rpow_neg_one]
    rw [← Real.rpow_add hrate]
    convert arithmeticModeRate_rpow_neg_half σ mode using 1 <;>
      ring
  unfold spectralModeDescalingFactor
  simp only [realToPhaseHom_apply, nativePhaseRotation,
    phaseMk_mul]
  simp only [spectralPowerTerm, if_neg hlabel]
  rw [hlog, Real.cos_neg, Real.sin_neg]
  congr 1 <;>
    simp only [zero_mul, sub_zero, add_zero] <;>
    ring_nf at hamplitude ⊢ <;>
    rw [hamplitude] <;>
    simp only [Nat.add_comm] <;>
    ring

/--
One phase-aware arithmetic heat mode has exactly the expected native
Gamma--inverse-power Mellin moment.
-/
theorem integral_spectralThetaMellinMode
    {σ τ : ℝ}
    (hσ : 1 < σ)
    (mode : ℕ) :
    (∫ time : ℝ in Ioi 0,
      spectralThetaMellinMode σ τ mode time) =
      spectralPowerTerm σ τ (mode + 1) *
        nativeSpectralGamma (σ / 2) (τ / 2) := by
  have hhalf : 0 < σ / 2 := by linarith
  have hrate : 0 < arithmeticModeRate mode :=
    arithmeticModeRate_pos mode
  have hGamma :
      IntegrableOn
        (nativeSpectralGammaIntegrand
          (σ / 2) (τ / 2))
        (Ioi 0) :=
    nativeSpectralGammaIntegrable hhalf
  have hcomp :
      IntegrableOn
        (fun time : ℝ =>
          nativeSpectralGammaIntegrand
            (σ / 2) (τ / 2)
            (arithmeticModeRate mode * time))
        (Ioi 0) := by
    exact
      (integrableOn_Ioi_comp_mul_left_iff
        (nativeSpectralGammaIntegrand
          (σ / 2) (τ / 2))
        0 hrate).2
        (by simpa using hGamma)
  have hchange :=
    integral_comp_mul_left_Ioi
      (nativeSpectralGammaIntegrand
        (σ / 2) (τ / 2))
      0 hrate
  have hchange' :
      (∫ time : ℝ in Ioi 0,
        nativeSpectralGammaIntegrand
          (σ / 2) (τ / 2)
          (arithmeticModeRate mode * time)) =
        (arithmeticModeRate mode)⁻¹ •
          nativeSpectralGamma (σ / 2) (τ / 2) := by
    simpa [nativeSpectralGamma] using hchange
  calc
    (∫ time : ℝ in Ioi 0,
      spectralThetaMellinMode σ τ mode time) =
      ∫ time : ℝ in Ioi 0,
        phaseMulLeftCLM
          (spectralModeDescalingFactor σ τ mode)
          (nativeSpectralGammaIntegrand
            (σ / 2) (τ / 2)
            (arithmeticModeRate mode * time)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro time htime
      change
        spectralThetaMellinMode σ τ mode time =
          phaseMulLeftCLM
            (spectralModeDescalingFactor σ τ mode)
            (nativeSpectralGammaIntegrand
              (σ / 2) (τ / 2)
              (arithmeticModeRate mode * time))
      rw [phaseMulLeftCLM_apply]
      exact
        spectralThetaMellinMode_eq_descaledGamma
          mode htime
    _ =
      phaseMulLeftCLM
          (spectralModeDescalingFactor σ τ mode)
        (∫ time : ℝ in Ioi 0,
          nativeSpectralGammaIntegrand
            (σ / 2) (τ / 2)
            (arithmeticModeRate mode * time)) := by
      exact
        (phaseMulLeftCLM
          (spectralModeDescalingFactor σ τ mode))
          |>.integral_comp_comm hcomp
    _ =
      spectralPowerTerm σ τ (mode + 1) *
        nativeSpectralGamma (σ / 2) (τ / 2) := by
      rw [phaseMulLeftCLM_apply, hchange',
        real_smul_phase_eq_mul, ← mul_assoc,
        spectralModeDescalingFactor_inv_eq_powerTerm]

/-- A unit phase has norm at most two in the native `ℓ¹` phase norm. -/
theorem norm_nativePhaseRotation_le_two
    (angle : ℝ) :
    ‖nativePhaseRotation angle‖ ≤ 2 := by
  rw [phaseNorm_eq]
  simp only [nativePhaseRotation, phaseRe_mk, phaseIm_mk]
  nlinarith [Real.abs_cos_le_one angle,
    Real.abs_sin_le_one angle]

/--
The phase-aware mode is dominated by twice its positive-real Mellin mode.
-/
theorem norm_spectralThetaMellinMode_le
    {σ τ time : ℝ}
    (htime : 0 < time)
    (mode : ℕ) :
    ‖spectralThetaMellinMode σ τ mode time‖ ≤
      2 * arithmeticThetaMellinMode (σ / 2) mode time := by
  have hamplitude :
      0 ≤ time ^ (σ / 2 - 1) *
        arithmeticThetaMode time mode :=
    mul_nonneg
      (Real.rpow_nonneg htime.le _)
      (arithmeticThetaMode_nonneg time mode)
  calc
    ‖spectralThetaMellinMode σ τ mode time‖ ≤
        ‖realToPhaseHom
            (time ^ (σ / 2 - 1) *
              arithmeticThetaMode time mode)‖ *
          ‖nativePhaseRotation
            ((τ / 2) * Real.log time)‖ := by
      unfold spectralThetaMellinMode
      exact norm_mul_le _ _
    _ ≤
        (time ^ (σ / 2 - 1) *
            arithmeticThetaMode time mode) * 2 := by
      apply mul_le_mul
      · rw [norm_realToPhase, Real.norm_eq_abs,
          abs_of_nonneg hamplitude]
      · exact norm_nativePhaseRotation_le_two _
      · exact norm_nonneg _
      · exact hamplitude
    _ =
        2 * arithmeticThetaMellinMode
          (σ / 2) mode time := by
      unfold arithmeticThetaMellinMode
      ring

/-- Every phase-aware theta mode is Bochner integrable on `σ > 1`. -/
theorem spectralThetaMellinMode_integrableOn
    {σ τ : ℝ}
    (hσ : 1 < σ)
    (mode : ℕ) :
    IntegrableOn
      (spectralThetaMellinMode σ τ mode)
      (Ioi 0) := by
  have hhalf : 0 < σ / 2 := by linarith
  have hrate : 0 < arithmeticModeRate mode :=
    arithmeticModeRate_pos mode
  have hcomp :
      IntegrableOn
        (fun time : ℝ =>
          nativeSpectralGammaIntegrand
            (σ / 2) (τ / 2)
            (arithmeticModeRate mode * time))
        (Ioi 0) := by
    exact
      (integrableOn_Ioi_comp_mul_left_iff
        (nativeSpectralGammaIntegrand
          (σ / 2) (τ / 2))
        0 hrate).2
        (by simpa using
          (nativeSpectralGammaIntegrable
            (τ := τ / 2) hhalf))
  have hmapped :
      IntegrableOn
        (fun time : ℝ =>
          phaseMulLeftCLM
            (spectralModeDescalingFactor σ τ mode)
            (nativeSpectralGammaIntegrand
              (σ / 2) (τ / 2)
              (arithmeticModeRate mode * time)))
        (Ioi 0) :=
    (phaseMulLeftCLM
      (spectralModeDescalingFactor σ τ mode))
      |>.integrable_comp hcomp
  refine hmapped.congr_fun ?_ measurableSet_Ioi
  intro time htime
  change
    phaseMulLeftCLM
        (spectralModeDescalingFactor σ τ mode)
        (nativeSpectralGammaIntegrand
          (σ / 2) (τ / 2)
          (arithmeticModeRate mode * time)) =
      spectralThetaMellinMode σ τ mode time
  rw [phaseMulLeftCLM_apply]
  exact
    (spectralThetaMellinMode_eq_descaledGamma
      mode htime).symm

/-! ## Reconstruction of the full spectral theta integrand -/

/-- Insert a real amplitude and rotate it by a fixed native phase. -/
noncomputable def phaseRotatedRealCLM
    (angle : ℝ) :
    ℝ →L[ℝ] PhaseScalar :=
  (phaseMulLeftCLM (nativePhaseRotation angle)).comp
    realToPhaseContinuousLinearMap

@[simp]
theorem phaseRotatedRealCLM_apply
    (angle amplitude : ℝ) :
    phaseRotatedRealCLM angle amplitude =
      realToPhaseHom amplitude *
        nativePhaseRotation angle := by
  change
    nativePhaseRotation angle *
        realToPhaseHom amplitude =
      realToPhaseHom amplitude *
        nativePhaseRotation angle
  exact mul_comm _ _

/-- The phase-aware modes are summable at every positive heat time. -/
theorem summable_spectralThetaMellinMode
    {σ τ time : ℝ}
    (htime : 0 < time) :
    Summable
      (fun mode : ℕ =>
        spectralThetaMellinMode σ τ mode time) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _)
    (fun mode =>
      norm_spectralThetaMellinMode_le
        (σ := σ) (τ := τ) htime mode)
  exact
    ((summable_arithmeticThetaMode htime).mul_left
      (time ^ (σ / 2 - 1))).mul_left 2

/--
The full phase-aware integrand is exactly the sum of the two signed copies
of all positive arithmetic heat modes.
-/
theorem renormalizedSpectralThetaMellin_eq_tsum
    {σ τ time : ℝ}
    (htime : 0 < time) :
    renormalizedSpectralThetaMellin σ τ time =
      ∑' mode : ℕ,
        (2 : ℝ) •
          spectralThetaMellinMode σ τ mode time := by
  let amplitude : ℕ → ℝ :=
    fun mode =>
      2 * (time ^ (σ / 2 - 1) *
        arithmeticThetaMode time mode)
  have hamplitude :
      Summable amplitude := by
    exact
      ((summable_arithmeticThetaMode htime).mul_left
        (time ^ (σ / 2 - 1))).mul_left 2
  have hmap :=
    (phaseRotatedRealCLM
      ((τ / 2) * Real.log time)).map_tsum hamplitude
  have hsum :
      (∑' mode : ℕ, amplitude mode) =
        time ^ (σ / 2 - 1) *
          renormalizedArithmeticTheta time := by
    unfold amplitude renormalizedArithmeticTheta
    rw [tsum_mul_left, tsum_mul_left]
    ring
  rw [hsum] at hmap
  calc
    renormalizedSpectralThetaMellin σ τ time =
      phaseRotatedRealCLM
        ((τ / 2) * Real.log time)
        (time ^ (σ / 2 - 1) *
          renormalizedArithmeticTheta time) := by
      rw [phaseRotatedRealCLM_apply]
      rfl
    _ =
      ∑' mode : ℕ,
        phaseRotatedRealCLM
          ((τ / 2) * Real.log time)
          (amplitude mode) := hmap
    _ =
      ∑' mode : ℕ,
        (2 : ℝ) •
          spectralThetaMellinMode σ τ mode time := by
      apply tsum_congr
      intro mode
      unfold amplitude spectralThetaMellinMode
      rw [phaseRotatedRealCLM_apply,
        real_smul_phase_eq_mul]
      change
        realToPhaseHom
            (2 *
              (time ^ (σ / 2 - 1) *
                arithmeticThetaMode time mode)) *
            nativePhaseRotation
              ((τ / 2) * Real.log time) =
          realToPhaseHom 2 *
            (realToPhaseHom
                (time ^ (σ / 2 - 1) *
                  arithmeticThetaMode time mode) *
              nativePhaseRotation
                ((τ / 2) * Real.log time))
      rw [map_mul, mul_assoc]

/-! ## The full phase-aware outer Mellin identity -/

/--
The Bochner integral of the intrinsic phase-aware theta remainder is exactly
the native spectral Gamma factor times the native spectral Euler value
throughout the unconditional half-plane `σ > 1`.
-/
theorem integral_renormalizedSpectralThetaMellin_eq_nativeGammaEuler
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    (∫ time : ℝ in Ioi 0,
      renormalizedSpectralThetaMellin σ τ time) =
      (2 : PhaseScalar) *
        nativeSpectralGamma (σ / 2) (τ / 2) *
        spectralAllNaturalValue σ τ := by
  have hhalf : 0 < σ / 2 := by linarith
  let F : ℕ → ℝ → PhaseScalar :=
    fun mode time =>
      (2 : ℝ) •
        spectralThetaMellinMode σ τ mode time
  have hFint :
      ∀ mode : ℕ,
        IntegrableOn (F mode) (Ioi 0) := by
    intro mode
    have hi :=
      Integrable.smul (2 : ℝ)
        (spectralThetaMellinMode_integrableOn
          (τ := τ) hσ mode)
    change
      IntegrableOn
        (fun time : ℝ =>
          (2 : ℝ) •
            spectralThetaMellinMode σ τ mode time)
        (Ioi 0)
    exact hi
  have hsumIntegralNorm :
      Summable
        (fun mode : ℕ =>
          ∫ time : ℝ in Ioi 0,
            ‖F mode time‖) := by
    have hbase :
        Summable
          (fun mode : ℕ =>
            (4 * nativeRealGamma (σ / 2)) *
              realPowerTerm σ (mode + 1)) :=
      ((realPowerTerm_summable hσ).comp_injective
        Nat.succ_injective).mul_left
          (4 * nativeRealGamma (σ / 2))
    apply Summable.of_nonneg_of_le
      (fun mode => integral_nonneg
        (fun _ => norm_nonneg _))
      (fun mode => ?_)
      hbase
    have hmajor :
        IntegrableOn
          (fun time : ℝ =>
            4 * arithmeticThetaMellinMode
              (σ / 2) mode time)
          (Ioi 0) :=
      (arithmeticThetaMellinMode_integrableOn
        hhalf mode).const_mul 4
    calc
      (∫ time : ℝ in Ioi 0,
        ‖F mode time‖) ≤
        ∫ time : ℝ in Ioi 0,
          4 * arithmeticThetaMellinMode
            (σ / 2) mode time := by
        apply integral_mono_ae
          (hFint mode).norm hmajor
        exact
          ae_restrict_of_forall_mem measurableSet_Ioi
            (fun time htime => by
              change
                ‖(2 : ℝ) •
                    spectralThetaMellinMode
                      σ τ mode time‖ ≤
                  4 * arithmeticThetaMellinMode
                    (σ / 2) mode time
              rw [norm_smul, Real.norm_eq_abs]
              norm_num
              linarith [
                norm_spectralThetaMellinMode_le
                  (σ := σ) (τ := τ) htime mode])
      _ =
        4 *
          ((arithmeticModeRate mode) ^ (-(σ / 2)) *
            nativeRealGamma (σ / 2)) := by
        rw [MeasureTheory.integral_const_mul,
          integral_arithmeticThetaMellinMode hhalf]
      _ =
        (4 * nativeRealGamma (σ / 2)) *
          realPowerTerm σ (mode + 1) := by
        rw [arithmeticModeRate_rpow_neg_half]
        ring
  have hinterchange :=
    MeasureTheory.integral_tsum_of_summable_integral_norm
      hFint hsumIntegralNorm
  calc
    (∫ time : ℝ in Ioi 0,
      renormalizedSpectralThetaMellin σ τ time) =
      ∫ time : ℝ in Ioi 0,
        ∑' mode : ℕ, F mode time := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro time htime
      exact
        renormalizedSpectralThetaMellin_eq_tsum
          (σ := σ) (τ := τ) htime
    _ =
      ∑' mode : ℕ,
        ∫ time : ℝ in Ioi 0,
          F mode time := hinterchange.symm
    _ =
      ∑' mode : ℕ,
        (2 : ℝ) •
          (spectralPowerTerm σ τ (mode + 1) *
            nativeSpectralGamma (σ / 2) (τ / 2)) := by
      apply tsum_congr
      intro mode
      unfold F
      rw [MeasureTheory.integral_smul,
        integral_spectralThetaMellinMode hσ mode]
    _ =
      (2 : ℝ) •
        ((∑' mode : ℕ,
          spectralPowerTerm σ τ (mode + 1)) *
            nativeSpectralGamma (σ / 2) (τ / 2)) := by
      have hterms :
          Summable
            (fun mode : ℕ =>
              spectralPowerTerm σ τ (mode + 1) *
                nativeSpectralGamma (σ / 2) (τ / 2)) :=
        ((spectralPowerTerm_summable
          (τ := τ) hσ).comp_injective
            Nat.succ_injective).mul_right _
      rw [hterms.tsum_const_smul]
      congr 1
      exact
        (((spectralPowerTerm_summable
          (τ := τ) hσ).comp_injective
            Nat.succ_injective).tsum_mul_right
              (nativeSpectralGamma
                (σ / 2) (τ / 2)))
    _ =
      (2 : PhaseScalar) *
        nativeSpectralGamma (σ / 2) (τ / 2) *
        spectralAllNaturalValue σ τ := by
      have hsplit :=
        (spectralPowerTerm_summable
          (τ := τ) hσ).sum_add_tsum_nat_add 1
      have htail :
          (∑' mode : ℕ,
            spectralPowerTerm σ τ (mode + 1)) =
          spectralAllNaturalValue σ τ := by
        simpa [spectralAllNaturalValue] using hsplit
      rw [htail, real_smul_phase_eq_mul]
      rw [show
        realToPhaseHom (2 : ℝ) =
          (2 : PhaseScalar) by
            exact map_natCast realToPhaseHom 2]
      ring

/-! ## EEP and legal-hierarchy realizations -/

/--
The phase-aware Mellin identity remains exact after transport into the
four-coordinate native EEP parameter plane.
-/
theorem eep_integral_renormalizedSpectralThetaMellin
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    phaseToEEP
        (∫ time : ℝ in Ioi 0,
          renormalizedSpectralThetaMellin σ τ time) =
      phaseToEEP
        ((2 : PhaseScalar) *
          nativeSpectralGamma (σ / 2) (τ / 2) *
          spectralAllNaturalValue σ τ) := by
  rw [integral_renormalizedSpectralThetaMellin_eq_nativeGammaEuler hσ]

/--
The same identity as an equality of completed legal Hat hierarchies.
-/
theorem legalHierarchy_integral_renormalizedSpectralThetaMellin
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    NativeEulerLegalHierarchyState.phaseLegalHierarchy
        (∫ time : ℝ in Ioi 0,
          renormalizedSpectralThetaMellin σ τ time) =
      NativeEulerLegalHierarchyState.phaseLegalHierarchy
        ((2 : PhaseScalar) *
          nativeSpectralGamma (σ / 2) (τ / 2) *
          spectralAllNaturalValue σ τ) := by
  rw [integral_renormalizedSpectralThetaMellin_eq_nativeGammaEuler hσ]

/-! ## Exact reciprocal data and the continuation boundary -/

/--
The strongest current phase-aware theta package.

It combines the outer Mellin equality with the exact reciprocal law for the
full theta and the exact neutral-reservoir correction for the renormalized
remainder.  These three equalities do not by themselves define a
phase-sensitive continuation: that further step must Mellin-transform the
small-time reciprocal branch together with its neutral reservoir and prove
the resulting parameter dependence on a domain larger than `σ > 1`.
-/
theorem nativeSpectralThetaMellin_outer_and_reciprocity
    {σ τ time : ℝ}
    (hσ : 1 < σ)
    (htime : 0 < time) :
    (∫ heatTime : ℝ in Ioi 0,
      renormalizedSpectralThetaMellin σ τ heatTime) =
        (2 : PhaseScalar) *
          nativeSpectralGamma (σ / 2) (τ / 2) *
          spectralAllNaturalValue σ τ ∧
      fullArithmeticTheta time =
        arithmeticReciprocalMultiplier time *
          fullArithmeticTheta
            (reciprocalArithmeticTime time) ∧
      renormalizedArithmeticTheta time =
        (arithmeticReciprocalMultiplier time - 1) +
          arithmeticReciprocalMultiplier time *
            renormalizedArithmeticTheta
              (reciprocalArithmeticTime time) :=
  ⟨integral_renormalizedSpectralThetaMellin_eq_nativeGammaEuler hσ,
    fullArithmeticTheta_reciprocal htime,
    renormalizedArithmeticTheta_reciprocal_with_reservoir htime⟩

end

end NativeSpectralThetaMellinBridge
end AnalyticEEP
end HatHull
end EEPRH
