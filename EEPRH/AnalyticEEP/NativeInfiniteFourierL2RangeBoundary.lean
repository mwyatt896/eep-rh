import EEPRH.AnalyticEEP.NativeInfiniteFourierL2Extension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact range boundary for the native infinite Fourier transform

The native transform uses the locked two-channel character

`a ↦ (cos(nθ) • a, sin(nθ) • a)`.

It is therefore an isometry onto its closed character image, but that image
is not the entire ambient two-channel `L²` space.  A nonzero constant state in
the second channel is orthogonal to every locked character.  This module
formalizes that missing complementary channel and proves non-surjectivity.

No complex carrier, Gamma, zeta, Xi, RH statement, or extra postulate is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeInfiniteFourierL2RangeBoundary

open scoped Classical ENNReal lp Interval
open MeasureTheory
open NativeInfiniteFourierL1Inversion
open NativeInfiniteFourierL2Extension

noncomputable section

/-- A constant native state living entirely in the second phase channel. -/
def constantSecondPhaseFunction
    (amplitude : Hat.RealEnergySector)
    (_phase : ℝ) :
    NativeL2PhaseValue :=
  WithLp.toLp 2 (0, amplitude)

/-- The complementary constant state as an element of normalized `L²`. -/
def constantSecondPhaseL2
    (amplitude : Hat.RealEnergySector) :
    NativeFourierL2Target :=
  Lp.const 2 normalizedPhaseMeasure
    (WithLp.toLp 2 (0, amplitude))

theorem constantSecondPhaseL2_ae
    (amplitude : Hat.RealEnergySector) :
    constantSecondPhaseL2 amplitude
        =ᵐ[normalizedPhaseMeasure]
      constantSecondPhaseFunction amplitude := by
  change
    (Lp.const 2 normalizedPhaseMeasure
        (WithLp.toLp 2 (0, amplitude)) :
      NativeFourierL2Target)
        =ᵐ[normalizedPhaseMeasure]
      (fun _ : ℝ =>
        WithLp.toLp 2 (0, amplitude))
  exact
    Lp.coeFn_const
      (p := (2 : ℝ≥0∞))
      (μ := normalizedPhaseMeasure)
      (WithLp.toLp 2
        (0, amplitude))

theorem normalizedPhaseMeasure_univ :
    normalizedPhaseMeasure Set.univ = 1 := by
  simp [normalizedPhaseMeasure, phasePeriod]
  rw [show (2 : ℝ≥0∞) =
    ENNReal.ofReal 2 by norm_num]
  change
    ENNReal.ofReal (Real.pi⁻¹ * 2⁻¹) *
        (ENNReal.ofReal 2 *
          ENNReal.ofReal Real.pi) = 1
  rw [← ENNReal.ofReal_mul
    (by positivity : (0 : ℝ) ≤ 2)]
  rw [← ENNReal.ofReal_mul
    (by positivity :
      (0 : ℝ) ≤ Real.pi⁻¹ * 2⁻¹)]
  field_simp [Real.pi_ne_zero]
  simp

theorem normalizedPhaseMeasure_real_univ :
    normalizedPhaseMeasure.real Set.univ = 1 := by
  simp [measureReal_def,
    normalizedPhaseMeasure_univ]

theorem norm_constantSecondPhaseL2
    (amplitude : Hat.RealEnergySector) :
    ‖constantSecondPhaseL2 amplitude‖ =
      ‖amplitude‖ := by
  rw [constantSecondPhaseL2,
    Lp.norm_const'
      (p := (2 : ℝ≥0∞))
      (μ := normalizedPhaseMeasure)
      (c := WithLp.toLp 2
        (0, amplitude))
      (by norm_num)
      (by norm_num)]
  simp [normalizedPhaseMeasure_real_univ]

theorem constantSecondPhaseL2_ne_zero
    {amplitude : Hat.RealEnergySector}
    (hamplitude : amplitude ≠ 0) :
    constantSecondPhaseL2 amplitude ≠ 0 := by
  rw [← norm_pos_iff]
  rw [norm_constantSecondPhaseL2]
  exact norm_pos_iff.mpr hamplitude

/-- Every integral-frequency sine has zero integral over one full period. -/
theorem integral_sin_int_mul_two_pi
    (frequency : ℤ) :
    (∫ phase : ℝ in 0..2 * Real.pi,
      Real.sin ((frequency : ℝ) * phase)) = 0 := by
  rcases eq_or_ne frequency 0 with rfl | hfrequency
  · simp
  · rw [intervalIntegral.integral_comp_mul_left
      (fun value : ℝ => Real.sin value)
      (Int.cast_ne_zero.mpr hfrequency)]
    rw [integral_sin]
    have hcos :
        Real.cos
          ((frequency : ℝ) * (2 * Real.pi)) = 1 := by
      simpa using
        (Real.cos_add_int_mul_two_pi 0 frequency)
    simp [hcos]

/--
The complementary constant channel is orthogonal to every native locked
character.
-/
theorem inner_constantSecondPhaseL2_phaseCharacterL2
    (scale : ℤ)
    (leftAmplitude rightAmplitude :
      Hat.RealEnergySector) :
    inner ℝ
        (constantSecondPhaseL2 leftAmplitude)
        (phaseCharacterL2 scale rightAmplitude) =
      0 := by
  rw [MeasureTheory.L2.inner_def]
  calc
    (∫ phase : ℝ,
      inner ℝ
        (constantSecondPhaseL2 leftAmplitude phase)
        (phaseCharacterL2 scale rightAmplitude phase)
        ∂normalizedPhaseMeasure) =
        ∫ phase : ℝ,
          inner ℝ
            (constantSecondPhaseFunction
              leftAmplitude phase)
            (phaseCharacterFunction
              scale rightAmplitude phase)
            ∂normalizedPhaseMeasure := by
      apply integral_congr_ae
      filter_upwards
        [constantSecondPhaseL2_ae leftAmplitude,
         phaseCharacterL2_ae scale rightAmplitude]
        with phase hleft hright
      rw [hleft, hright]
    _ = ∫ phase : ℝ,
          Real.sin (phase * (scale : ℝ)) *
            inner ℝ leftAmplitude rightAmplitude
            ∂normalizedPhaseMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun phase => by
        simp [constantSecondPhaseFunction,
          phaseCharacterFunction,
          WithLp.prod_inner_apply,
          inner_smul_right])
    _ = 0 := by
      rw [normalizedPhaseMeasure,
        integral_smul_measure]
      rw [ENNReal.toReal_ofReal
        (inv_nonneg.mpr
          (le_of_lt phasePeriod_pos))]
      rw [smul_eq_mul]
      rw [← intervalIntegral.integral_of_le
        (le_of_lt phasePeriod_pos)]
      rw [show phasePeriod = 2 * Real.pi by rfl]
      rw [intervalIntegral.integral_mul_const]
      rw [show
        (∫ phase : ℝ in 0..2 * Real.pi,
          Real.sin (phase * (scale : ℝ))) = 0 by
        simpa [mul_comm] using
          integral_sin_int_mul_two_pi scale]
      simp

/-- The complementary channel is orthogonal to the complete Fourier image. -/
theorem inner_constantSecondPhaseL2_infiniteFourierL2
    (amplitude : Hat.RealEnergySector)
    (source : NativeFourierL2Source) :
    inner ℝ
        (constantSecondPhaseL2 amplitude)
        (infiniteFourierL2 source) = 0 := by
  have hmapped :=
    (infiniteFourierL2_hasSum source).mapL
      (innerSL ℝ
        (constantSecondPhaseL2 amplitude))
  have hzero :
      HasSum (fun _scale : ℤ => (0 : ℝ)) 0 :=
    hasSum_zero
  symm
  apply hzero.unique
  simpa only [
    innerSL_apply_apply,
    inner_constantSecondPhaseL2_phaseCharacterL2]
    using hmapped

/-- Every nonzero complementary constant state lies outside the Fourier image. -/
theorem constantSecondPhaseL2_not_mem_closedImage
    {amplitude : Hat.RealEnergySector}
    (hamplitude : amplitude ≠ 0) :
    constantSecondPhaseL2 amplitude ∉
      nativeFourierClosedImage := by
  intro hmem
  rcases hmem with ⟨source, hsource⟩
  change
    infiniteFourierL2 source =
      constantSecondPhaseL2 amplitude
    at hsource
  have horth :=
    inner_constantSecondPhaseL2_infiniteFourierL2
      amplitude source
  rw [hsource] at horth
  exact
    (inner_self_ne_zero.mpr
      (constantSecondPhaseL2_ne_zero
        hamplitude))
      horth

/-- The closed native character image is a proper subspace of ambient `L²`. -/
theorem nativeFourierClosedImage_ne_top :
    nativeFourierClosedImage ≠ ⊤ := by
  let amplitude : Hat.RealEnergySector :=
    Hat.RealEnergySector.mk
      (Hat.mk 1 0)
  have hamplitude : amplitude ≠ 0 := by
    intro hzero
    have hre :=
      congrArg
        (fun value : Hat.RealEnergySector =>
          value.coeff.re)
        hzero
    simp [amplitude] at hre
  intro htop
  have hmem :
      constantSecondPhaseL2 amplitude ∈
        nativeFourierClosedImage := by
    rw [htop]
    exact Submodule.mem_top
  exact
    constantSecondPhaseL2_not_mem_closedImage
      hamplitude hmem

/--
Consequently the native infinite Fourier isometry is not surjective onto the
whole two-channel phase `L²` carrier.
-/
theorem infiniteFourierL2_not_surjective :
    ¬ Function.Surjective infiniteFourierL2 := by
  intro hsurjective
  apply nativeFourierClosedImage_ne_top
  apply Submodule.eq_top_iff'.mpr
  intro value
  rcases hsurjective value with
    ⟨source, hsource⟩
  exact ⟨source, hsource⟩

end

end NativeInfiniteFourierL2RangeBoundary
end AnalyticEEP
end HatHull
end EEPRH
