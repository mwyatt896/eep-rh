import EEPRH.AnalyticEEP.NativeXiMellinL2Reservoir
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Holder

/-!
# A finite-measure `L²` realization with exact Mellin readout

The unweighted paired theta--Mellin density is already known to lie in
`L¹ ∩ L²` on the large-time ray.  This file packages the same density in a
finite-measure Hilbert reservoir:

* the carrier measure is `a⁻² da` on `a > 1`;
* the encoded state is `a² D(s,a)`;
* pairing with the constant-one state is a bounded `L²` readout;
* the two weights cancel exactly, so the readout reconstructs the original
  paired Mellin integral.

Square-integrability of the encoded state is not assumed.  It follows from a
shifted version of the doubled-exponent theta domination proved for the
unweighted `L²` reservoir.

No zero-location, selection, or Riemann-hypothesis premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinWeightedReadout

open scoped Classical Topology QuadraticAlgebra ENNReal
open MeasureTheory Set
open NativeRenormalizedEulerThetaBridge
open NativeSpectralEulerHalfPlane
open NativeSplitMellinContinuation
open NativeCompletedXiEEP
open NativePhaseHolomorphy
open NativeXiHolomorphy
open NativeXiMellinL2Reservoir

noncomputable section

/-! ## The finite weighted scale measure -/

/-- The inverse-square density on the scale ray. -/
def inverseSquareScaleWeight (scale : ℝ) : ℝ :=
  scale ^ (-2 : ℝ)

/-- Lebesgue measure restricted to the large-time ray. -/
def largeTimeBaseMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioi 1)

/-- The finite scale measure `a⁻² da` on `a > 1`. -/
def weightedLargeTimeMeasure : Measure ℝ :=
  largeTimeBaseMeasure.withDensity
    (fun scale =>
      ENNReal.ofReal (inverseSquareScaleWeight scale))

theorem inverseSquareScaleWeight_integrable :
    Integrable inverseSquareScaleWeight
      largeTimeBaseMeasure := by
  exact integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one

noncomputable instance weightedLargeTimeMeasure_isFinite :
    IsFiniteMeasure weightedLargeTimeMeasure := by
  unfold weightedLargeTimeMeasure
  exact
    isFiniteMeasure_withDensity_ofReal
      inverseSquareScaleWeight_integrable.hasFiniteIntegral

/-! ## Shifted square domination -/

/-- Mellin parameter absorbing both the square and the `a²` reservoir weight. -/
def weightedDoubledMellinSigma (σ : ℝ) : ℝ :=
  2 * σ + 2

theorem weightedDoubledMellinSigma_exponent
    (σ : ℝ) :
    weightedDoubledMellinSigma σ / 2 - 1 = σ := by
  unfold weightedDoubledMellinSigma
  ring

/--
After multiplication by `a²`, the square of one direct Euclidean channel is
dominated by a native theta density with the correspondingly shifted Mellin
exponent.
-/
theorem scale_sq_mul_norm_euclideanNormalizedThetaDensity_sq_le
    {scale : ℝ}
    (hscale : 1 < scale)
    (σ τ : ℝ) :
    scale ^ (2 : ℝ) *
        ‖euclideanNormalizedThetaDensity
          (euclideanMk σ τ) scale‖ ^ 2 ≤
      renormalizedArithmeticTheta Real.pi *
        ‖normalizedThetaMellinDensity
          (weightedDoubledMellinSigma σ) 0 scale‖ := by
  have hscalePos : 0 < scale :=
    lt_trans (by norm_num) hscale
  have hthetaPos :
      0 <
        renormalizedArithmeticTheta
          (Real.pi * scale) :=
    renormalizedArithmeticTheta_pos
      (mul_pos Real.pi_pos hscalePos)
  have hthetaBound :
      renormalizedArithmeticTheta
          (Real.pi * scale) ≤
        renormalizedArithmeticTheta Real.pi :=
    renormalizedArithmeticTheta_pi_mul_le_selfDual
      (le_of_lt hscale)
  rw [
    norm_euclideanNormalizedThetaDensity
      hscalePos,
    norm_normalizedThetaMellinDensity_real
      hscalePos,
    weightedDoubledMellinSigma_exponent]
  simp only [euclideanRe_mk]
  have hpower :
      scale ^ (2 : ℝ) *
          (scale ^ (σ / 2 - 1)) ^ 2 =
        scale ^ σ := by
    calc
      scale ^ (2 : ℝ) *
          (scale ^ (σ / 2 - 1)) ^ 2 =
        scale ^ (2 : ℝ) *
          scale ^ (2 * (σ / 2 - 1)) := by
            congr 1
            calc
              (scale ^ (σ / 2 - 1)) ^ 2 =
                  (scale ^ (σ / 2 - 1)) ^ (2 : ℝ) := by
                    exact
                      (Real.rpow_natCast
                        (scale ^ (σ / 2 - 1)) 2).symm
              _ = scale ^ ((σ / 2 - 1) * 2) :=
                (Real.rpow_mul hscalePos.le
                  (σ / 2 - 1) 2).symm
              _ = scale ^ (2 * (σ / 2 - 1)) := by
                ring
      _ = scale ^ ((2 : ℝ) +
          2 * (σ / 2 - 1)) := by
            rw [← Real.rpow_add hscalePos]
      _ = scale ^ σ := by
            congr 1
            ring
  have hpowerNonneg :
      0 ≤ scale ^ σ :=
    Real.rpow_nonneg hscalePos.le _
  calc
    scale ^ (2 : ℝ) *
          (renormalizedArithmeticTheta
              (Real.pi * scale) *
            scale ^ (σ / 2 - 1)) ^ 2 =
      renormalizedArithmeticTheta
          (Real.pi * scale) ^ 2 *
        (scale ^ (2 : ℝ) *
          (scale ^ (σ / 2 - 1)) ^ 2) := by ring
    _ =
      renormalizedArithmeticTheta
          (Real.pi * scale) ^ 2 *
        scale ^ σ := by rw [hpower]
    _ =
      renormalizedArithmeticTheta
          (Real.pi * scale) *
        (renormalizedArithmeticTheta
            (Real.pi * scale) *
          scale ^ σ) := by ring
    _ ≤
      renormalizedArithmeticTheta Real.pi *
        (renormalizedArithmeticTheta
            (Real.pi * scale) *
          scale ^ σ) :=
      mul_le_mul_of_nonneg_right hthetaBound
        (mul_nonneg hthetaPos.le hpowerNonneg)

/-- The weighted square of every direct channel is integrable. -/
theorem scale_sq_mul_euclideanNormalizedThetaDensity_norm_sq_integrableOn
    (σ τ : ℝ) :
    IntegrableOn
      (fun scale : ℝ =>
        scale ^ (2 : ℝ) *
          ‖euclideanNormalizedThetaDensity
            (euclideanMk σ τ) scale‖ ^ 2)
      (Ioi 1) := by
  have hmajor :
      IntegrableOn
        (fun scale : ℝ =>
          renormalizedArithmeticTheta Real.pi *
            ‖normalizedThetaMellinDensity
              (weightedDoubledMellinSigma σ) 0 scale‖)
        (Ioi 1) :=
    (normalizedThetaMellinDensity_integrableOn_large
      (weightedDoubledMellinSigma σ) 0).norm.const_mul _
  have hmeas :
      AEStronglyMeasurable
        (fun scale : ℝ =>
          scale ^ (2 : ℝ) *
            ‖euclideanNormalizedThetaDensity
              (euclideanMk σ τ) scale‖ ^ 2)
        (volume.restrict (Ioi 1)) := by
    have hscaleMeas :
        AEStronglyMeasurable
          (fun scale : ℝ => scale ^ (2 : ℝ))
          (volume.restrict (Ioi 1)) := by
      fun_prop
    exact hscaleMeas.mul
      ((euclideanNormalizedThetaDensity_integrableOn
        (euclideanMk σ τ)).aestronglyMeasurable.norm.pow 2)
  refine hmajor.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi]
    with scale hscale
  rw [Real.norm_eq_abs,
    abs_of_nonneg
      (mul_nonneg
        (Real.rpow_nonneg (le_of_lt (lt_trans (by norm_num) hscale)) _)
        (sq_nonneg _))]
  exact
    scale_sq_mul_norm_euclideanNormalizedThetaDensity_sq_le
      hscale σ τ

/-! ## The weighted paired state -/

/-- The paired density encoded against the finite inverse-square measure. -/
def weightedPairedMellinDensity
    (σ τ scale : ℝ) :
    EuclideanPhase :=
  scale ^ (2 : ℝ) •
    euclideanPairedLargeTimeDensity
      (euclideanMk σ τ) scale

/-- The weighted squared norm of the paired density is integrable. -/
theorem scale_sq_mul_pairedMellinL2Density_integrableOn
    (σ τ : ℝ) :
    IntegrableOn
      (fun scale : ℝ =>
        scale ^ (2 : ℝ) *
          pairedMellinL2Density σ τ scale)
      (Ioi 1) := by
  let directSq : ℝ → ℝ :=
    fun scale =>
      scale ^ (2 : ℝ) *
        ‖euclideanNormalizedThetaDensity
          (euclideanMk σ τ) scale‖ ^ 2
  let reflectedSq : ℝ → ℝ :=
    fun scale =>
      scale ^ (2 : ℝ) *
        ‖euclideanNormalizedThetaDensity
          (euclideanMk (reflectedSigma σ) (-τ)) scale‖ ^ 2
  have hdirect :
      IntegrableOn directSq (Ioi 1) :=
    scale_sq_mul_euclideanNormalizedThetaDensity_norm_sq_integrableOn
      σ τ
  have hreflected :
      IntegrableOn reflectedSq (Ioi 1) :=
    scale_sq_mul_euclideanNormalizedThetaDensity_norm_sq_integrableOn
      (reflectedSigma σ) (-τ)
  have hmajor :
      IntegrableOn
        (fun scale =>
          2 * directSq scale +
            2 * reflectedSq scale)
        (Ioi 1) :=
    (hdirect.const_mul 2).add
      (hreflected.const_mul 2)
  have hmeas :
      AEStronglyMeasurable
        (fun scale : ℝ =>
          scale ^ (2 : ℝ) *
            pairedMellinL2Density σ τ scale)
        (volume.restrict (Ioi 1)) := by
    have hscaleMeas :
        AEStronglyMeasurable
          (fun scale : ℝ => scale ^ (2 : ℝ))
          (volume.restrict (Ioi 1)) := by
      fun_prop
    exact hscaleMeas.mul
      ((euclideanPairedLargeTimeDensity_integrableOn
        (euclideanMk σ τ)).aestronglyMeasurable.norm.pow 2)
  refine hmajor.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi]
    with scale hscale
  rw [Real.norm_eq_abs,
    abs_of_nonneg
      (mul_nonneg
        (Real.rpow_nonneg (le_of_lt (lt_trans (by norm_num) hscale)) _)
        (show 0 ≤ pairedMellinL2Density σ τ scale by
          unfold pairedMellinL2Density
          positivity))]
  unfold pairedMellinL2Density
  have hreflect :
      1 - euclideanMk σ τ =
        euclideanMk (reflectedSigma σ) (-τ) := by
    rw [← euclideanMk_one, euclideanMk_sub]
    simpa [reflectedSigma]
  unfold euclideanPairedLargeTimeDensity
  rw [hreflect]
  have htriangle :
      ‖euclideanNormalizedThetaDensity
            (euclideanMk σ τ) scale +
          euclideanNormalizedThetaDensity
            (euclideanMk (reflectedSigma σ) (-τ))
            scale‖ ≤
        ‖euclideanNormalizedThetaDensity
            (euclideanMk σ τ) scale‖ +
          ‖euclideanNormalizedThetaDensity
            (euclideanMk (reflectedSigma σ) (-τ))
            scale‖ :=
    norm_add_le _ _
  have htriangleSq :
      ‖euclideanNormalizedThetaDensity
            (euclideanMk σ τ) scale +
          euclideanNormalizedThetaDensity
            (euclideanMk (reflectedSigma σ) (-τ))
            scale‖ ^ 2 ≤
        (‖euclideanNormalizedThetaDensity
            (euclideanMk σ τ) scale‖ +
          ‖euclideanNormalizedThetaDensity
            (euclideanMk (reflectedSigma σ) (-τ))
            scale‖) ^ 2 :=
    pow_le_pow_left₀
      (norm_nonneg _) htriangle 2
  dsimp [directSq, reflectedSq]
  have hscaleSqNonneg :
      0 ≤ scale ^ (2 : ℝ) :=
    Real.rpow_nonneg
      (le_of_lt (lt_trans (by norm_num) hscale)) _
  let directNorm :=
    ‖euclideanNormalizedThetaDensity
      (euclideanMk σ τ) scale‖
  let reflectedNorm :=
    ‖euclideanNormalizedThetaDensity
      (euclideanMk (reflectedSigma σ) (-τ))
      scale‖
  have hsumSq :
      (directNorm + reflectedNorm) ^ 2 ≤
        2 * directNorm ^ 2 +
          2 * reflectedNorm ^ 2 := by
    nlinarith [sq_nonneg (directNorm - reflectedNorm)]
  calc
    scale ^ (2 : ℝ) *
          ‖euclideanNormalizedThetaDensity
              (euclideanMk σ τ) scale +
            euclideanNormalizedThetaDensity
              (euclideanMk (reflectedSigma σ) (-τ))
              scale‖ ^ 2 ≤
      scale ^ (2 : ℝ) *
        (directNorm + reflectedNorm) ^ 2 :=
      mul_le_mul_of_nonneg_left htriangleSq
        hscaleSqNonneg
    _ ≤
      scale ^ (2 : ℝ) *
        (2 * directNorm ^ 2 +
          2 * reflectedNorm ^ 2) :=
      mul_le_mul_of_nonneg_left hsumSq
        hscaleSqNonneg
    _ =
      2 *
          (scale ^ (2 : ℝ) *
            ‖euclideanNormalizedThetaDensity
              (euclideanMk σ τ) scale‖ ^ 2) +
        2 *
          (scale ^ (2 : ℝ) *
            ‖euclideanNormalizedThetaDensity
              (euclideanMk (reflectedSigma σ) (-τ))
              scale‖ ^ 2) := by
      dsimp [directNorm, reflectedNorm]
      ring

/-- The inverse-square measure density cancels one factor of the scale square. -/
theorem inverseSquareScaleWeight_mul_scale_sq
    {scale : ℝ}
    (hscale : 0 < scale) :
    inverseSquareScaleWeight scale *
        scale ^ (2 : ℝ) =
      1 := by
  unfold inverseSquareScaleWeight
  rw [← Real.rpow_add hscale]
  norm_num

/--
The encoded paired density belongs to the weighted `L²` reservoir.  This is
the analytic step that makes the eventual constant-state readout bounded.
-/
theorem weightedPairedMellinDensity_memLp_two
    (σ τ : ℝ) :
    MemLp
      (weightedPairedMellinDensity σ τ)
      2
      weightedLargeTimeMeasure := by
  have hbaseMeas :
      AEStronglyMeasurable
        (weightedPairedMellinDensity σ τ)
        largeTimeBaseMeasure := by
    unfold weightedPairedMellinDensity
    have hscaleMeas :
        AEStronglyMeasurable
          (fun scale : ℝ => scale ^ (2 : ℝ))
          largeTimeBaseMeasure := by
      fun_prop
    exact hscaleMeas.smul
      (euclideanPairedLargeTimeDensity_integrableOn
        (euclideanMk σ τ)).aestronglyMeasurable
  have hweightedMeas :
      AEStronglyMeasurable
        (weightedPairedMellinDensity σ τ)
        weightedLargeTimeMeasure := by
    exact
      AEStronglyMeasurable.mono_ac
        (withDensity_absolutelyContinuous
          largeTimeBaseMeasure
          (fun scale =>
            ENNReal.ofReal
              (inverseSquareScaleWeight scale)))
        hbaseMeas
  apply
    (memLp_two_iff_integrable_sq_norm
      hweightedMeas).2
  unfold weightedLargeTimeMeasure
  rw [integrable_withDensity_iff_integrable_smul']
  · refine Integrable.congr
      (scale_sq_mul_pairedMellinL2Density_integrableOn
        σ τ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with scale hscale
    have hscalePos : 0 < scale :=
      lt_trans (by norm_num) hscale
    have hweightNonneg :
        0 ≤ inverseSquareScaleWeight scale :=
      Real.rpow_nonneg hscalePos.le _
    rw [ENNReal.toReal_ofReal hweightNonneg]
    unfold weightedPairedMellinDensity
      pairedMellinL2Density
    rw [norm_smul, Real.norm_of_nonneg
      (Real.rpow_nonneg hscalePos.le _)]
    have hcancel :=
      inverseSquareScaleWeight_mul_scale_sq
        hscalePos
    symm
    change
      inverseSquareScaleWeight scale *
          (scale ^ (2 : ℝ) *
            ‖euclideanPairedLargeTimeDensity
              (euclideanMk σ τ) scale‖) ^ 2 =
        scale ^ (2 : ℝ) *
          ‖euclideanPairedLargeTimeDensity
            (euclideanMk σ τ) scale‖ ^ 2
    calc
      inverseSquareScaleWeight scale *
          (scale ^ (2 : ℝ) *
            ‖euclideanPairedLargeTimeDensity
              (euclideanMk σ τ) scale‖) ^ 2 =
        (inverseSquareScaleWeight scale *
            scale ^ (2 : ℝ)) *
          scale ^ (2 : ℝ) *
          ‖euclideanPairedLargeTimeDensity
            (euclideanMk σ τ) scale‖ ^ 2 := by
              ring
      _ =
        scale ^ (2 : ℝ) *
          ‖euclideanPairedLargeTimeDensity
            (euclideanMk σ τ) scale‖ ^ 2 := by
              rw [hcancel]
              ring
  · unfold inverseSquareScaleWeight
    fun_prop
  · filter_upwards with scale
    simp

/-- The finite-measure Hilbert state carrying the paired Mellin density. -/
def weightedPairedMellinL2State
    (σ τ : ℝ) :
    Lp EuclideanPhase 2 weightedLargeTimeMeasure :=
  (weightedPairedMellinDensity_memLp_two σ τ).toLp
    (weightedPairedMellinDensity σ τ)

/-- Critical reflection fixes the weighted density pointwise. -/
theorem weightedPairedMellinDensity_reflection
    (σ τ scale : ℝ) :
    weightedPairedMellinDensity
        (reflectedSigma σ) (-τ) scale =
      weightedPairedMellinDensity σ τ scale := by
  unfold weightedPairedMellinDensity
  rw [euclideanPairedLargeTimeDensity_reflection]

/-- Critical reflection fixes the full weighted Hilbert state. -/
theorem weightedPairedMellinL2State_reflection
    (σ τ : ℝ) :
    weightedPairedMellinL2State
        (reflectedSigma σ) (-τ) =
      weightedPairedMellinL2State σ τ := by
  unfold weightedPairedMellinL2State
  apply MemLp.toLp_congr
  filter_upwards with scale
  exact
    weightedPairedMellinDensity_reflection
      σ τ scale

/-! ## Bounded constant-state readout -/

/--
The constant-one scalar state belongs to `L²` because the weighted scale
measure is finite.
-/
def weightedConstantOneState :
    Lp ℝ 2 weightedLargeTimeMeasure :=
  (memLp_const (μ := weightedLargeTimeMeasure)
    (p := (2 : ℝ≥0∞)) (1 : ℝ)).toLp
      (fun _ : ℝ => (1 : ℝ))

/--
Bounded readout from the finite-measure Hilbert reservoir.

It is the Hölder pairing of the constant-one scalar state with a
Euclidean-phase `L²` state, using real scalar multiplication as the bilinear
map.  Its type as a continuous linear map records boundedness directly.
-/
def weightedMellinReadout :
    Lp EuclideanPhase 2 weightedLargeTimeMeasure →L[ℝ]
      EuclideanPhase :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing
    weightedLargeTimeMeasure 2 2
    weightedConstantOneState

/-- The bounded readout is the Bochner integral over the weighted measure. -/
theorem weightedMellinReadout_apply
    (state :
      Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    weightedMellinReadout state =
      ∫ scale : ℝ, state scale
        ∂weightedLargeTimeMeasure := by
  rw [weightedMellinReadout,
    ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  have hone :=
    (memLp_const (μ := weightedLargeTimeMeasure)
      (p := (2 : ℝ≥0∞)) (1 : ℝ)).coeFn_toLp
  filter_upwards [hone] with scale hscale
  unfold weightedConstantOneState
  rw [hscale]
  simp

/-- Explicit operator-norm bound supplied by continuity of the readout. -/
theorem norm_weightedMellinReadout_apply_le
    (state :
      Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    ‖weightedMellinReadout state‖ ≤
      ‖weightedMellinReadout‖ * ‖state‖ :=
  ContinuousLinearMap.le_opNorm
    weightedMellinReadout state

/--
The weighted measure and encoded state cancel exactly under integration.
Thus the bounded readout reconstructs the unweighted Euclidean paired
Mellin integral, rather than merely bounding or approximating it.
-/
theorem weightedMellinReadout_weightedState
    (σ τ : ℝ) :
    weightedMellinReadout
        (weightedPairedMellinL2State σ τ) =
      euclideanPairedMellinIntegral
        (euclideanMk σ τ) := by
  rw [weightedMellinReadout_apply]
  have hcoe :=
    (weightedPairedMellinDensity_memLp_two
      σ τ).coeFn_toLp
  unfold weightedPairedMellinL2State
  rw [integral_congr_ae hcoe]
  unfold weightedLargeTimeMeasure
  rw [integral_withDensity_eq_integral_toReal_smul]
  · unfold euclideanPairedMellinIntegral
      largeTimeBaseMeasure
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with scale hscale
    have hscalePos : 0 < scale :=
      lt_trans (by norm_num) hscale
    have hweightNonneg :
        0 ≤ inverseSquareScaleWeight scale :=
      Real.rpow_nonneg hscalePos.le _
    rw [ENNReal.toReal_ofReal hweightNonneg]
    unfold weightedPairedMellinDensity
    rw [smul_smul,
      inverseSquareScaleWeight_mul_scale_sq
        hscalePos,
      one_smul]
  · unfold inverseSquareScaleWeight
    fun_prop
  · filter_upwards with scale
    simp

/--
Exact reconstruction of the original native phase-valued Mellin integral.
-/
theorem euclideanToPhase_weightedMellinReadout_weightedState
    (σ τ : ℝ) :
    euclideanToPhase
        (weightedMellinReadout
          (weightedPairedMellinL2State σ τ)) =
      pairedMellinIntegral σ τ := by
  rw [weightedMellinReadout_weightedState]
  exact euclideanToPhase_pairedMellinIntegral σ τ

/--
The weighted Hilbert state cannot vanish whenever its native Mellin
coefficient is nonzero.
-/
theorem weightedPairedMellinL2State_ne_zero_of_integral_ne_zero
    {σ τ : ℝ}
    (hintegral : pairedMellinIntegral σ τ ≠ 0) :
    weightedPairedMellinL2State σ τ ≠ 0 := by
  intro hstate
  have hreadout :=
    euclideanToPhase_weightedMellinReadout_weightedState
      σ τ
  rw [hstate, map_zero] at hreadout
  change
    (0 : PhaseScalar) =
      pairedMellinIntegral σ τ at hreadout
  exact hintegral hreadout.symm

end

end NativeXiMellinWeightedReadout
end AnalyticEEP
end HatHull
end EEPRH
