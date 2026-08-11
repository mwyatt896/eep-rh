import EEPRH.AnalyticEEP.NativeXiHolomorphy
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Intrinsic square-integrable theta--Mellin reservoir

The first native Mellin energy retained the `L¹` norm of the
`PhaseScalar` density.  This file constructs the Hilbertian version directly
in the Euclidean native phase field:

`E₂(s) = ∫_{1}^{∞} ‖D(s,a)‖² da`.

The proof uses only the already established arithmetic-theta decay.  The
square of one Mellin channel is dominated by the same native theta density
with doubled Mellin exponent; monotonicity of the nonconstant theta
remainder supplies the single finite coefficient needed for that domination.

The resulting energy is finite, nonnegative, and exactly fixed by critical
reflection.  No zero-location statement or Riemann-hypothesis premise is
used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinL2Reservoir

open scoped Classical Topology QuadraticAlgebra
open MeasureTheory Set
open NativeRenormalizedEulerThetaBridge
open NativeSplitMellinContinuation
open NativePhaseHolomorphy
open NativeXiHolomorphy

noncomputable section

/-! ## Monotonicity of the native nonconstant theta remainder -/

/-- Every positive-frequency arithmetic heat mode decreases with time. -/
theorem arithmeticThetaMode_antitone
    {earlier later : ℝ}
    (h : earlier ≤ later)
    (mode : ℕ) :
    arithmeticThetaMode later mode ≤
      arithmeticThetaMode earlier mode := by
  unfold arithmeticThetaMode heatDamping
  apply Real.exp_le_exp.mpr
  have hrate := arithmeticModeRate_pos mode
  nlinarith

/-- The renormalized arithmetic theta remainder decreases on positive time. -/
theorem renormalizedArithmeticTheta_antitone
    {earlier later : ℝ}
    (hearlier : 0 < earlier)
    (h : earlier ≤ later) :
    renormalizedArithmeticTheta later ≤
      renormalizedArithmeticTheta earlier := by
  have hlater : 0 < later := lt_of_lt_of_le hearlier h
  unfold renormalizedArithmeticTheta
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact
    Summable.tsum_le_tsum
      (arithmeticThetaMode_antitone h)
      (summable_arithmeticThetaMode hlater)
      (summable_arithmeticThetaMode hearlier)

/--
After the self-dual scale, the theta remainder is bounded by its value at the
self-dual point.
-/
theorem renormalizedArithmeticTheta_pi_mul_le_selfDual
    {scale : ℝ}
    (hscale : 1 ≤ scale) :
    renormalizedArithmeticTheta (Real.pi * scale) ≤
      renormalizedArithmeticTheta Real.pi := by
  exact
    renormalizedArithmeticTheta_antitone
      Real.pi_pos
      (by
        calc
          Real.pi = Real.pi * 1 := by ring
          _ ≤ Real.pi * scale :=
            mul_le_mul_of_nonneg_left hscale Real.pi_pos.le)

/-! ## Squared direct-channel domination -/

/-- Parameter whose Mellin exponent is twice that of `σ`. -/
def doubledMellinSigma (σ : ℝ) : ℝ :=
  2 * σ - 2

theorem doubledMellinSigma_exponent
    (σ : ℝ) :
    doubledMellinSigma σ / 2 - 1 =
      2 * (σ / 2 - 1) := by
  unfold doubledMellinSigma
  ring

/--
The square of one Euclidean Mellin channel is dominated by an already
integrable native theta channel with doubled exponent.
-/
theorem norm_euclideanNormalizedThetaDensity_sq_le
    {scale : ℝ}
    (hscale : 1 < scale)
    (σ τ : ℝ) :
    ‖euclideanNormalizedThetaDensity
        (euclideanMk σ τ) scale‖ ^ 2 ≤
      renormalizedArithmeticTheta Real.pi *
        ‖normalizedThetaMellinDensity
          (doubledMellinSigma σ) 0 scale‖ := by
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
    doubledMellinSigma_exponent]
  have hpower :
      (scale ^ (σ / 2 - 1)) ^ 2 =
        scale ^ (2 * (σ / 2 - 1)) := by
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
  simp only [euclideanRe_mk] at *
  rw [mul_pow, hpower]
  have hpowerNonneg :
      0 ≤ scale ^ (2 * (σ / 2 - 1)) :=
    Real.rpow_nonneg hscalePos.le _
  calc
    renormalizedArithmeticTheta
          (Real.pi * scale) ^ 2 *
        scale ^ (2 * (σ / 2 - 1)) =
      renormalizedArithmeticTheta
          (Real.pi * scale) *
        (renormalizedArithmeticTheta
            (Real.pi * scale) *
          scale ^ (2 * (σ / 2 - 1))) := by
            ring
    _ ≤
      renormalizedArithmeticTheta Real.pi *
        (renormalizedArithmeticTheta
            (Real.pi * scale) *
          scale ^ (2 * (σ / 2 - 1))) :=
      mul_le_mul_of_nonneg_right hthetaBound
        (mul_nonneg hthetaPos.le hpowerNonneg)

/-- Every direct Euclidean Mellin channel has integrable squared norm. -/
theorem euclideanNormalizedThetaDensity_norm_sq_integrableOn
    (σ τ : ℝ) :
    IntegrableOn
      (fun scale : ℝ =>
        ‖euclideanNormalizedThetaDensity
          (euclideanMk σ τ) scale‖ ^ 2)
      (Ioi 1) := by
  have hmajor :
      IntegrableOn
        (fun scale : ℝ =>
          renormalizedArithmeticTheta Real.pi *
            ‖normalizedThetaMellinDensity
              (doubledMellinSigma σ) 0 scale‖)
        (Ioi 1) :=
    (normalizedThetaMellinDensity_integrableOn_large
      (doubledMellinSigma σ) 0).norm.const_mul _
  have hmeas :
      AEStronglyMeasurable
        (fun scale : ℝ =>
          ‖euclideanNormalizedThetaDensity
            (euclideanMk σ τ) scale‖ ^ 2)
        (volume.restrict (Ioi 1)) :=
    ((euclideanNormalizedThetaDensity_integrableOn
      (euclideanMk σ τ)).aestronglyMeasurable.norm.pow 2)
  refine hmajor.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi]
    with scale hscale
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact
    norm_euclideanNormalizedThetaDensity_sq_le
      hscale σ τ

/-! ## Paired `L²` reservoir -/

/-- Squared Euclidean norm density of the intrinsic paired Mellin channel. -/
def pairedMellinL2Density
    (σ τ scale : ℝ) :
    ℝ :=
  ‖euclideanPairedLargeTimeDensity
      (euclideanMk σ τ) scale‖ ^ 2

/--
The squared norm of the paired Euclidean density is integrable after the
self-dual scale.
-/
theorem pairedMellinL2Density_integrableOn
    (σ τ : ℝ) :
    IntegrableOn
      (pairedMellinL2Density σ τ)
      (Ioi 1) := by
  let directSq : ℝ → ℝ :=
    fun scale =>
      ‖euclideanNormalizedThetaDensity
        (euclideanMk σ τ) scale‖ ^ 2
  let reflectedSq : ℝ → ℝ :=
    fun scale =>
      ‖euclideanNormalizedThetaDensity
        (euclideanMk (reflectedSigma σ) (-τ)) scale‖ ^ 2
  have hdirect :
      IntegrableOn directSq (Ioi 1) :=
    euclideanNormalizedThetaDensity_norm_sq_integrableOn
      σ τ
  have hreflected :
      IntegrableOn reflectedSq (Ioi 1) :=
    euclideanNormalizedThetaDensity_norm_sq_integrableOn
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
        (pairedMellinL2Density σ τ)
        (volume.restrict (Ioi 1)) := by
    unfold pairedMellinL2Density
    exact
      (euclideanPairedLargeTimeDensity_integrableOn
        (euclideanMk σ τ)).aestronglyMeasurable.norm.pow 2
  refine hmajor.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi]
    with scale hscale
  rw [Real.norm_eq_abs,
    abs_of_nonneg
      (show 0 ≤ pairedMellinL2Density σ τ scale by
        unfold pairedMellinL2Density
        positivity)]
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
  nlinarith [htriangleSq,
    norm_nonneg
      (euclideanNormalizedThetaDensity
        (euclideanMk σ τ) scale),
    norm_nonneg
      (euclideanNormalizedThetaDensity
        (euclideanMk (reflectedSigma σ) (-τ))
        scale),
    sq_nonneg
      (‖euclideanNormalizedThetaDensity
          (euclideanMk σ τ) scale‖ -
        ‖euclideanNormalizedThetaDensity
          (euclideanMk (reflectedSigma σ) (-τ))
          scale‖)]

/--
The intrinsic paired density is a genuine vector in the Euclidean-phase
`L²` Hilbert space over the large-time scale ray.
-/
theorem euclideanPairedLargeTimeDensity_memLp_two
    (σ τ : ℝ) :
    MemLp
      (euclideanPairedLargeTimeDensity
        (euclideanMk σ τ))
      2
      (volume.restrict (Ioi 1)) := by
  have hmeas :
      AEStronglyMeasurable
        (euclideanPairedLargeTimeDensity
          (euclideanMk σ τ))
        (volume.restrict (Ioi 1)) :=
    (euclideanPairedLargeTimeDensity_integrableOn
      (euclideanMk σ τ)).aestronglyMeasurable
  apply
    (memLp_two_iff_integrable_sq_norm hmeas).2
  exact pairedMellinL2Density_integrableOn σ τ

/-- The paired theta--Mellin density as an actual native `L²` state. -/
def pairedMellinL2State
    (σ τ : ℝ) :
    Lp EuclideanPhase 2
      ((volume : Measure ℝ).restrict (Ioi 1)) :=
  (euclideanPairedLargeTimeDensity_memLp_two σ τ).toLp
    (euclideanPairedLargeTimeDensity
      (euclideanMk σ τ))

/-- Intrinsic Hilbertian reservoir energy of the paired Mellin density. -/
def pairedMellinL2Energy
    (σ τ : ℝ) :
    ℝ :=
  ∫ scale : ℝ in Ioi 1,
    pairedMellinL2Density σ τ scale

/-- The intrinsic `L²` reservoir energy is finite by construction. -/
theorem pairedMellinL2Energy_integrable
    (σ τ : ℝ) :
    IntegrableOn
      (pairedMellinL2Density σ τ)
      (Ioi 1) :=
  pairedMellinL2Density_integrableOn σ τ

/-- The intrinsic `L²` reservoir energy is nonnegative. -/
theorem pairedMellinL2Energy_nonneg
    (σ τ : ℝ) :
    0 ≤ pairedMellinL2Energy σ τ := by
  unfold pairedMellinL2Energy
    pairedMellinL2Density
  exact integral_nonneg fun _ => sq_nonneg _

/--
The integral reservoir ledger is exactly the squared Hilbert norm of the
native `L²` state; it is not merely an upper bound for that state.
-/
theorem pairedMellinL2Energy_eq_norm_state_sq
    (σ τ : ℝ) :
    pairedMellinL2Energy σ τ =
      ‖pairedMellinL2State σ τ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  rw [L2.inner_def]
  unfold pairedMellinL2Energy pairedMellinL2Density
  apply integral_congr_ae
  have hcoe :=
    (euclideanPairedLargeTimeDensity_memLp_two σ τ).coeFn_toLp
  filter_upwards [hcoe] with scale hscale
  unfold pairedMellinL2State
  rw [hscale]
  exact
    (real_inner_self_eq_norm_sq
      (euclideanPairedLargeTimeDensity
        (euclideanMk σ τ) scale)).symm

/-- Exact critical reflection of the Euclidean paired density. -/
theorem euclideanPairedLargeTimeDensity_reflection
    (σ τ scale : ℝ) :
    euclideanPairedLargeTimeDensity
        (euclideanMk (reflectedSigma σ) (-τ))
        scale =
      euclideanPairedLargeTimeDensity
        (euclideanMk σ τ) scale := by
  have hreflect :
      1 - euclideanMk σ τ =
        euclideanMk (reflectedSigma σ) (-τ) := by
    rw [← euclideanMk_one, euclideanMk_sub]
    simpa [reflectedSigma]
  rw [← hreflect]
  unfold euclideanPairedLargeTimeDensity
  ring

/-- The squared Euclidean reservoir density has exact critical reflection. -/
theorem pairedMellinL2Density_reflection
    (σ τ scale : ℝ) :
    pairedMellinL2Density
        (reflectedSigma σ) (-τ) scale =
      pairedMellinL2Density σ τ scale := by
  unfold pairedMellinL2Density
  rw [euclideanPairedLargeTimeDensity_reflection]

/-- Critical reflection fixes the full native `L²` reservoir state. -/
theorem pairedMellinL2State_reflection
    (σ τ : ℝ) :
    pairedMellinL2State
        (reflectedSigma σ) (-τ) =
      pairedMellinL2State σ τ := by
  unfold pairedMellinL2State
  apply MemLp.toLp_congr
  filter_upwards with scale
  exact
    euclideanPairedLargeTimeDensity_reflection
      σ τ scale

/-- The intrinsic `L²` reservoir energy has exact critical reflection. -/
theorem pairedMellinL2Energy_reflection
    (σ τ : ℝ) :
    pairedMellinL2Energy
        (reflectedSigma σ) (-τ) =
      pairedMellinL2Energy σ τ := by
  unfold pairedMellinL2Energy
  apply setIntegral_congr_fun measurableSet_Ioi
  intro scale _
  exact pairedMellinL2Density_reflection σ τ scale

end

end NativeXiMellinL2Reservoir
end AnalyticEEP
end HatHull
end EEPRH
