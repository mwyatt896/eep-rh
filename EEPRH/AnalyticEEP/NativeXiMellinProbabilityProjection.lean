import EEPRH.AnalyticEEP.NativeXiMellinWeightedReadout
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-!
# The weighted Mellin carrier is a probability Hilbert space

The inverse-square scale measure used by the native weighted Mellin state has
total mass one.  Consequently integration is the canonical conditional
expectation onto constant Euclidean-phase currents.  This file first records
the exact normalization; the ensuing projection and Pythagorean identities
are derived from this probability structure rather than from a desired norm
defect.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinProbabilityProjection

open scoped Classical ENNReal RealInnerProductSpace
open MeasureTheory Set
open NativePhaseHolomorphy
open NativeXiHolomorphy
open NativeXiMellinWeightedReadout

noncomputable section

/-- The inverse-square scale measure has total real mass one. -/
theorem weightedLargeTimeMeasure_real_univ :
    weightedLargeTimeMeasure.real Set.univ = 1 := by
  calc
    weightedLargeTimeMeasure.real Set.univ =
        ∫ _scale : ℝ, (1 : ℝ) ∂weightedLargeTimeMeasure := by
          simp
    _ = ∫ scale : ℝ,
          (ENNReal.ofReal (inverseSquareScaleWeight scale)).toReal
            ∂largeTimeBaseMeasure := by
          unfold weightedLargeTimeMeasure
          rw [integral_withDensity_eq_integral_toReal_smul₀]
          · simp
          · exact
              inverseSquareScaleWeight_integrable.aestronglyMeasurable
                |>.aemeasurable.ennreal_ofReal
          · filter_upwards with scale
            exact ENNReal.ofReal_lt_top
    _ = ∫ scale : ℝ in Set.Ioi 1,
          scale ^ (-2 : ℝ) := by
          unfold largeTimeBaseMeasure inverseSquareScaleWeight
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi]
            with scale hscale
          rw [ENNReal.toReal_ofReal]
          exact Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one hscale)) _
    _ = 1 := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
          norm_num

/-- The inverse-square scale measure has total ENNReal mass one. -/
theorem weightedLargeTimeMeasure_univ :
    weightedLargeTimeMeasure Set.univ = 1 := by
  rw [← ENNReal.toReal_eq_one_iff]
  simpa [Measure.real] using weightedLargeTimeMeasure_real_univ

noncomputable instance weightedLargeTimeMeasure_isProbability :
    IsProbabilityMeasure weightedLargeTimeMeasure where
  measure_univ := weightedLargeTimeMeasure_univ

/-! ## Canonical constant channel and its orthogonal residual -/

/-- Insert a Euclidean phase as the constant channel of the weighted scale
reservoir.  This is fixed by the probability normalization; it has no
parameter- or zero-dependent coefficient. -/
def weightedConstantPhaseState
    (value : EuclideanPhase) :
    Lp EuclideanPhase 2 weightedLargeTimeMeasure :=
  Lp.const 2 weightedLargeTimeMeasure value

theorem weightedConstantPhaseState_coe
    (value : EuclideanPhase) :
    weightedConstantPhaseState value =ᵐ[weightedLargeTimeMeasure]
      (fun _ : ℝ => value) := by
  exact Lp.coeFn_const
    (α := ℝ) (μ := weightedLargeTimeMeasure)
    (p := (2 : ℝ≥0∞)) value

/-- Probability normalization makes the constant-channel insertion an
isometry. -/
theorem norm_weightedConstantPhaseState
    (value : EuclideanPhase) :
    ‖weightedConstantPhaseState value‖ = ‖value‖ := by
  simpa [weightedConstantPhaseState,
    weightedLargeTimeMeasure_real_univ] using
      (Lp.norm_const'
        (μ := weightedLargeTimeMeasure)
        (p := (2 : ℝ≥0∞)) value
        (by norm_num) (by norm_num))

/-- The weighted readout is a left inverse to the canonical constant
channel. -/
theorem weightedMellinReadout_constantPhaseState
    (value : EuclideanPhase) :
    weightedMellinReadout
        (weightedConstantPhaseState value) = value := by
  rw [weightedMellinReadout_apply]
  have hcoe := weightedConstantPhaseState_coe value
  rw [integral_congr_ae hcoe]
  simp [weightedLargeTimeMeasure_real_univ]

/-- Orthogonal projection of a weighted Mellin current onto its visible
constant phase channel. -/
def weightedMellinMeanProjection
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    Lp EuclideanPhase 2 weightedLargeTimeMeasure :=
  weightedConstantPhaseState (weightedMellinReadout state)

/-- The incidence-detail current left after the canonical visible readout. -/
def weightedMellinMeanResidual
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    Lp EuclideanPhase 2 weightedLargeTimeMeasure :=
  state - weightedMellinMeanProjection state

theorem weightedMellinReadout_meanResidual
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    weightedMellinReadout (weightedMellinMeanResidual state) = 0 := by
  simp [weightedMellinMeanResidual, weightedMellinMeanProjection,
    weightedMellinReadout_constantPhaseState]

/-- The visible constant current is orthogonal to the scale-varying
residual. -/
theorem weightedMellinMeanProjection_orthogonal_residual
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    inner ℝ (weightedMellinMeanProjection state)
        (weightedMellinMeanResidual state) = 0 := by
  let value := weightedMellinReadout state
  have hconst :
      weightedMellinMeanProjection state =
        indicatorConstLp 2 MeasurableSet.univ
          (measure_ne_top weightedLargeTimeMeasure Set.univ) value := by
    unfold weightedMellinMeanProjection weightedConstantPhaseState
    exact (indicatorConstLp_univ (p := (2 : ℝ≥0∞))
      (μ := weightedLargeTimeMeasure) (c := value)).symm
  rw [hconst,
    L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ
      MeasurableSet.univ
      (measure_ne_top weightedLargeTimeMeasure Set.univ)]
  have hread := weightedMellinReadout_meanResidual state
  rw [weightedMellinReadout_apply] at hread
  have hread' :
      ∫ x : ℝ in Set.univ,
          (weightedMellinMeanResidual state : ℝ → EuclideanPhase) x
            ∂weightedLargeTimeMeasure = 0 := by
    simpa using hread
  rw [hread']
  simp

/-- Exact probability-space Pythagorean ledger for every weighted Mellin
current.  The visible and residual currents are both derived from the input;
no desired deficit is inserted. -/
theorem weightedMellinMeanProjection_pythagorean
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    ‖state‖ ^ 2 =
      ‖weightedMellinMeanProjection state‖ ^ 2 +
        ‖weightedMellinMeanResidual state‖ ^ 2 := by
  have hreconstruct :
      weightedMellinMeanProjection state +
          weightedMellinMeanResidual state = state := by
    simp [weightedMellinMeanResidual]
  calc
    ‖state‖ ^ 2 =
        ‖weightedMellinMeanProjection state +
          weightedMellinMeanResidual state‖ ^ 2 := by rw [hreconstruct]
    _ = ‖weightedMellinMeanProjection state‖ ^ 2 +
          ‖weightedMellinMeanResidual state‖ ^ 2 := by
      simpa only [pow_two] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (weightedMellinMeanProjection state)
          (weightedMellinMeanResidual state)
          (weightedMellinMeanProjection_orthogonal_residual state)

/-- The canonical visible Euclidean-phase readout is contractive. -/
theorem norm_weightedMellinReadout_le
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    ‖weightedMellinReadout state‖ ≤ ‖state‖ := by
  have hledger := weightedMellinMeanProjection_pythagorean state
  have hprojection :
      ‖weightedMellinMeanProjection state‖ =
        ‖weightedMellinReadout state‖ := by
    unfold weightedMellinMeanProjection
    exact norm_weightedConstantPhaseState _
  rw [hprojection] at hledger
  nlinarith [sq_nonneg ‖weightedMellinMeanResidual state‖,
    norm_nonneg (weightedMellinReadout state), norm_nonneg state]

/-! ## Application to the intrinsic weighted Euler--Mellin state -/

/-- The visible projection of the intrinsic weighted current is exactly the
constant state carrying its paired Mellin coefficient. -/
theorem weightedMellinMeanProjection_weightedState
    (sigma tau : ℝ) :
    weightedMellinMeanProjection
        (weightedPairedMellinL2State sigma tau) =
      weightedConstantPhaseState
        (euclideanPairedMellinIntegral
          (euclideanMk sigma tau)) := by
  unfold weightedMellinMeanProjection
  rw [weightedMellinReadout_weightedState]

/-- Exact positive ledger for the intrinsic weighted Euler--Mellin current. -/
theorem weightedPairedMellinState_positiveLedger
    (sigma tau : ℝ) :
    ‖weightedPairedMellinL2State sigma tau‖ ^ 2 =
      ‖euclideanPairedMellinIntegral
          (euclideanMk sigma tau)‖ ^ 2 +
        ‖weightedMellinMeanResidual
          (weightedPairedMellinL2State sigma tau)‖ ^ 2 := by
  have hledger :=
    weightedMellinMeanProjection_pythagorean
      (weightedPairedMellinL2State sigma tau)
  rw [weightedMellinMeanProjection_weightedState,
    norm_weightedConstantPhaseState] at hledger
  exact hledger

end

end NativeXiMellinProbabilityProjection
end AnalyticEEP
end HatHull
end EEPRH
