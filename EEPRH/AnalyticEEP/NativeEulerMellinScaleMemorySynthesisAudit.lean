import EEPRH.AnalyticEEP.NativeEulerMellinScaleMemoryXiFactorization
import EEPRH.AnalyticEEP.NativeXiMellinProbabilityProjection
import EEPRH.AnalyticEEP.NativeContinuousThetaXiZeroCanonicalCarrier

/-!
# Cross-carrier audit of the scale-memory construction

The finite scale-memory colligation is lossless on the authenticated
occurrence carrier.  This file audits the map currently used to synthesize a
Hat mode from the analytic weighted Mellin reservoir.

That synthesis factors through the single Euclidean-phase Mellin readout.  It
therefore kills the entire orthogonal mean-residual channel.  Consequently it
cannot, without an additional faithful completion map, identify the full
analytic theta current with the canonical continuous positive theta carrier.

This is a theorem about the current implementation, not an assumption about
what a future completed EEP synthesis may do.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerMellinScaleMemorySynthesisAudit

open MeasureTheory
open NativeXiMellinBoundedSynthesis
open NativeXiMellinProbabilityProjection
open NativeXiMellinWeightedReadout
open NativeSpectralHatCoupling
open NativeEulerMellinFiniteHatModeFactorization
open NativeEulerMellinCAPAnalyticCompletion
open NativePhaseHolomorphy
open NativeXiHatOperator

noncomputable section

/-- Equal weighted Mellin readouts give equal synthesized Hat modes. -/
theorem weightedMellinHatSynthesis_eq_of_readout_eq
    {left right : Lp EuclideanPhase 2 weightedLargeTimeMeasure}
    (hreadout : weightedMellinReadout left =
      weightedMellinReadout right) :
    weightedMellinHatSynthesis left =
      weightedMellinHatSynthesis right := by
  rw [weightedMellinHatSynthesis_apply,
    weightedMellinHatSynthesis_apply, hreadout]

/-- The present Hat synthesis sees only the constant mean projection. -/
theorem weightedMellinHatSynthesis_meanProjection
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    weightedMellinHatSynthesis
        (weightedMellinMeanProjection state) =
      weightedMellinHatSynthesis state := by
  apply weightedMellinHatSynthesis_eq_of_readout_eq
  simp [weightedMellinMeanProjection,
    weightedMellinReadout_constantPhaseState]

/-- Every orthogonal weighted Mellin residual is annihilated by the present
readout-based Hat synthesis. -/
theorem weightedMellinHatSynthesis_meanResidual_eq_zero
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    weightedMellinHatSynthesis
        (weightedMellinMeanResidual state) = 0 := by
  calc
    weightedMellinHatSynthesis
        (weightedMellinMeanResidual state) =
        weightedMellinHatSynthesis 0 := by
          apply weightedMellinHatSynthesis_eq_of_readout_eq
          simp [weightedMellinReadout_meanResidual]
    _ = 0 := map_zero weightedMellinHatSynthesis

/-- Hence injectivity of the present synthesis would force every analytic
state to have zero orthogonal scale detail.  This spells out why it cannot be
used as the desired faithful cross-carrier completion merely by relabelling
its codomain. -/
theorem meanResidual_eq_zero_of_weightedMellinHatSynthesis_injective
    (hinjective : Function.Injective weightedMellinHatSynthesis)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    weightedMellinMeanResidual state = 0 := by
  apply hinjective
  calc
    weightedMellinHatSynthesis
        (weightedMellinMeanResidual state) = 0 :=
      weightedMellinHatSynthesis_meanResidual_eq_zero state
    _ = weightedMellinHatSynthesis 0 :=
      (map_zero weightedMellinHatSynthesis).symm

/-- Pointwise formula exposing the finite-dimensional readout through which
every finite visible Hat mode is synthesized. -/
theorem finiteVisibleMellinHatMode_eq_readout_action
    (sigma tau : ℝ) (depth : ℕ) :
    finiteVisibleMellinHatMode sigma tau depth =
      spectralHatMultiplicationOperator
        (euclideanToPhase
          (weightedMellinReadout
            (finiteHatMellinCollarState sigma tau depth)))
        xiOperatorTestState := by
  rfl

end

end NativeEulerMellinScaleMemorySynthesisAudit
end AnalyticEEP
end HatHull
end EEPRH
