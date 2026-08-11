import EEPRH.AnalyticEEP.NativeEEPConditionalFoldCompletionBoundary
import EEPRH.AnalyticEEP.NativeMultiplicativeUniformCompletion

/-!
# Two-carrier resolution of the conditional-Fold completion problem

There is no contradiction between the two established completion results:

* the native uniform completion is a complete normed algebra on which Fold
  is continuous at arbitrary hierarchy depth;
* unrestricted probability `L²` is a positive Hilbert carrier, but pointwise
  Fold is not uniformly bounded on it.

The source-addressed conditional-Fold 2-cell is the exact finite interface.
Its covariance component records the hierarchy detail omitted by conditional
expectation.  Thus evaluation and energy need not be forced into one norm.

This module packages that separation without asserting an arithmetic Green
law or an RH conclusion.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPConditionalFoldTwoCarrierResolution

open NativeEEPConditionalFoldCompletionBoundary
open NativeEEPGradedConditionalFold2Cell

noncomputable section

/-- The complete carrier selected for exact arbitrary-depth Fold. -/
abbrev ConditionalFoldEvaluationCarrier :=
  NativeMultiplicativeUniformCompletion

/-- The evaluation carrier is complete. -/
theorem evaluationCarrier_complete :
    CompleteSpace ConditionalFoldEvaluationCarrier :=
  inferInstance

/-- The evaluation carrier is a normed commutative algebra. -/
noncomputable def evaluationCarrier_normedCommRing :
    NormedCommRing ConditionalFoldEvaluationCarrier :=
  inferInstance

/-- Completed pointwise Fold is jointly continuous on the evaluation
carrier. -/
theorem evaluationCarrier_fold_continuous :
    Continuous
      (fun pair :
          ConditionalFoldEvaluationCarrier ×
            ConditionalFoldEvaluationCarrier =>
        pair.1 * pair.2) :=
  continuous_nativeMultiplicativeUniformFold

/-- Finite hierarchy refinement is exact in the evaluation completion. -/
theorem evaluationCarrier_finiteScale_exact
    {source target : ℕ}
    (h : source ≤ target)
    (state : MultiplicativeTowerObject source) :
    cylinderToNativeMultiplicativeUniformCompletion target
        (multiplicativeTowerMap h state) =
      cylinderToNativeMultiplicativeUniformCompletion source state :=
  cylinderToNativeMultiplicativeUniformCompletion_scale h state

/-- Finite Fold is exactly the restriction of completed multiplication. -/
theorem evaluationCarrier_finiteFold_exact
    (level : ℕ)
    (left right : MultiplicativeTowerObject level) :
    cylinderToNativeMultiplicativeUniformCompletion level
        (multiplicativeCylinderFold left right) =
      cylinderToNativeMultiplicativeUniformCompletion level left *
        cylinderToNativeMultiplicativeUniformCompletion level right :=
  cylinderToNativeMultiplicativeUniformCompletion_fold level left right

/-- Exact summary of the completed two-carrier architecture. -/
structure ConditionalFoldTwoCarrierResolution : Prop where
  finiteConditionalFacesFlat :
    ∀ cutoff : ℕ, ∀ s : ℂ, ∀ parent : MetaTile,
      foldPACurvature cutoff s parent = 0 ∧
        foldOCCurvature cutoff s parent = 0
  evaluationFoldContinuous :
    Continuous
      (fun pair :
          ConditionalFoldEvaluationCarrier ×
            ConditionalFoldEvaluationCarrier =>
        pair.1 * pair.2)
  unrestrictedL2FoldUnbounded :
    ¬ HasUniformStationarySelfFoldEnergyBound

/-- The finite 2-cell, uniform evaluation completion, and Hilbert boundary
all hold simultaneously. -/
theorem nativeConditionalFoldTwoCarrierResolution :
    ConditionalFoldTwoCarrierResolution := by
  refine ⟨?_, evaluationCarrier_fold_continuous,
    no_uniformStationarySelfFoldEnergyBound⟩
  intro cutoff s parent
  exact nativeGradedConditionalFold2Cell_flat cutoff s parent

end

end NativeEEPConditionalFoldTwoCarrierResolution
end AnalyticEEP
end HatHull
end EEPRH
