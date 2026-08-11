import EEPRH.AnalyticEEP.NativeChiralCAPPositiveMetric

/-!
# Positive chiral CAP energy versus raw refinement

The chiral CAP form is positive definite and the companion substitution is
self-adjoint for it.  Self-adjointness is not the same as preservation of
energy.  This module computes an exact primitive CAP state on which raw
substitution raises the positive energy from `3` to `18`.

Consequently a Pythagorean refinement identity of the form

`energy (S state) + energy detail = energy state`

cannot hold for every CAP state with a nonnegative detail channel.  Any
global completion used by the centered theta pencil must therefore use the
gauged differential evolution (or an explicitly normalized direction), not
raw CAP substitution as an isometry.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeChiralCAPRefinementEnergyBoundary

open scoped BigOperators Matrix
open NativeChiralCAPPositiveMetric

noncomputable section

/-- The second primitive companion coordinate. -/
def secondCAPBasisState : Fin 2 → ℝ :=
  ![0, 1]

/-- Raw companion refinement sends `(0,1)` to `(-1,3)`. -/
theorem companion_secondCAPBasisState :
    capCompanionSubstitutionReal.mulVec secondCAPBasisState =
      ![-1, 3] := by
  funext index
  fin_cases index <;>
    norm_num [capCompanionSubstitutionReal,
      secondCAPBasisState, Matrix.mulVec,
      Fin.sum_univ_two]

/-- The primitive input has positive chiral CAP energy three. -/
@[simp]
theorem chiralEnergy_secondCAPBasisState :
    chiralCAPPositiveEnergy secondCAPBasisState = 3 := by
  norm_num [chiralCAPPositiveEnergy,
    chiralCAPPositiveMetric, secondCAPBasisState,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Its raw refined image has positive chiral CAP energy eighteen. -/
@[simp]
theorem chiralEnergy_companion_secondCAPBasisState :
    chiralCAPPositiveEnergy
        (capCompanionSubstitutionReal.mulVec
          secondCAPBasisState) = 18 := by
  rw [companion_secondCAPBasisState]
  norm_num [chiralCAPPositiveEnergy,
    chiralCAPPositiveMetric, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

/-- Exact Gram matrix of raw refinement in the positive chiral metric. -/
theorem rawCompanion_refinedPositiveGram :
    capCompanionSubstitutionReal.transpose *
          chiralCAPPositiveMetric *
          capCompanionSubstitutionReal =
      !![3, 7; 7, 18] := by
  funext row column
  fin_cases row <;> fin_cases column <;>
    norm_num [capCompanionSubstitutionReal,
      chiralCAPPositiveMetric, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Raw CAP refinement does not preserve the positive chiral energy. -/
theorem rawCompanion_not_positiveEnergyIsometry :
    ¬ ∀ state : Fin 2 → ℝ,
      chiralCAPPositiveEnergy
          (capCompanionSubstitutionReal.mulVec state) =
        chiralCAPPositiveEnergy state := by
  intro hinvariant
  have h := hinvariant secondCAPBasisState
  norm_num at h

/-- A primitive direction on which raw refinement contracts. -/
def contractingCAPTestState : Fin 2 → ℝ :=
  ![-3, 1]

@[simp]
theorem chiralEnergy_contractingCAPTestState :
    chiralCAPPositiveEnergy contractingCAPTestState = 18 := by
  norm_num [chiralCAPPositiveEnergy,
    chiralCAPPositiveMetric, contractingCAPTestState,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem chiralEnergy_companion_contractingCAPTestState :
    chiralCAPPositiveEnergy
        (capCompanionSubstitutionReal.mulVec
          contractingCAPTestState) = 3 := by
  norm_num [chiralCAPPositiveEnergy,
    chiralCAPPositiveMetric, contractingCAPTestState,
    capCompanionSubstitutionReal,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Raw CAP refinement has both expanding and contracting positive-energy
directions; it is hyperbolic rather than unitary. -/
theorem rawCompanion_has_expanding_and_contracting_directions :
    chiralCAPPositiveEnergy secondCAPBasisState <
        chiralCAPPositiveEnergy
          (capCompanionSubstitutionReal.mulVec
            secondCAPBasisState) ∧
      chiralCAPPositiveEnergy
          (capCompanionSubstitutionReal.mulVec
            contractingCAPTestState) <
        chiralCAPPositiveEnergy contractingCAPTestState := by
  norm_num

/-- Ordinary Euclidean energy of a four-channel detail state. -/
def fourChannelDetailEnergy (detail : Fin 4 → ℝ) : ℝ :=
  dotProduct detail detail

/-- Every four-channel detail has nonnegative energy. -/
theorem fourChannelDetailEnergy_nonnegative
    (detail : Fin 4 → ℝ) :
    0 ≤ fourChannelDetailEnergy detail := by
  have h0 := sq_nonneg (detail 0)
  have h1 := sq_nonneg (detail 1)
  have h2 := sq_nonneg (detail 2)
  have h3 := sq_nonneg (detail 3)
  simp only [fourChannelDetailEnergy, dotProduct,
    Fin.sum_univ_four]
  nlinarith

/--
No nonnegative detail channel can turn the expanding primitive refinement
into a Pythagorean `refined + detail = input` identity.
-/
theorem no_positiveDetail_refinementLedger_secondCAPBasisState :
    ¬ ∃ detail : Fin 4 → ℝ,
      chiralCAPPositiveEnergy
          (capCompanionSubstitutionReal.mulVec
            secondCAPBasisState) +
          fourChannelDetailEnergy detail =
        chiralCAPPositiveEnergy secondCAPBasisState := by
  rintro ⟨detail, hledger⟩
  have hnonnegative :=
    fourChannelDetailEnergy_nonnegative detail
  norm_num at hledger
  linarith

/-- Therefore the proposed positive refinement ledger cannot be universal. -/
theorem no_universal_rawCAPPositiveRefinementLedger :
    ¬ ∀ state : Fin 2 → ℝ,
      ∃ detail : Fin 4 → ℝ,
        chiralCAPPositiveEnergy
            (capCompanionSubstitutionReal.mulVec state) +
            fourChannelDetailEnergy detail =
          chiralCAPPositiveEnergy state := by
  intro huniversal
  exact no_positiveDetail_refinementLedger_secondCAPBasisState
    (huniversal secondCAPBasisState)

end

end NativeChiralCAPRefinementEnergyBoundary
end AnalyticEEP
end HatHull
end EEPRH
