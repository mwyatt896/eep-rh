import EEPRH.AnalyticEEP.NativeThetaNormalizedGlobalCAPEnergy

/-!
# Primitive-cell completion of the theta-normalized CAP energy

The global energy in `NativeThetaNormalizedGlobalCAPEnergy` contains a
completed theta sum.  This file resolves that sum into its primitive
Hat-frequency cells and proves three facts directly from the authenticated
frequency inflation and reciprocal CAP substitution rules:

1. every cell has nonnegative energy;
2. the primitive cells are summable and their sum is exactly the global
   theta/CAP energy;
3. one legal inflation step is an exact reindexing of those cells.

Thus the global conservation theorem is not a freely chosen scalar reservoir:
it is the completion of an explicit finite-cell ledger.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeThetaNormalizedCAPCompletion

open scoped BigOperators RealInnerProductSpace
open NativeEulerCAPClosingRoute
open NativeHatFrequencyModule
open NativeHatFrequencyTheta
open NativeThetaNormalizedGlobalCAPEnergy

noncomputable section

/-- Energy carried by one native Hat-frequency cell and one reciprocal CAP
current in the moving metric fibre. -/
def thetaNormalizedCAPCellEnergy
    (time : ℝ)
    (weights : ℝ × ℝ)
    (current : CAPReciprocalCurrent)
    (frequency : HatFrequency) : ℝ :=
  hatFrequencyGaussian time weights.1 weights.2 frequency *
    weightedReciprocalCAPEnergy weights.1 weights.2 current

/-- Each primitive theta/CAP cell has nonnegative energy. -/
theorem thetaNormalizedCAPCellEnergy_nonnegative
    {time : ℝ}
    {weights : ℝ × ℝ}
    (hexpanding : 0 ≤ weights.1)
    (hcontracting : 0 ≤ weights.2)
    (current : CAPReciprocalCurrent)
    (frequency : HatFrequency) :
    0 ≤ thetaNormalizedCAPCellEnergy
      time weights current frequency := by
  unfold thetaNormalizedCAPCellEnergy
  exact mul_nonneg
    (hatFrequencyGaussian_nonneg
      time weights.1 weights.2 frequency)
    (weightedReciprocalCAPEnergy_nonnegative
      hexpanding hcontracting current)

/-- Primitive theta/CAP cells are absolutely summable. -/
theorem summable_thetaNormalizedCAPCellEnergy
    {time : ℝ}
    {weights : ℝ × ℝ}
    (htime : 0 < time)
    (hexpanding : 0 < weights.1)
    (hcontracting : 0 < weights.2)
    (current : CAPReciprocalCurrent) :
    Summable
      (thetaNormalizedCAPCellEnergy time weights current) := by
  unfold thetaNormalizedCAPCellEnergy
  exact
    (summable_hatFrequencyGaussian
      htime hexpanding hcontracting).mul_right _

/-- The completed global energy is exactly the sum of its primitive cells. -/
theorem hasSum_thetaNormalizedCAPCellEnergy
    {time : ℝ}
    {weights : ℝ × ℝ}
    (htime : 0 < time)
    (hexpanding : 0 < weights.1)
    (hcontracting : 0 < weights.2)
    (current : CAPReciprocalCurrent) :
    HasSum
        (thetaNormalizedCAPCellEnergy time weights current)
        (thetaNormalizedGlobalCAPEnergy time weights current) := by
  unfold thetaNormalizedCAPCellEnergy
    thetaNormalizedGlobalCAPEnergy hatFrequencyTheta
  exact
    (summable_hatFrequencyGaussian
      htime hexpanding hcontracting).hasSum.mul_right _

/-- One primitive cell is transported losslessly by simultaneous frequency
inflation, CAP substitution, and contragredient metric update. -/
theorem thetaNormalizedCAPCellEnergy_inflate
    (time : ℝ)
    (weights : ℝ × ℝ)
    (current : CAPReciprocalCurrent)
    (frequency : HatFrequency) :
    thetaNormalizedCAPCellEnergy
        time
        (inverseInflatedCAPWeights weights)
        (reciprocalCAPSubstitution current)
        (inflateFrequency frequency) =
      thetaNormalizedCAPCellEnergy
        time weights current frequency := by
  unfold thetaNormalizedCAPCellEnergy hatFrequencyGaussian
  rw [anisotropicGaussianMode_inflate,
    weightedEnergy_inverseWeights_substitution]
  rw [show
      (inverseInflatedCAPWeights weights).1 * etaReal ^ 2 =
        weights.1 by
    simp only [inverseInflatedCAPWeights]
    calc
      weights.1 * etaConjReal ^ 2 * etaReal ^ 2 =
          weights.1 * (etaConjReal ^ 2 * etaReal ^ 2) := by ring
      _ = weights.1 := by
        rw [etaConj_sq_mul_eta_sq, mul_one]]
  rw [show
      (inverseInflatedCAPWeights weights).2 * etaConjReal ^ 2 =
        weights.2 by
    simp only [inverseInflatedCAPWeights]
    calc
      weights.2 * etaReal ^ 2 * etaConjReal ^ 2 =
          weights.2 * (etaReal ^ 2 * etaConjReal ^ 2) := by ring
      _ = weights.2 := by
        rw [eta_sq_mul_etaConj_sq, mul_one]]

/-- The primitive cell ledger at every completed hierarchy collar. -/
def completedThetaNormalizedCAPCellEnergy
    (completion : CompletedThetaNormalizedCAPCurrent)
    (depth : ℕ)
    (frequency : HatFrequency) : ℝ :=
  thetaNormalizedCAPCellEnergy
    completion.time
    (completion.weights depth)
    (completion.current depth)
    frequency

/-- Every completed collar is the sum of its primitive cell energies. -/
theorem CompletedThetaNormalizedCAPCurrent.hasSum_cellEnergy
    (completion : CompletedThetaNormalizedCAPCurrent)
    (depth : ℕ) :
    HasSum
        (completedThetaNormalizedCAPCellEnergy completion depth)
        (completion.energyAt depth) := by
  unfold completedThetaNormalizedCAPCellEnergy
    CompletedThetaNormalizedCAPCurrent.energyAt
  exact hasSum_thetaNormalizedCAPCellEnergy
    completion.time_pos
    (completion.weights_pos depth).1
    (completion.weights_pos depth).2
    (completion.current depth)

/-- Primitive cell transport in an arbitrary completed hierarchy. -/
theorem CompletedThetaNormalizedCAPCurrent.cellEnergy_inflate
    (completion : CompletedThetaNormalizedCAPCurrent)
    (depth : ℕ)
    (frequency : HatFrequency) :
    completedThetaNormalizedCAPCellEnergy completion (depth + 1)
        (inflateFrequency frequency) =
      completedThetaNormalizedCAPCellEnergy completion depth frequency := by
  unfold completedThetaNormalizedCAPCellEnergy
  rw [completion.weights_coherent, completion.current_coherent]
  exact thetaNormalizedCAPCellEnergy_inflate
    completion.time (completion.weights depth)
      (completion.current depth) frequency

end

end NativeThetaNormalizedCAPCompletion
end AnalyticEEP
end HatHull
end EEPRH
