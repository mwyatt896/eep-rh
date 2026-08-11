import EEPRH.HatHull.CAPAPFaceSubstitution
import EEPRH.AnalyticEEP.NativeHeatSemigroup
import EEPRH.AnalyticEEP.NativeCriticalStripDependency

/-!
# Finite CAP--Mellin boundary audit

The exact CAP occurrence table does yield the cellular identity
`∂₂ σ₂ = σ₁ ∂₂`; hence cellular boundary cancellation is preserved by one
substitution step.  This module checks the additional positive-energy claim
needed by the proposed CAP--Mellin ledger.

PF-normalized Hat refinement is an isometry.  Therefore multiplying its
visible channel by a real factor `m > 1` makes that channel alone carry more
energy than the entire nonzero input.  No nonnegative orthogonal detail
channel can then restore a Pythagorean equality with the original input
energy.  In particular, cellular chain-map compatibility does not by itself
derive the manuscript's finite lossless ledger on the right half-plane.

This is a symbolic theorem for every finite cylinder depth and every nonzero
state; it is not a finite sample or numerical check.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCAPMellinFiniteBoundaryAudit

open NativeCriticalStripDependency

noncomputable section

/-- The exact occurrence-derived CAP cellular boundary identity. -/
theorem capOccurrenceBoundaryChainMap :
    (AP.boundary2 (R := ℤ)) *
          CAPAPFaceSubstitution.faceSubstitution =
      (AP.substitution1 (R := ℤ)) *
          (AP.boundary2 (R := ℤ)) :=
  CAPAPFaceSubstitution.boundary2_faceSubstitution

/-- One PF-normalized legal Hat refinement with an additional scalar weight. -/
def weightedNormalizedRefine
    {depth : ℕ}
    (multiplier : ℝ)
    (state : CylinderSpace depth) :
    RefinedCylinderSpace depth :=
  multiplier • normalizedRefine state

/-- Exact energy of the parameter-weighted visible refinement channel. -/
theorem weightedNormalizedRefine_energy
    {depth : ℕ}
    (multiplier : ℝ)
    (state : CylinderSpace depth) :
    refinedCylinderEnergy
        (weightedNormalizedRefine multiplier state) =
      multiplier ^ 2 * cylinderEnergy state := by
  rw [weightedNormalizedRefine,
    refinedCylinderEnergy_smul,
    refinedCylinderEnergy_normalizedRefine]

/-- A nonzero finite Hat cylinder has strictly positive intrinsic energy. -/
theorem cylinderEnergy_pos_of_ne_zero
    {depth : ℕ}
    {state : CylinderSpace depth}
    (hstate : state ≠ 0) :
    0 < cylinderEnergy state := by
  have hne : cylinderEnergy state ≠ 0 :=
    (cylinderEnergy_eq_zero_iff state).not.mpr hstate
  exact lt_of_le_of_ne
    (cylinderEnergy_nonneg state) (Ne.symm hne)

/-- A multiplier larger than one makes the visible channel strictly expand. -/
theorem weightedNormalizedRefine_energy_strict
    {depth : ℕ}
    {multiplier : ℝ}
    (hmultiplier : 1 < multiplier)
    {state : CylinderSpace depth}
    (hstate : state ≠ 0) :
    cylinderEnergy state <
      refinedCylinderEnergy
        (weightedNormalizedRefine multiplier state) := by
  rw [weightedNormalizedRefine_energy]
  have henergy := cylinderEnergy_pos_of_ne_zero hstate
  have hsquare : 1 < multiplier ^ 2 := by
    nlinarith
  have hproduct :
      0 < (multiplier ^ 2 - 1) * cylinderEnergy state :=
    mul_pos (sub_pos.mpr hsquare) henergy
  nlinarith

/--
No nonnegative scalar detail can complete the expanding visible channel to
the original input energy.
-/
theorem no_scalar_lossless_detail_of_one_lt
    {depth : ℕ}
    {multiplier : ℝ}
    (hmultiplier : 1 < multiplier)
    {state : CylinderSpace depth}
    (hstate : state ≠ 0) :
    ¬ ∃ rho : ℝ,
        0 ≤ rho ∧
          refinedCylinderEnergy
                (weightedNormalizedRefine multiplier state) +
              rho ^ 2 =
            cylinderEnergy state := by
  intro hwitness
  obtain ⟨rho, hrho, hledger⟩ := hwitness
  have hexpands :=
    weightedNormalizedRefine_energy_strict
      hmultiplier hstate
  have hrhoSq : 0 ≤ rho ^ 2 := sq_nonneg rho
  nlinarith

/--
Nor can an actual refined Hat detail channel complete that energy ledger.
-/
theorem no_hat_lossless_detail_of_one_lt
    {depth : ℕ}
    {multiplier : ℝ}
    (hmultiplier : 1 < multiplier)
    {state : CylinderSpace depth}
    (hstate : state ≠ 0) :
    ¬ ∃ detailState : RefinedCylinderSpace depth,
        refinedCylinderEnergy
              (weightedNormalizedRefine multiplier state) +
            refinedCylinderEnergy detailState =
          cylinderEnergy state := by
  intro hwitness
  obtain ⟨detailState, hledger⟩ := hwitness
  have hexpands :=
    weightedNormalizedRefine_energy_strict
      hmultiplier hstate
  have hdetail := refinedCylinderEnergy_nonneg detailState
  nlinarith

/-- The hierarchy multiplier is strictly expanding when `sigma > 1/2`. -/
theorem one_lt_hierarchyMultiplier_of_half_lt
    (point : SpectralPoint)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    1 < hierarchyMultiplier point := by
  by_contra hnot
  have hle : hierarchyMultiplier point ≤ 1 := le_of_not_gt hnot
  have hsigma : point.1 ≤ (1 / 2 : ℝ) :=
    (hierarchyMultiplier_le_one_iff point).mp hle
  linarith

/--
Specialization to the CAP--Mellin hierarchy multiplier: on the strict right
half-plane a finite positive ledger cannot be obtained by taking the
parameter-weighted PF channel plus a detail in the same PF refined-cylinder
carrier.  This theorem does not quantify over the arithmetic-specific
`IntrinsicCAPDetailExtractor` used by the paper's candidate construction.
-/
theorem no_finite_capMellin_lossless_detail_right_half
    {depth : ℕ}
    (point : SpectralPoint)
    (hpoint : (1 / 2 : ℝ) < point.1)
    {state : CylinderSpace depth}
    (hstate : state ≠ 0) :
    ¬ ∃ detailState : RefinedCylinderSpace depth,
        refinedCylinderEnergy
              (weightedNormalizedRefine
                (hierarchyMultiplier point) state) +
            refinedCylinderEnergy detailState =
          cylinderEnergy state :=
  no_hat_lossless_detail_of_one_lt
    (one_lt_hierarchyMultiplier_of_half_lt point hpoint)
    hstate

end

end NativeCAPMellinFiniteBoundaryAudit
end AnalyticEEP
end HatHull
end EEPRH
