import EEPRH.AnalyticEEP.NativeHeatSemigroup
import EEPRH.HatHull.OneStepRefinement

/-!
# The exact PF-normalized Hat cylinder tower

The auxiliary one-step refinement space is canonically the next nonempty
Hat hierarchy cylinder.  Transporting the square-root Perron--Frobenius
refinement through that equivalence produces an honest scale map

`CylinderSpace (d+1) → CylinderSpace (d+2)`.

This module proves that the scale map is linear, energy preserving, and has
the PF coarsening map as a left inverse.  It supplies the exact connecting
maps needed for the EEP analytic direct system; no external coordinate
spectrum is introduced.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

noncomputable section

/--
Reindex one refined cylinder by the exact legal-prefix/child-slot
equivalence.
-/
def refinedToNextLinearEquiv
    (depth : ℕ) :
    RefinedCylinderSpace depth.succ ≃ₗ[ℝ]
      CylinderSpace depth.succ.succ where
  toFun fine next :=
    let address := legalPatchSuccEquiv depth next
    fine address.1 address.2
  invFun next coarse slot :=
    next (refineLegalPatch coarse slot)
  left_inv fine := by
    funext coarse slot
    change
      fine
          (legalPatchSuccEquiv depth
            (refineLegalPatch coarse slot)).1
          (legalPatchSuccEquiv depth
            (refineLegalPatch coarse slot)).2 =
        fine coarse slot
    exact congrArg
      (fun address : OneStepAddress depth =>
        fine address.1 address.2)
      ((legalPatchSuccEquiv depth).apply_symm_apply
        ⟨coarse, slot⟩)
  right_inv next := by
    funext refined
    change
      next
          (refineLegalPatch
            (legalPatchSuccEquiv depth refined).1
            (legalPatchSuccEquiv depth refined).2) =
        next refined
    exact congrArg next
      ((legalPatchSuccEquiv depth).symm_apply_apply
        refined)
  map_add' left right := rfl
  map_smul' scalar state := rfl

@[simp]
theorem refinedToNextLinearEquiv_apply
    (depth : ℕ)
    (fine : RefinedCylinderSpace depth.succ)
    (next : hierarchySystem.LegalPatch depth.succ.succ) :
    refinedToNextLinearEquiv depth fine next =
      fine
        (legalPatchSuccEquiv depth next).1
        (legalPatchSuccEquiv depth next).2 :=
  rfl

@[simp]
theorem refinedToNextLinearEquiv_symm_apply
    (depth : ℕ)
    (next : CylinderSpace depth.succ.succ)
    (coarse : hierarchySystem.LegalPatch depth.succ)
    (slot : ChildSlot (terminalParent coarse.1)) :
    (refinedToNextLinearEquiv depth).symm next coarse slot =
      next (refineLegalPatch coarse slot) :=
  rfl

/-- One actual PF-normalized transition in the nonempty Hat cylinder tower. -/
def towerRefine
    (depth : ℕ) :
    CylinderSpace depth.succ →ₗ[ℝ]
      CylinderSpace depth.succ.succ where
  toFun state :=
    refinedToNextLinearEquiv depth
      (normalizedRefine state)
  map_add' left right := by
    rw [normalizedRefine_add]
    exact (refinedToNextLinearEquiv depth).map_add _ _
  map_smul' scalar state := by
    rw [normalizedRefine_smul]
    exact (refinedToNextLinearEquiv depth).map_smul _ _

@[simp]
theorem towerRefine_apply
    (depth : ℕ)
    (state : CylinderSpace depth.succ)
    (next : hierarchySystem.LegalPatch depth.succ.succ) :
    towerRefine depth state next =
      Real.sqrt
          (slotProbability
            (terminalParent
              (legalPatchSuccEquiv depth next).1.1)
            (legalPatchSuccEquiv depth next).2) •
        state (legalPatchSuccEquiv depth next).1 :=
  rfl

/-- PF coarsening transported back from the next actual cylinder level. -/
def towerAverage
    (depth : ℕ) :
    CylinderSpace depth.succ.succ →ₗ[ℝ]
      CylinderSpace depth.succ where
  toFun next :=
    average
      ((refinedToNextLinearEquiv depth).symm next)
  map_add' left right := by
    rw [(refinedToNextLinearEquiv depth).symm.map_add]
    exact average_add _ _
  map_smul' scalar state := by
    rw [(refinedToNextLinearEquiv depth).symm.map_smul]
    exact average_smul scalar _

/-- PF coarsening is a left inverse of actual hierarchy refinement. -/
@[simp]
theorem towerAverage_towerRefine
    (depth : ℕ)
    (state : CylinderSpace depth.succ) :
    towerAverage depth (towerRefine depth state) =
      state := by
  change average
      ((refinedToNextLinearEquiv depth).symm
        ((refinedToNextLinearEquiv depth)
          (normalizedRefine state))) = state
  rw [(refinedToNextLinearEquiv depth).symm_apply_apply]
  exact average_normalizedRefine state

/-- Reindexing a refined cylinder as the next legal level preserves energy. -/
theorem cylinderEnergy_refinedToNext
    (depth : ℕ)
    (fine : RefinedCylinderSpace depth.succ) :
    cylinderEnergy (refinedToNextLinearEquiv depth fine) =
      refinedCylinderEnergy fine := by
  unfold cylinderEnergy refinedCylinderEnergy
  calc
    (∑ next,
        Hat.energy
          ((refinedToNextLinearEquiv depth fine) next).coeff) =
        ∑ address : OneStepAddress depth,
          Hat.energy (fine address.1 address.2).coeff := by
            simpa only [refinedToNextLinearEquiv_apply] using
              (legalPatchSuccEquiv depth).sum_comp
                (fun address : OneStepAddress depth =>
                  Hat.energy
                    (fine address.1 address.2).coeff)
    _ =
        ∑ coarse,
          ∑ slot,
            Hat.energy (fine coarse slot).coeff := by
              rw [Fintype.sum_sigma]

/-- The actual PF hierarchy transition preserves native Hat energy exactly. -/
theorem cylinderEnergy_towerRefine
    (depth : ℕ)
    (state : CylinderSpace depth.succ) :
    cylinderEnergy (towerRefine depth state) =
      cylinderEnergy state := by
  rw [show towerRefine depth state =
      refinedToNextLinearEquiv depth
        (normalizedRefine state) from rfl]
  rw [cylinderEnergy_refinedToNext,
    refinedCylinderEnergy_normalizedRefine]

end

end AnalyticEEP
end HatHull
end EEPRH
