import EEPRH.AnalyticEEP.NativeEulerMellinCellwiseEmbedding

/-!
# The authenticated finite Hat cylinder measure

The PF slot probabilities already used by legal Hat refinement determine a
positive weight on every finite hierarchy cylinder.  Root cylinders have
weight one and a child cylinder has the weight of its parent multiplied by
the authenticated probability of its terminal child slot.

This is the finite measure needed by the faithful occurrence synthesis.  No
spectral parameter, Euler current, Xi value, zero predicate, or analytic
admission law occurs here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatCylinderMeasure

noncomputable section

/-- PF weight of one nonempty legal hierarchy cylinder.  The natural depth
parameter agrees with `MellinCAPHilbert depth`: its coordinates are legal
patches of length `depth + 1`. -/
def hatCylinderWeight :
    (depth : ℕ) → hierarchySystem.LegalPatch depth.succ → ℝ
  | 0, _patch => 1
  | depth + 1, patch =>
      hatCylinderWeight depth
          (legalPatchSuccEquiv depth patch).1 *
        slotProbability
          (terminalParent
            (legalPatchSuccEquiv depth patch).1.1)
          (legalPatchSuccEquiv depth patch).2

@[simp]
theorem hatCylinderWeight_zero
    (patch : hierarchySystem.LegalPatch 1) :
    hatCylinderWeight 0 patch = 1 :=
  rfl

@[simp]
theorem hatCylinderWeight_succ
    (depth : ℕ)
    (patch : hierarchySystem.LegalPatch depth.succ.succ) :
    hatCylinderWeight depth.succ patch =
      hatCylinderWeight depth
          (legalPatchSuccEquiv depth patch).1 *
        slotProbability
          (terminalParent
            (legalPatchSuccEquiv depth patch).1.1)
          (legalPatchSuccEquiv depth patch).2 :=
  rfl

/-- Every legal finite Hat cylinder has strictly positive PF weight. -/
theorem hatCylinderWeight_pos
    (depth : ℕ)
    (patch : hierarchySystem.LegalPatch depth.succ) :
    0 < hatCylinderWeight depth patch := by
  induction depth with
  | zero => simp
  | succ depth ih =>
      rw [hatCylinderWeight_succ]
      exact mul_pos
        (ih (legalPatchSuccEquiv depth patch).1)
        (slotProbability_pos
          (terminalParent
            (legalPatchSuccEquiv depth patch).1.1)
          (legalPatchSuccEquiv depth patch).2)

/-- The square root used to normalize one cylinder is nonzero. -/
theorem sqrt_hatCylinderWeight_ne_zero
    (depth : ℕ)
    (patch : hierarchySystem.LegalPatch depth.succ) :
    Real.sqrt (hatCylinderWeight depth patch) ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.2 (hatCylinderWeight_pos depth patch))

/-- Total finite mass at one hierarchy depth. -/
def hatCylinderMass (depth : ℕ) : ℝ :=
  ∑ patch : hierarchySystem.LegalPatch depth.succ,
    hatCylinderWeight depth patch

/-- Refinement preserves the total cylinder mass. -/
theorem hatCylinderMass_succ (depth : ℕ) :
    hatCylinderMass depth.succ = hatCylinderMass depth := by
  unfold hatCylinderMass
  calc
    (∑ patch : hierarchySystem.LegalPatch depth.succ.succ,
        hatCylinderWeight depth.succ patch) =
      ∑ address : OneStepAddress depth,
        hatCylinderWeight depth address.1 *
          slotProbability
            (terminalParent address.1.1) address.2 := by
        simpa only [hatCylinderWeight_succ] using
          (legalPatchSuccEquiv depth).sum_comp
            (fun address : OneStepAddress depth =>
              hatCylinderWeight depth address.1 *
                slotProbability
                  (terminalParent address.1.1) address.2)
    _ =
      ∑ parent : hierarchySystem.LegalPatch depth.succ,
        ∑ slot : ChildSlot (terminalParent parent.1),
          hatCylinderWeight depth parent *
            slotProbability (terminalParent parent.1) slot := by
        rw [Fintype.sum_sigma]
    _ =
      ∑ parent : hierarchySystem.LegalPatch depth.succ,
        hatCylinderWeight depth parent := by
        apply Finset.sum_congr rfl
        intro parent _
        rw [← Finset.mul_sum, sum_slotProbability, mul_one]

/-- Every depth has the same positive total mass as the finite root family. -/
theorem hatCylinderMass_eq_rootMass (depth : ℕ) :
    hatCylinderMass depth = hatCylinderMass 0 := by
  induction depth with
  | zero => rfl
  | succ depth ih => rw [hatCylinderMass_succ, ih]

end

end NativeHatCylinderMeasure
end AnalyticEEP
end HatHull
end EEPRH

