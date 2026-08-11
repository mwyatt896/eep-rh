import EEPRH.EinsteinNormalForm

/-!
# Products and attempted combinations of Euler tiling systems

The direct product below models a combination whose two components must both
remain legal at every depth.  Such a product is globally complete exactly
when both factors are globally complete.  Consequently, attaching another
component cannot repair an Euler-incomplete factor when the combined rules
genuinely require both components.

This does not model a coupled local recoding; a successful coupled recoding is
handled by `EinsteinNormalForm` and the carrier-extraction theorem.
-/

namespace EEPRH

open EulerPatchSystem

/-- Depthwise conjunction of two Euler patch systems. -/
def EulerPatchSystem.product
    (X Y : EulerPatchSystem) :
    EulerPatchSystem where
  Patch depth := X.Patch depth × Y.Patch depth
  Legal p := X.Legal p.1 ∧ Y.Legal p.2
  project hio p :=
    (X.project hio p.1, Y.project hio p.2)
  project_refl p := by
    simp only [Prod.ext_iff]
    exact ⟨X.project_refl p.1, Y.project_refl p.2⟩
  project_trans him hmo p := by
    simp only [Prod.ext_iff]
    exact
      ⟨X.project_trans him hmo p.1,
        Y.project_trans him hmo p.2⟩
  project_legal hio p hp :=
    ⟨X.project_legal hio p.1 hp.1,
      Y.project_legal hio p.2 hp.2⟩

namespace EulerPatchSystem

variable (X Y : EulerPatchSystem)

/-- Project a completed product state to its left component. -/
def productBranchLeft
    (branch : (X.product Y).Branch) :
    X.Branch where
  patch depth :=
    ⟨(branch.patch depth).1.1, (branch.patch depth).2.1⟩
  projective hio := by
    apply Subtype.ext
    exact congrArg (fun p => p.1)
      (congrArg Subtype.val (branch.projective hio))

/-- Project a completed product state to its right component. -/
def productBranchRight
    (branch : (X.product Y).Branch) :
    Y.Branch where
  patch depth :=
    ⟨(branch.patch depth).1.2, (branch.patch depth).2.2⟩
  projective hio := by
    apply Subtype.ext
    exact congrArg (fun p => p.2)
      (congrArg Subtype.val (branch.projective hio))

/-- Combine completed component states into a completed product state. -/
def productBranch
    (left : X.Branch)
    (right : Y.Branch) :
    (X.product Y).Branch where
  patch depth :=
    ⟨((left.patch depth).1, (right.patch depth).1),
      left.patch depth |>.2,
      right.patch depth |>.2⟩
  projective hio := by
    apply Subtype.ext
    exact Prod.ext
      (congrArg Subtype.val (left.projective hio))
      (congrArg Subtype.val (right.projective hio))

/-- Projecting a product branch to the left recovers its left input. -/
@[simp]
theorem productBranchLeft_productBranch
    (left : X.Branch)
    (right : Y.Branch) :
    X.productBranchLeft Y (X.productBranch Y left right) = left := by
  cases left
  rfl

/-- Projecting a product branch to the right recovers its right input. -/
@[simp]
theorem productBranchRight_productBranch
    (left : X.Branch)
    (right : Y.Branch) :
    X.productBranchRight Y (X.productBranch Y left right) = right := by
  cases right
  rfl

/-- A direct combination is globally complete exactly when both factors are. -/
theorem product_branch_nonempty_iff :
    Nonempty (X.product Y).Branch ↔
      Nonempty X.Branch ∧ Nonempty Y.Branch := by
  constructor
  · rintro ⟨branch⟩
    exact
      ⟨⟨X.productBranchLeft Y branch⟩,
        ⟨X.productBranchRight Y branch⟩⟩
  · rintro ⟨⟨left⟩, ⟨right⟩⟩
    exact ⟨X.productBranch Y left right⟩

/-- An incomplete left factor cannot be repaired by a direct combination. -/
theorem product_no_branch_of_left
    (hleft : ¬ Nonempty X.Branch) :
    ¬ Nonempty (X.product Y).Branch := by
  intro hproduct
  exact hleft ((X.product_branch_nonempty_iff Y).mp hproduct).1

/-- An incomplete right factor cannot be repaired by a direct combination. -/
theorem product_no_branch_of_right
    (hright : ¬ Nonempty Y.Branch) :
    ¬ Nonempty (X.product Y).Branch := by
  intro hproduct
  exact hright ((X.product_branch_nonempty_iff Y).mp hproduct).2

end EulerPatchSystem

end EEPRH
