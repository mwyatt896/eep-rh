import EEPRH.HatHull.ChiralityCounts

/-!
# Exact cofinal recovery in the Hat hierarchy inverse limit

This file proves the recovery statement supplied solely by the constructed
hierarchy tower: every completed branch is uniquely determined by its
cofinal outer-scale tail.  The proof uses only projective compatibility.

This is a scale-complement theorem.  It must not be confused with the
stronger spatial-complement recovery theorem for nonsingular two-dimensional
Hat tilings; formalizing that theorem requires the collared affine hull.
-/

namespace EEPRH
namespace HatHull

open EulerPatchSystem

/-- All Hat hierarchy observations strictly beyond one cutoff scale. -/
abbrev CofinalTailView (cutoff : ℕ) :=
  (offset : ℕ) →
    hierarchySystem.LegalPatch (cutoff + 1 + offset)

/-- Read the cofinal hierarchy tail of a completed branch. -/
def cofinalTailView
    (cutoff : ℕ)
    (branch : hierarchySystem.Branch) :
    CofinalTailView cutoff :=
  fun offset => branch.patch (cutoff + 1 + offset)

/-- Two inverse-limit branches are equal when every finite patch agrees. -/
theorem hierarchyBranch_ext
    {left right : hierarchySystem.Branch}
    (hpatch : left.patch = right.patch) :
    left = right := by
  cases left
  cases right
  cases hpatch
  rfl

/--
Every cofinal outer-scale tail uniquely determines the complete hierarchy
branch, including all smaller observations.
-/
theorem cofinalTailView_injective
    (cutoff : ℕ) :
    Function.Injective (cofinalTailView cutoff) := by
  intro left right htail
  apply hierarchyBranch_ext
  funext depth
  let outer := cutoff + 1 + depth
  have hdepth : depth ≤ outer := by
    dsimp [outer]
    omega
  have houter :
      left.patch outer = right.patch outer := by
    exact congrFun htail depth
  calc
    left.patch depth =
        hierarchySystem.legalProject hdepth
          (left.patch outer) :=
      (left.projective hdepth).symm
    _ =
        hierarchySystem.legalProject hdepth
          (right.patch outer) := by
      rw [houter]
    _ = right.patch depth :=
      right.projective hdepth

/-- Fold can be evaluated pointwise on an observed cofinal tail. -/
def foldCofinalTail
    (cutoff : ℕ)
    (left right : CofinalTailView cutoff) :
    CofinalTailView cutoff :=
  fun offset =>
    hierarchyFold (cutoff + 1 + offset)
      (left offset) (right offset)

/-- Tail observation commutes exactly with global fixed-carrier Fold. -/
theorem cofinalTailView_foldBranch
    (cutoff : ℕ)
    (left right : hierarchySystem.Branch) :
    cofinalTailView cutoff
        (hierarchySeriesArithmetic.foldBranch left right) =
      foldCofinalTail cutoff
        (cofinalTailView cutoff left)
        (cofinalTailView cutoff right) :=
  rfl

end HatHull
end EEPRH
