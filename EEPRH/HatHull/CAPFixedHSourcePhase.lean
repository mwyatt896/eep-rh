import EEPRH.HatHull.CAPInfinitePointPatch
import EEPRH.HatHull.CAPAncestryInternalPhase

/-!
# The fixed CAP source patch and its outward-ancestry phase

`CAPInfinitePointPatch` constructs the increasing source patch around the
source-authenticated fixed `H⁰` child.  This file records the same fixed
occurrence as an outward ancestry and proves that its contracting star phase
is exactly zero.

Thus the exact physical source patch and the compact ancestry coordinate use
the same distinguished occurrence.  This is a source-to-transversal
cross-check, not a plane-coverage or hull theorem.
-/

namespace EEPRH
namespace HatHull
namespace CAPFixedHSourcePhase

open MetaTile
open CAPReturnFourierModule
open CAPSourceDisplacementTable
open CAPCutAndProjectDensity
open CAPHierarchyTransversal
open CAPHierarchyDigits
open CAPAncestryTransversal
open CAPInternalHierarchyPhase
open CAPAncestryInternalPhase
open CAPInfinitePointPatch

noncomputable section

/-- The fixed `H⁰` occurrence as one hierarchy letter. -/
def fixedHAncestryLetter : CAPHierarchyLetter :=
  ⟨⟨H, fixedHChildSlot⟩⟩

@[simp] theorem fixedHAncestryLetter_parent :
    fixedHAncestryLetter.parentType = ⟨H⟩ :=
  rfl

@[simp] theorem fixedHAncestryLetter_child :
    fixedHAncestryLetter.childType = ⟨H⟩ := by
  decide

@[simp] theorem fixedHAncestryLetter_orientation :
    (hierarchyDigit
      fixedHAncestryLetter).childOrientation = 0 := by
  rfl

@[simp] theorem fixedHAncestryLetter_coefficient :
    (hierarchyDigit
      fixedHAncestryLetter).coefficient = 0 := by
  rfl

/-- Constant outward ancestry through the source-fixed `H⁰` occurrence. -/
def fixedHAncestry : CAPAncestryAddress :=
  ⟨fun _ => fixedHAncestryLetter, by
    intro depth
    rfl⟩

@[simp] theorem ancestryLetter_fixedH
    (depth : ℕ) :
    ancestryLetter fixedHAncestry depth =
      fixedHAncestryLetter :=
  rfl

@[simp] theorem ancestryTileOrientation_fixedH
    (depth : ℕ) :
    ancestryTileOrientation fixedHAncestry depth = 0 := by
  induction depth with
  | zero =>
      rfl
  | succ depth inductionHypothesis =>
      rw [ancestryTileOrientation_succ,
        inductionHypothesis]
      rw [ancestryLetter_fixedH,
        fixedHAncestryLetter_orientation]
      apply Fin.ext
      decide

@[simp] theorem ancestryParentOrientation_fixedH
    (depth : ℕ) :
    ancestryParentOrientation fixedHAncestry depth = 0 := by
  exact
    ancestryTileOrientation_fixedH (depth + 1)

@[simp] theorem orientedAncestryDigitCoefficient_fixedH
    (depth : ℕ) :
    orientedAncestryDigitCoefficient
        fixedHAncestry depth =
      0 := by
  unfold orientedAncestryDigitCoefficient
  rw [ancestryParentOrientation_fixedH]
  rw [ancestryLetter_fixedH,
    fixedHAncestryLetter_coefficient]
  simp

@[simp] theorem ancestryInternalDigit_fixedH
    (depth : ℕ) :
    ancestryInternalDigit fixedHAncestry depth = 0 := by
  change
    capInternalProjection
        (orientedAncestryDigitCoefficient
          fixedHAncestry depth) =
      0
  rw [orientedAncestryDigitCoefficient_fixedH]
  exact map_zero capInternalProjection

@[simp] theorem ancestryPhaseTerm_fixedH
    (depth : ℕ) :
    ancestryPhaseTerm depth fixedHAncestry = 0 := by
  simp [ancestryPhaseTerm]

/-- The canonical internal phase of the source-fixed ancestry is the zero
phase. -/
@[simp] theorem ancestryInternalPhase_fixedH :
    ancestryInternalPhase fixedHAncestry = 0 := by
  rw [ancestryInternalPhase]
  simp

end

end CAPFixedHSourcePhase
end HatHull
end EEPRH
