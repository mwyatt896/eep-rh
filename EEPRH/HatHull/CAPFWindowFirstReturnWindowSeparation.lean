import EEPRH.HatHull.CAPFWindowFirstReturn
import EEPRH.HatHull.CAPWindowInteriorDisjointness
import EEPRH.HatHull.CAPWindowPrimitivity

/-!
# Unconditional separation of actual `F⁰` first-return window cylinders

The first-return triangle approximation is not needed for symbolic
separation.  A first-return word already carries an exact finite cylinder
obtained by applying its authenticated affine word to the full terminal
`F⁰` CAP window.

This file lifts the unconditional one-step theorem
`distinctSiblingInteriorDisjointness` through arbitrary first-passage words.
The proof is prefix induction:

* words whose first edges differ lie in distinct sibling images;
* words with the same first edge reduce, by injectivity of the affine edge
  map, to their tails; and
* a finished word and a longer first-passage word cannot share their first
  edge, because the latter is forbidden to revisit `F⁰`.

Thus distinct genuine first returns have disjoint cylinder interiors at every
depth, with no triangle-fill, boundary-classification, numerical, or
cryptographic premise.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowFirstReturnWindowSeparation

open Set
open MeasureTheory
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPWindowVolumeEquations
open CAPWindowInteriorDisjointness
open CAPWindowPrimitivity
open CAPFWindowFirstReturn

noncomputable section

/-- Full CAP-window cylinder carried by an arbitrary first-passage word. -/
def firstPassageWindowCylinder
    {depth : ℕ}
    {initial : CAPWindowClass}
    (word : CAPF0FirstPassageWord depth initial) :
    Set CAPProjectionPlane :=
  windowWordCylinder word.toFiniteWord

@[simp] theorem firstPassageWindowCylinder_finish
    {initial : CAPWindowClass}
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = initial)
    (source_eq : edgeSource edge = f0WindowClass) :
    firstPassageWindowCylinder
        (.finish edge target_eq source_eq) =
      edgeAffine edge ''
        (capInternalWindows f0WindowClass :
          Set CAPProjectionPlane) :=
  rfl

@[simp] theorem firstPassageWindowCylinder_step
    {depth : ℕ}
    {initial next : CAPWindowClass}
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = initial)
    (source_eq : edgeSource edge = next)
    (next_ne_f0 : next ≠ f0WindowClass)
    (tail : CAPF0FirstPassageWord depth next) :
    firstPassageWindowCylinder
        (.step edge target_eq source_eq next_ne_f0 tail) =
      edgeAffine edge '' firstPassageWindowCylinder tail := by
  ext point
  constructor
  · rintro ⟨sourcePoint, sourceMembership, rfl⟩
    exact
      ⟨windowWordAffine tail.toFiniteWord sourcePoint,
        ⟨sourcePoint, sourceMembership, rfl⟩, rfl⟩
  · rintro
      ⟨middlePoint,
        ⟨sourcePoint, sourceMembership, rfl⟩,
        rfl⟩
    exact ⟨sourcePoint, sourceMembership, rfl⟩

/-- Every first-passage cylinder lies in the full CAP window of its initial
component. -/
theorem firstPassageWindowCylinder_subset_initial
    {depth : ℕ}
    {initial : CAPWindowClass}
    (word : CAPF0FirstPassageWord depth initial) :
    firstPassageWindowCylinder word ⊆
      (capInternalWindows initial :
        Set CAPProjectionPlane) :=
  windowWordCylinder_subset_initial word.toFiniteWord

/-- The interior of a stepped first-passage cylinder is exactly the affine
image of the tail interior. -/
theorem interior_firstPassageWindowCylinder_step
    {depth : ℕ}
    {initial next : CAPWindowClass}
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = initial)
    (source_eq : edgeSource edge = next)
    (next_ne_f0 : next ≠ f0WindowClass)
    (tail : CAPF0FirstPassageWord depth next) :
    interior
        (firstPassageWindowCylinder
          (.step edge target_eq source_eq next_ne_f0 tail)) =
      edgeAffine edge ''
        interior (firstPassageWindowCylinder tail) := by
  rw [firstPassageWindowCylinder_step]
  exact ((isHomeomorph_edgeAffine edge).image_interior _).symm

/--
Different incoming edges separate the interiors of arbitrary subordinate
cylinders contained in their source windows.
-/
theorem disjoint_edgeAffine_windowBodies_of_edge_ne
    {initial : CAPWindowClass}
    (leftEdge rightEdge : CAPWindowEdge)
    (leftTarget : edgeTarget leftEdge = initial)
    (rightTarget : edgeTarget rightEdge = initial)
    (leftBody rightBody : Set CAPProjectionPlane)
    (leftSubset :
      leftBody ⊆
        (capInternalWindows (edgeSource leftEdge) :
          Set CAPProjectionPlane))
    (rightSubset :
      rightBody ⊆
        (capInternalWindows (edgeSource rightEdge) :
          Set CAPProjectionPlane))
    (hedge : leftEdge ≠ rightEdge) :
    Disjoint
      (interior (edgeAffine leftEdge '' leftBody))
      (interior (edgeAffine rightEdge '' rightBody)) := by
  let leftIncoming : IncomingEdge initial :=
    ⟨leftEdge, leftTarget⟩
  let rightIncoming : IncomingEdge initial :=
    ⟨rightEdge, rightTarget⟩
  have hincoming : leftIncoming ≠ rightIncoming := by
    intro equality
    exact hedge (congrArg Subtype.val equality)
  apply
    (distinctSiblingInteriorDisjointness
      initial leftIncoming rightIncoming hincoming).mono
  · apply interior_mono
    apply Set.image_mono
    simpa [SiblingImage, leftIncoming] using leftSubset
  · apply interior_mono
    apply Set.image_mono
    simpa [SiblingImage, rightIncoming] using rightSubset

/-- First-passage words of arbitrary positive depth from one component. -/
abbrev AnyFirstPassage (initial : CAPWindowClass) :=
  Σ depth : ℕ, CAPF0FirstPassageWord depth initial

/-- Full cylinder of an arbitrary-depth first-passage word. -/
def anyFirstPassageWindowCylinder
    {initial : CAPWindowClass}
    (word : AnyFirstPassage initial) :
    Set CAPProjectionPlane :=
  firstPassageWindowCylinder word.2

/--
All actual first-passage window cylinders from a fixed initial component are
either the same word or have disjoint interiors.
-/
theorem anyFirstPassageWindowInteriorSeparation
    {initial : CAPWindowClass}
    (left : AnyFirstPassage initial) :
    ∀ right : AnyFirstPassage initial,
      left = right ∨
        Disjoint
          (interior (anyFirstPassageWindowCylinder left))
          (interior (anyFirstPassageWindowCylinder right)) := by
  rcases left with ⟨leftDepth, left⟩
  induction left with
  | finish leftEdge leftTarget leftSource =>
      rintro ⟨rightDepth, right⟩
      cases right with
      | finish rightEdge rightTarget rightSource =>
          by_cases hedge : leftEdge = rightEdge
          · subst rightEdge
            have htarget :
                leftTarget = rightTarget :=
              Subsingleton.elim _ _
            cases htarget
            have hsource :
                leftSource = rightSource :=
              Subsingleton.elim _ _
            cases hsource
            left
            rfl
          · right
            have hseparated :=
              disjoint_edgeAffine_windowBodies_of_edge_ne
                leftEdge rightEdge
                leftTarget rightTarget
                (capInternalWindows f0WindowClass :
                  Set CAPProjectionPlane)
                (capInternalWindows f0WindowClass :
                  Set CAPProjectionPlane)
                (by simpa [leftSource])
                (by simpa [rightSource])
                hedge
            simpa [anyFirstPassageWindowCylinder,
              firstPassageWindowCylinder_finish] using hseparated
      | step rightEdge rightTarget rightSource
          rightNextNe rightTail =>
          by_cases hedge : leftEdge = rightEdge
          · subst rightEdge
            exfalso
            apply rightNextNe
            exact rightSource.symm.trans leftSource
          · right
            have hseparated :=
              disjoint_edgeAffine_windowBodies_of_edge_ne
                leftEdge rightEdge
                leftTarget rightTarget
                (capInternalWindows f0WindowClass :
                  Set CAPProjectionPlane)
                (firstPassageWindowCylinder rightTail)
                (by simpa [leftSource])
                (by
                  simpa [rightSource] using
                    firstPassageWindowCylinder_subset_initial rightTail)
                hedge
            simpa [anyFirstPassageWindowCylinder,
              firstPassageWindowCylinder_finish,
              firstPassageWindowCylinder_step] using hseparated
  | step leftEdge leftTarget leftSource leftNextNe
      leftTail inductionHypothesis =>
      rintro ⟨rightDepth, right⟩
      cases right with
      | finish rightEdge rightTarget rightSource =>
          by_cases hedge : leftEdge = rightEdge
          · subst rightEdge
            exfalso
            apply leftNextNe
            exact leftSource.symm.trans rightSource
          · right
            have hseparated :=
              disjoint_edgeAffine_windowBodies_of_edge_ne
                leftEdge rightEdge
                leftTarget rightTarget
                (firstPassageWindowCylinder leftTail)
                (capInternalWindows f0WindowClass :
                  Set CAPProjectionPlane)
                (by
                  simpa [leftSource] using
                    firstPassageWindowCylinder_subset_initial leftTail)
                (by simpa [rightSource])
                hedge
            simpa [anyFirstPassageWindowCylinder,
              firstPassageWindowCylinder_finish,
              firstPassageWindowCylinder_step] using hseparated
      | @step rightTailDepth _ rightNext
          rightEdge rightTarget rightSource
          rightNextNe rightTail =>
          by_cases hedge : leftEdge = rightEdge
          · subst rightEdge
            subst_vars
            rcases
                inductionHypothesis
                  ⟨rightTailDepth, rightTail⟩ with
              htail | htail
            · left
              cases htail
              rfl
            · right
              rw [anyFirstPassageWindowCylinder,
                anyFirstPassageWindowCylinder,
                interior_firstPassageWindowCylinder_step,
                interior_firstPassageWindowCylinder_step]
              exact
                disjoint_image_of_injective
                  (isHomeomorph_edgeAffine leftEdge).injective
                  htail
          · right
            have hseparated :=
              disjoint_edgeAffine_windowBodies_of_edge_ne
                leftEdge rightEdge
                leftTarget rightTarget
                (firstPassageWindowCylinder leftTail)
                (firstPassageWindowCylinder rightTail)
                (by
                  simpa [leftSource] using
                    firstPassageWindowCylinder_subset_initial leftTail)
                (by
                  simpa [rightSource] using
                    firstPassageWindowCylinder_subset_initial rightTail)
                hedge
            simpa [anyFirstPassageWindowCylinder,
              firstPassageWindowCylinder_step] using hseparated

/-! ## Almost-everywhere separation -/

/--
Different incoming edges force arbitrary subordinate window bodies to meet
only on a planar null set.
-/
theorem volume_inter_edgeAffine_windowBodies_eq_zero_of_edge_ne
    {initial : CAPWindowClass}
    (leftEdge rightEdge : CAPWindowEdge)
    (leftTarget : edgeTarget leftEdge = initial)
    (rightTarget : edgeTarget rightEdge = initial)
    (leftBody rightBody : Set CAPProjectionPlane)
    (leftSubset :
      leftBody ⊆
        (capInternalWindows (edgeSource leftEdge) :
          Set CAPProjectionPlane))
    (rightSubset :
      rightBody ⊆
        (capInternalWindows (edgeSource rightEdge) :
          Set CAPProjectionPlane))
    (hedge : leftEdge ≠ rightEdge) :
    volume
        ((edgeAffine leftEdge '' leftBody) ∩
          (edgeAffine rightEdge '' rightBody)) = 0 := by
  let leftIncoming : IncomingEdge initial :=
    ⟨leftEdge, leftTarget⟩
  let rightIncoming : IncomingEdge initial :=
    ⟨rightEdge, rightTarget⟩
  have hincoming : leftIncoming ≠ rightIncoming := by
    intro equality
    exact hedge (congrArg Subtype.val equality)
  apply
    measure_mono_null
      (show
        (edgeAffine leftEdge '' leftBody) ∩
            (edgeAffine rightEdge '' rightBody) ⊆
          SiblingImage leftIncoming ∩
            SiblingImage rightIncoming by
        rintro point ⟨
          ⟨leftPoint, leftMembership, rfl⟩,
          ⟨rightPoint, rightMembership, hpoint⟩⟩
        exact
          ⟨⟨leftPoint, leftSubset leftMembership, rfl⟩,
            ⟨rightPoint, rightSubset rightMembership,
              hpoint⟩⟩)
  exact
    volume_siblingImage_inter_eq_zero_unconditional
      leftIncoming rightIncoming hincoming

/--
All actual first-passage cylinders from one initial component are either the
same word or almost-everywhere disjoint for planar volume.
-/
theorem anyFirstPassageWindowAEDisjoint
    {initial : CAPWindowClass}
    (left : AnyFirstPassage initial) :
    ∀ right : AnyFirstPassage initial,
      left = right ∨
        volume
          (anyFirstPassageWindowCylinder left ∩
            anyFirstPassageWindowCylinder right) = 0 := by
  rcases left with ⟨leftDepth, left⟩
  induction left with
  | finish leftEdge leftTarget leftSource =>
      rintro ⟨rightDepth, right⟩
      cases right with
      | finish rightEdge rightTarget rightSource =>
          by_cases hedge : leftEdge = rightEdge
          · subst rightEdge
            have htarget :
                leftTarget = rightTarget :=
              Subsingleton.elim _ _
            cases htarget
            have hsource :
                leftSource = rightSource :=
              Subsingleton.elim _ _
            cases hsource
            left
            rfl
          · right
            have hnull :=
              volume_inter_edgeAffine_windowBodies_eq_zero_of_edge_ne
                leftEdge rightEdge
                leftTarget rightTarget
                (capInternalWindows f0WindowClass :
                  Set CAPProjectionPlane)
                (capInternalWindows f0WindowClass :
                  Set CAPProjectionPlane)
                (by simpa [leftSource])
                (by simpa [rightSource])
                hedge
            simpa [anyFirstPassageWindowCylinder,
              firstPassageWindowCylinder_finish] using hnull
      | step rightEdge rightTarget rightSource
          rightNextNe rightTail =>
          by_cases hedge : leftEdge = rightEdge
          · subst rightEdge
            exfalso
            apply rightNextNe
            exact rightSource.symm.trans leftSource
          · right
            have hnull :=
              volume_inter_edgeAffine_windowBodies_eq_zero_of_edge_ne
                leftEdge rightEdge
                leftTarget rightTarget
                (capInternalWindows f0WindowClass :
                  Set CAPProjectionPlane)
                (firstPassageWindowCylinder rightTail)
                (by simpa [leftSource])
                (by
                  simpa [rightSource] using
                    firstPassageWindowCylinder_subset_initial rightTail)
                hedge
            simpa [anyFirstPassageWindowCylinder,
              firstPassageWindowCylinder_finish,
              firstPassageWindowCylinder_step] using hnull
  | step leftEdge leftTarget leftSource leftNextNe
      leftTail inductionHypothesis =>
      rintro ⟨rightDepth, right⟩
      cases right with
      | finish rightEdge rightTarget rightSource =>
          by_cases hedge : leftEdge = rightEdge
          · subst rightEdge
            exfalso
            apply leftNextNe
            exact leftSource.symm.trans rightSource
          · right
            have hnull :=
              volume_inter_edgeAffine_windowBodies_eq_zero_of_edge_ne
                leftEdge rightEdge
                leftTarget rightTarget
                (firstPassageWindowCylinder leftTail)
                (capInternalWindows f0WindowClass :
                  Set CAPProjectionPlane)
                (by
                  simpa [leftSource] using
                    firstPassageWindowCylinder_subset_initial leftTail)
                (by simpa [rightSource])
                hedge
            simpa [anyFirstPassageWindowCylinder,
              firstPassageWindowCylinder_finish,
              firstPassageWindowCylinder_step] using hnull
      | @step rightTailDepth _ rightNext
          rightEdge rightTarget rightSource
          rightNextNe rightTail =>
          by_cases hedge : leftEdge = rightEdge
          · subst rightEdge
            subst_vars
            rcases
                inductionHypothesis
                  ⟨rightTailDepth, rightTail⟩ with
              htail | htail
            · left
              cases htail
              rfl
            · right
              rw [anyFirstPassageWindowCylinder,
                anyFirstPassageWindowCylinder,
                firstPassageWindowCylinder_step,
                firstPassageWindowCylinder_step,
                ← Set.image_inter
                  (isHomeomorph_edgeAffine leftEdge).injective]
              exact
                volume_edgeAffine_image_eq_zero
                  leftEdge htail
          · right
            have hnull :=
              volume_inter_edgeAffine_windowBodies_eq_zero_of_edge_ne
                leftEdge rightEdge
                leftTarget rightTarget
                (firstPassageWindowCylinder leftTail)
                (firstPassageWindowCylinder rightTail)
                (by
                  simpa [leftSource] using
                    firstPassageWindowCylinder_subset_initial leftTail)
                (by
                  simpa [rightSource] using
                    firstPassageWindowCylinder_subset_initial rightTail)
                hedge
            simpa [anyFirstPassageWindowCylinder,
              firstPassageWindowCylinder_step] using hnull

/-- Full CAP-window cylinder of a genuine first return. -/
def firstReturnWindowCylinder
    (word : CAPF0FirstReturnWord) :
    Set CAPProjectionPlane :=
  windowWordCylinder (firstReturnFiniteWord word)

/--
Distinct genuine first-return words have disjoint actual cylinder interiors.
This is unconditional and holds across unequal return depths.
-/
theorem firstReturnWindowInteriorSeparation :
    ∀ left right : CAPF0FirstReturnWord,
      left ≠ right →
        Disjoint
          (interior (firstReturnWindowCylinder left))
          (interior (firstReturnWindowCylinder right)) := by
  intro left right hne
  rcases
      anyFirstPassageWindowInteriorSeparation
        left right with
    hequal | hdisjoint
  · exact False.elim (hne hequal)
  · simpa [firstReturnWindowCylinder,
      firstReturnFiniteWord,
      anyFirstPassageWindowCylinder,
      firstPassageWindowCylinder] using hdisjoint

/--
Distinct genuine first-return cylinders are pairwise almost-everywhere
disjoint for planar volume.
-/
theorem firstReturnWindowAEDisjoint :
    ∀ left right : CAPF0FirstReturnWord,
      left ≠ right →
        AEDisjoint volume
          (firstReturnWindowCylinder left)
          (firstReturnWindowCylinder right) := by
  intro left right hne
  rcases
      anyFirstPassageWindowAEDisjoint left right with
    hequal | hnull
  · exact False.elim (hne hequal)
  · change
      volume
          (windowWordCylinder
              (firstReturnFiniteWord left) ∩
            windowWordCylinder
              (firstReturnFiniteWord right)) = 0
    simpa [firstReturnFiniteWord,
      anyFirstPassageWindowCylinder,
      firstPassageWindowCylinder] using hnull

/-- Pairwise almost-everywhere disjointness of the full first-return family. -/
theorem firstReturnWindow_pairwise_aedisjoint :
    Pairwise (fun left right : CAPF0FirstReturnWord =>
      AEDisjoint volume
        (firstReturnWindowCylinder left)
        (firstReturnWindowCylinder right)) := by
  intro left right hne
  exact firstReturnWindowAEDisjoint left right hne

/-- The union of all genuine first-return cylinders. -/
def firstReturnWindowUnion : Set CAPProjectionPlane :=
  ⋃ word : CAPF0FirstReturnWord,
    firstReturnWindowCylinder word

/-- Every genuine first-return cylinder lies in the initial `F⁰` window. -/
theorem firstReturnWindowUnion_subset_f0 :
    firstReturnWindowUnion ⊆
      (capInternalWindows f0WindowClass :
        Set CAPProjectionPlane) := by
  intro point membership
  rw [firstReturnWindowUnion] at membership
  rcases Set.mem_iUnion.1 membership with ⟨word, hword⟩
  exact
    windowWordCylinder_subset_initial
      (firstReturnFiniteWord word) hword

/--
The exact non-return tail: points of the `F⁰` window not covered by any
finite genuine first-return cylinder.
-/
def firstReturnNonreturnTail : Set CAPProjectionPlane :=
  (capInternalWindows f0WindowClass :
    Set CAPProjectionPlane) \ firstReturnWindowUnion

/-- The finite-return part and non-return tail are exactly disjoint. -/
theorem firstReturnWindowUnion_disjoint_nonreturnTail :
    Disjoint firstReturnWindowUnion firstReturnNonreturnTail := by
  rw [firstReturnNonreturnTail]
  exact Set.disjoint_sdiff_right

/--
Exact first-return/non-return decomposition of the `F⁰` window.  Eliminating
the second summand is a separate recurrence statement about infinite
non-return addresses; it is not assumed here.
-/
theorem f0Window_eq_firstReturnUnion_union_nonreturnTail :
    (capInternalWindows f0WindowClass :
      Set CAPProjectionPlane) =
      firstReturnWindowUnion ∪ firstReturnNonreturnTail := by
  rw [firstReturnNonreturnTail]
  exact
    (Set.union_sdiff_cancel
      firstReturnWindowUnion_subset_f0).symm

end

end CAPFWindowFirstReturnWindowSeparation
end HatHull
end EEPRH
