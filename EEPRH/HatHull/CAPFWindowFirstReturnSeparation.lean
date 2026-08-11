import EEPRH.HatHull.CAPFWindowFirstReturn
import EEPRH.HatHull.CAPWindowPrimitivity

/-!
# Reducing first-return separation to a finite sibling condition

The genuine `F⁰` first-return language is countably infinite.  Its open-set
condition should therefore not be checked word by word.  This file reduces
the infinite condition to one finite geometric statement: distinct incoming
edge images of the sharp Bellman upper regions have disjoint interiors.

The reduction is purely symbolic.  It does not assert that the finite sibling
condition already holds; that is the exact algebraic contact computation
which remains to be discharged.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowFirstReturnSeparation

open Set
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPWindowPrimitivity
open CAPFWindowTriangleVertices
open CAPFWindowTriangleUpperBound
open CAPFWindowFirstReturn

noncomputable section

/--
Triangle cylinder carried by an arbitrary first-passage word.
-/
def firstPassageTriangle
    {depth : ℕ}
    {initial : CAPWindowClass}
    (word : CAPF0FirstPassageWord depth initial) :
    Set CAPProjectionPlane :=
  windowWordAffine word.toFiniteWord ''
    convexHull ℝ f0SourceTriangle

@[simp] theorem firstPassageTriangle_finish
    {initial : CAPWindowClass}
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = initial)
    (source_eq : edgeSource edge = f0WindowClass) :
    firstPassageTriangle
        (.finish edge target_eq source_eq) =
      edgeAffine edge ''
        convexHull ℝ f0SourceTriangle :=
  rfl

@[simp] theorem firstPassageTriangle_step
    {depth : ℕ}
    {initial next : CAPWindowClass}
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = initial)
    (source_eq : edgeSource edge = next)
    (next_ne_f0 : next ≠ f0WindowClass)
    (tail : CAPF0FirstPassageWord depth next) :
    firstPassageTriangle
        (.step edge target_eq source_eq next_ne_f0 tail) =
      edgeAffine edge '' firstPassageTriangle tail := by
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

/--
Every first-passage triangle lies in the Bellman upper region of its initial
component.
-/
theorem firstPassageTriangle_subset_upperRegion
    {depth : ℕ}
    {initial : CAPWindowClass}
    (word : CAPF0FirstPassageWord depth initial) :
    firstPassageTriangle word ⊆
      f0TriangleComponentUpperRegion initial := by
  rintro point ⟨sourcePoint, sourceMembership, rfl⟩
  apply
    windowWordAffine_mem_f0TriangleComponentUpperRegion
      word.toFiniteWord sourcePoint
  rw [f0TriangleComponentUpperRegion_F0_eq_convexHull]
  exact sourceMembership

/--
Finite sibling open-set condition for the twenty-four-state upper-region
system.

Unlike `FirstReturnInteriorSeparation`, this quantifies only over pairs of
incoming source-table edges.  The edge carrier is finite.
-/
def UpperRegionSiblingInteriorSeparation : Prop :=
  ∀ (target : CAPWindowClass)
    (left right : IncomingEdge target),
    left ≠ right →
      Disjoint
        (interior
          (edgeAffine left.1 ''
            f0TriangleComponentUpperRegion
              (edgeSource left.1)))
        (interior
          (edgeAffine right.1 ''
            f0TriangleComponentUpperRegion
              (edgeSource right.1)))

/-- Interior of a passage step is the affine image of the tail interior. -/
theorem interior_firstPassageTriangle_step
    {depth : ℕ}
    {initial next : CAPWindowClass}
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = initial)
    (source_eq : edgeSource edge = next)
    (next_ne_f0 : next ≠ f0WindowClass)
    (tail : CAPF0FirstPassageWord depth next) :
    interior
        (firstPassageTriangle
          (.step edge target_eq source_eq next_ne_f0 tail)) =
      edgeAffine edge ''
        interior (firstPassageTriangle tail) := by
  rw [firstPassageTriangle_step]
  exact ((isHomeomorph_edgeAffine edge).image_interior _).symm

/--
Different incoming edges separate the interiors of all subordinate bodies
contained in their Bellman upper regions.
-/
theorem disjoint_edgeAffine_images_of_edge_ne
    (hsibling : UpperRegionSiblingInteriorSeparation)
    {initial : CAPWindowClass}
    (leftEdge rightEdge : CAPWindowEdge)
    (leftTarget : edgeTarget leftEdge = initial)
    (rightTarget : edgeTarget rightEdge = initial)
    (leftBody rightBody : Set CAPProjectionPlane)
    (leftSubset :
      leftBody ⊆
        f0TriangleComponentUpperRegion (edgeSource leftEdge))
    (rightSubset :
      rightBody ⊆
        f0TriangleComponentUpperRegion (edgeSource rightEdge))
    (hedge : leftEdge ≠ rightEdge) :
    Disjoint
      (interior
        (edgeAffine leftEdge ''
          leftBody))
      (interior
        (edgeAffine rightEdge ''
          rightBody)) := by
  let leftIncoming : IncomingEdge initial :=
    ⟨leftEdge, leftTarget⟩
  let rightIncoming : IncomingEdge initial :=
    ⟨rightEdge, rightTarget⟩
  have hincoming : leftIncoming ≠ rightIncoming := by
    intro equality
    exact hedge (congrArg Subtype.val equality)
  apply
    (hsibling initial leftIncoming rightIncoming
      hincoming).mono
  · apply interior_mono
    apply Set.image_mono
    simpa [leftIncoming] using leftSubset
  · apply interior_mono
    apply Set.image_mono
    simpa [rightIncoming] using rightSubset

/-- First-passage words of arbitrary positive depth from one component. -/
abbrev AnyFirstPassage (initial : CAPWindowClass) :=
  Σ depth : ℕ, CAPF0FirstPassageWord depth initial

/-- Triangle cylinder of an arbitrary-depth first-passage word. -/
def anyFirstPassageTriangle
    {initial : CAPWindowClass}
    (word : AnyFirstPassage initial) :
    Set CAPProjectionPlane :=
  firstPassageTriangle word.2

/--
The finite sibling condition implies pairwise interior separation for the
entire countable first-passage language.
-/
theorem anyFirstPassageInteriorSeparation
    (hsibling : UpperRegionSiblingInteriorSeparation)
    {initial : CAPWindowClass}
    (left : AnyFirstPassage initial) :
    ∀ right : AnyFirstPassage initial,
      left = right ∨
        Disjoint
          (interior (anyFirstPassageTriangle left))
          (interior (anyFirstPassageTriangle right)) := by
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
              disjoint_edgeAffine_images_of_edge_ne
                hsibling leftEdge rightEdge
                leftTarget rightTarget
                (convexHull ℝ f0SourceTriangle)
                (convexHull ℝ f0SourceTriangle)
                (by
                  simpa [leftSource,
                    f0TriangleComponentUpperRegion_F0_eq_convexHull])
                (by
                  simpa [rightSource,
                    f0TriangleComponentUpperRegion_F0_eq_convexHull])
                hedge
            simpa [anyFirstPassageTriangle,
              firstPassageTriangle_finish] using hseparated
      | step rightEdge rightTarget rightSource
          rightNextNe rightTail =>
          by_cases hedge : leftEdge = rightEdge
          · subst rightEdge
            exfalso
            apply rightNextNe
            exact rightSource.symm.trans leftSource
          · right
            have hseparated :=
              disjoint_edgeAffine_images_of_edge_ne
                hsibling leftEdge rightEdge
                leftTarget rightTarget
                (convexHull ℝ f0SourceTriangle)
                (firstPassageTriangle rightTail)
                (by
                  simpa [leftSource,
                    f0TriangleComponentUpperRegion_F0_eq_convexHull])
                (by
                  simpa [rightSource] using
                    firstPassageTriangle_subset_upperRegion rightTail)
                hedge
            simpa [anyFirstPassageTriangle,
              firstPassageTriangle_finish,
              firstPassageTriangle_step] using hseparated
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
              disjoint_edgeAffine_images_of_edge_ne
                hsibling leftEdge rightEdge
                leftTarget rightTarget
                (firstPassageTriangle leftTail)
                (convexHull ℝ f0SourceTriangle)
                (by
                  simpa [leftSource] using
                    firstPassageTriangle_subset_upperRegion leftTail)
                (by
                  simpa [rightSource,
                    f0TriangleComponentUpperRegion_F0_eq_convexHull])
                hedge
            simpa [anyFirstPassageTriangle,
              firstPassageTriangle_finish,
              firstPassageTriangle_step] using hseparated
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
              rw [anyFirstPassageTriangle,
                anyFirstPassageTriangle,
                interior_firstPassageTriangle_step,
                interior_firstPassageTriangle_step]
              exact
                disjoint_image_of_injective
                  (isHomeomorph_edgeAffine leftEdge).injective
                  htail
          · right
            have hseparated :=
              disjoint_edgeAffine_images_of_edge_ne
                hsibling leftEdge rightEdge
                leftTarget rightTarget
                (firstPassageTriangle leftTail)
                (firstPassageTriangle rightTail)
                (by
                  simpa [leftSource] using
                    firstPassageTriangle_subset_upperRegion leftTail)
                (by
                  simpa [rightSource] using
                    firstPassageTriangle_subset_upperRegion rightTail)
                hedge
            simpa [anyFirstPassageTriangle,
              firstPassageTriangle_step] using hseparated

/-- The finite sibling condition implies the infinite first-return condition. -/
theorem firstReturnInteriorSeparation_of_upperRegionSibling
    (hsibling : UpperRegionSiblingInteriorSeparation) :
    FirstReturnInteriorSeparation := by
  intro left right hne
  rcases
      anyFirstPassageInteriorSeparation hsibling
        left right with
    hequal | hdisjoint
  · exact False.elim (hne hequal)
  · simpa [firstReturnTriangle,
      firstReturnFiniteWord,
      firstReturnAffine,
      anyFirstPassageTriangle,
      firstPassageTriangle] using hdisjoint

end
end CAPFWindowFirstReturnSeparation
end HatHull
end EEPRH
