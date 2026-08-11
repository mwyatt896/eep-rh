import EEPRH.HatHull.CAPControlPointSource
import EEPRH.HatHull.AffineRecipe

/-!
# What the 29-placement recipe determines about CAP displacements

The CAP control-point source gives four marked-corner offsets and their six
rotates.  The exact affine Hat recipe independently gives 29 placed
metatiles and four selected child families.  This file combines those two
finite sources without supplying any unprinted data.

The result is an exact, finite, typed table of **recipe displacement
candidates**.  Each candidate is obtained by:

1. selecting the child placement prescribed for a parent `H/T/P/F`;
2. transporting that child's published reference control-point offset by
   the exact affine placement; and
3. subtracting the transported control point of the first selected child of
   the same parent.

The subtraction makes the table independent of the arbitrary global
translation of the 29-placement patch.  It is enough to prove the child
typing, the 24-colour orientation bookkeeping, and exact rotation/inflation
covariance.

This is deliberately not identified with the Baake--Gähler--Sadun sets
`Dᵢⱼ`.  The published vector figure does identify the black marked corner
with the first vertex of each reference CAP boundary.  That observation does
*not*, however, identify the present affine placements with CAP placements:
the affine recipe is executed on the original straight `H/T/P/F` outlines,
whereas the CAP shape cochain replaces several of those sides by non-collinear
`A/B/X/F/L` edge paths.  In particular the source-visible CAP boundaries of
`H/P/F` have respectively `9/8/9` elementary segments, while the affine
outlines have `6/4/5` sides.

Consequently a promotion to `Dᵢⱼ` needs a CAP-specific execution of the
substitution (or the actual displacement table), an identification of the
new parent control point, and an orientation calibration.  The definitions
below expose the strongest table that follows from the authenticated affine
data and state the missing placement identification with proof-relevant
equalities rather than opaque proposition labels.
-/

namespace EEPRH
namespace HatHull
namespace CAPDisplacementDerivation

open MetaTile
open CAPReturnFourierModule
open CAPControlPointSource

noncomputable section

/-! ## Twenty-four oriented CAP colours -/

/-- Explicit source order on the four metatile types. -/
def metaTileCode : MetaTile → Fin 4
  | H => 0
  | T => 1
  | P => 2
  | F => 3

/--
The explicit `0,…,23` index of a CAP translational colour:

`6 * (H/T/P/F code) + orientation`.
-/
def orientedCAPClassIndex
    (colour : CAPOrientedMetaTile) : Fin 24 :=
  ⟨6 * (metaTileCode colour.1).1 + colour.2.1, by
    have hkind := (metaTileCode colour.1).2
    have horientation := colour.2.2
    omega⟩

/-- The explicit 24-colour index does not identify distinct colours. -/
theorem orientedCAPClassIndex_injective :
    Function.Injective orientedCAPClassIndex := by
  intro left right equality
  rcases left with ⟨leftKind, leftOrientation⟩
  rcases right with ⟨rightKind, rightOrientation⟩
  cases leftKind <;> cases rightKind <;>
    simp [orientedCAPClassIndex, metaTileCode] at equality ⊢ <;>
    omega

/-- Hence the explicit indexing is a bijection with `Fin 24`. -/
theorem orientedCAPClassIndex_bijective :
    Function.Bijective orientedCAPClassIndex := by
  refine ⟨orientedCAPClassIndex_injective, ?_⟩
  exact (Fintype.bijective_iff_injective_and_card
    orientedCAPClassIndex |>.2
      ⟨orientedCAPClassIndex_injective, by decide⟩).2

/-! ## Exact selected placements -/

/-- The official recipe indices selected for one new parent metatile. -/
def parentSelectionIndices : MetaTile → List ℕ
  | H => nextHIndices
  | T => nextTIndices
  | P => nextPIndices
  | F => nextFIndices

/-- Every selection has exactly the declared number of child slots. -/
theorem parentSelectionIndices_length (parent : MetaTile) :
    (parentSelectionIndices parent).length =
      (substitutionWord parent).length := by
  cases parent <;> decide

/-- The exact 29-placement affine patch, with failure kept in the definition. -/
def officialAffinePatch : List PlacedMeta :=
  (executeRecipeForward patchRecipe).getD []

/-- The authenticated affine patch really contains 29 placements. -/
theorem officialAffinePatch_length :
    officialAffinePatch.length = 29 := by
  decide

/-- The recipe index belonging to one typed parent/child slot. -/
def recipePlacementIndex
    (parent : MetaTile)
    (slot : ChildSlot parent) : ℕ :=
  (parentSelectionIndices parent).get
    (Fin.cast (parentSelectionIndices_length parent).symm slot)

/-- Every selected index lies in the authenticated 29-placement patch. -/
theorem recipePlacementIndex_lt
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    recipePlacementIndex parent slot <
      officialAffinePatch.length := by
  cases parent <;> fin_cases slot <;> decide

/-- Exact placed child selected by a typed substitution slot. -/
def recipePlacedChild
    (parent : MetaTile)
    (slot : ChildSlot parent) : PlacedMeta :=
  officialAffinePatch.get
    ⟨recipePlacementIndex parent slot,
      recipePlacementIndex_lt parent slot⟩

/--
The affine recipe selection has exactly the declared parent/child typing.
-/
theorem recipePlacedChild_kind
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    (recipePlacedChild parent slot).kind =
      childType parent slot := by
  cases parent <;> fin_cases slot <;> decide

/-! ## Orientation extracted from the exact affine placements -/

/-- First-column direction of an affine map. -/
def affineDirection (transform : ExactAffine) : ExactPoint :=
  ⟨transform.a, transform.d⟩

/-- The six exact unit directions in counterclockwise source order. -/
def orientationDirection : Fin 6 → ExactPoint
  | 0 => ⟨1, 0⟩
  | 1 => ⟨qroot (1 / 2) 0, qroot 0 (1 / 2)⟩
  | 2 => ⟨qroot (-1 / 2) 0, qroot 0 (1 / 2)⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨qroot (-1 / 2) 0, qroot 0 (-1 / 2)⟩
  | 5 => ⟨qroot (1 / 2) 0, qroot 0 (-1 / 2)⟩

/-- Decide which of the six exact CAP orientations a transform has. -/
def affineOrientation? (transform : ExactAffine) : Option (Fin 6) :=
  if affineDirection transform = orientationDirection 0 then some 0
  else if affineDirection transform = orientationDirection 1 then some 1
  else if affineDirection transform = orientationDirection 2 then some 2
  else if affineDirection transform = orientationDirection 3 then some 3
  else if affineDirection transform = orientationDirection 4 then some 4
  else if affineDirection transform = orientationDirection 5 then some 5
  else none

/--
Exact orientation returned by the finite classifier for a selected recipe
child.  The result stays optional: the affine recipe fixes the direction
exactly, while the source extraction does not yet authenticate which
reference ray BGS calls orientation zero.
-/
def recipeChildOrientation?
    (parent : MetaTile)
    (slot : ChildSlot parent) : Option (Fin 6) :=
  affineOrientation? (recipePlacedChild parent slot).transform

/-- The selected child together with its classified 24-colour CAP class. -/
def recipeChildColour?
    (parent : MetaTile)
    (slot : ChildSlot parent) : Option CAPOrientedMetaTile :=
  (recipeChildOrientation? parent slot).map
    (fun orientation =>
      ((recipePlacedChild parent slot).kind, orientation))

/-- Whenever the classifier returns a colour, its child type is exact. -/
theorem recipeChildColour?_kind
    (parent : MetaTile)
    (slot : ChildSlot parent)
    (colour : CAPOrientedMetaTile)
    (hcolour :
      recipeChildColour? parent slot = some colour) :
    colour.1 = childType parent slot := by
  unfold recipeChildColour? at hcolour
  cases horientation : recipeChildOrientation? parent slot with
  | none => simp [horientation] at hcolour
  | some orientation =>
      simp [horientation] at hcolour
      subst colour
      exact recipePlacedChild_kind parent slot

/-- The affine classifier is sound whenever it returns an orientation. -/
theorem affineOrientation?_sound
    (transform : ExactAffine)
    (orientation : Fin 6)
    (h :
      affineOrientation? transform = some orientation) :
    affineDirection transform =
      orientationDirection orientation := by
  unfold affineOrientation? at h
  split at h
  · simp_all
  split at h
  · simp_all
  split at h
  · simp_all
  split at h
  · simp_all
  split at h
  · simp_all
  split at h
  · simp_all
  · simp_all

/-- Soundness specialized to one recipe-selected child. -/
theorem recipeChildOrientation?_sound
    (parent : MetaTile)
    (slot : ChildSlot parent)
    (orientation : Fin 6)
    (h :
      recipeChildOrientation? parent slot =
        some orientation) :
    affineDirection
        (recipePlacedChild parent slot).transform =
      orientationDirection orientation :=
  affineOrientation?_sound _ _ h

/-! ## Transporting the published control-point offsets -/

/-- Embed one exact recipe scalar into the CAP physical coefficient field. -/
def root3ToCAPRoot3 (value : Root3) : CAPRoot3Scalar :=
  Hat.mk value 0

/-- Embed an exact recipe point into the CAP physical plane. -/
def exactPointToCAPPhysical
    (point : ExactPoint) : CAPPhysicalPoint :=
  ⟨root3ToCAPRoot3 point.x, root3ToCAPRoot3 point.y⟩

@[simp] theorem CAPPhysicalPoint.sub_x
    (left right : CAPPhysicalPoint) :
    (left - right).x = left.x - right.x :=
  rfl

@[simp] theorem CAPPhysicalPoint.sub_y
    (left right : CAPPhysicalPoint) :
    (left - right).y = left.y - right.y :=
  rfl

/-- Apply an exact affine recipe placement to a CAP physical point. -/
def applyRecipeAffine
    (transform : ExactAffine)
    (point : CAPPhysicalPoint) : CAPPhysicalPoint :=
  ⟨root3ToCAPRoot3 transform.a * point.x +
      root3ToCAPRoot3 transform.b * point.y +
      root3ToCAPRoot3 transform.c,
    root3ToCAPRoot3 transform.d * point.x +
      root3ToCAPRoot3 transform.e * point.y +
      root3ToCAPRoot3 transform.f⟩

/--
Transport the printed reference control-point offset by one exact recipe
placement.

This remains a candidate even after the marked corner is identified: the
placement transform was computed from the original straight metatile
outline, not from the shape-deformed CAP boundary path.
-/
def transportedReferenceControlPoint
    (placed : PlacedMeta) : CAPPhysicalPoint :=
  applyRecipeAffine placed.transform
    (referenceControlPoint placed.kind)

/-- Absolute candidate control point of a selected child in the recipe patch. -/
def recipeControlPointCandidate
    (parent : MetaTile)
    (slot : ChildSlot parent) : CAPPhysicalPoint :=
  transportedReferenceControlPoint
    (recipePlacedChild parent slot)

/-- Every source substitution word is nonempty, hence has a first slot. -/
def firstChildSlot (parent : MetaTile) : ChildSlot parent :=
  ⟨0, by cases parent <;> decide⟩

/--
Translation-independent candidate displacement, anchored at the first
selected child of the same parent.
-/
def recipeDisplacementCandidate
    (parent : MetaTile)
    (slot : ChildSlot parent) : CAPPhysicalPoint :=
  recipeControlPointCandidate parent slot -
    recipeControlPointCandidate parent (firstChildSlot parent)

/-- The first selected child is the exact zero displacement in every parent. -/
@[simp] theorem recipeDisplacementCandidate_first
    (parent : MetaTile) :
    recipeDisplacementCandidate parent (firstChildSlot parent) = 0 := by
  apply CAPPhysicalPoint.ext <;>
    simp [recipeDisplacementCandidate,
      CAPPhysicalPoint.sub_x, CAPPhysicalPoint.sub_y]

/-- A typed occurrence in the one-step recipe. -/
abbrev RecipeOccurrence :=
  Σ parent : MetaTile, ChildSlot parent

/-- There are exactly 22 typed child occurrences in one substitution step. -/
theorem card_recipeOccurrence :
    Fintype.card RecipeOccurrence = 22 := by
  decide

/-- The complete finite candidate displacement table. -/
def allRecipeDisplacementCandidates : List CAPPhysicalPoint :=
  (Fintype.elems : Finset RecipeOccurrence).toList.map
    (fun occurrence =>
      recipeDisplacementCandidate occurrence.1 occurrence.2)

/-- The derived candidate table has exactly one entry per typed occurrence. -/
theorem allRecipeDisplacementCandidates_length :
    allRecipeDisplacementCandidates.length = 22 := by
  rw [allRecipeDisplacementCandidates, List.length_map,
    Finset.length_toList]
  change Fintype.card RecipeOccurrence = 22
  exact card_recipeOccurrence

/-! ## Exact covariance laws -/

/-- Rotation of a CAP physical point is additive. -/
theorem capRotate60_sub
    (left right : CAPPhysicalPoint) :
    capRotate60 (left - right) =
      capRotate60 left - capRotate60 right := by
  apply CAPPhysicalPoint.ext <;>
    simp [capRotate60, CAPPhysicalPoint.sub_x,
      CAPPhysicalPoint.sub_y] <;>
    ring

/-- Inflation of a CAP physical point is additive. -/
theorem inflatePhysicalPoint_sub
    (left right : CAPPhysicalPoint) :
    inflatePhysicalPoint (left - right) =
      inflatePhysicalPoint left -
        inflatePhysicalPoint right := by
  apply CAPPhysicalPoint.ext <;>
    simp [inflatePhysicalPoint, CAPPhysicalPoint.sub_x,
      CAPPhysicalPoint.sub_y] <;>
    ring

/-- Sixty-degree rotation commutes with exact CAP inflation. -/
theorem capRotate60_inflate_commute
    (point : CAPPhysicalPoint) :
    capRotate60 (inflatePhysicalPoint point) =
      inflatePhysicalPoint (capRotate60 point) := by
  apply CAPPhysicalPoint.ext <;>
    simp [capRotate60, inflatePhysicalPoint] <;>
    ring

/--
The physical displacement attached to an oriented CAP index advances by the
same exact sixty-degree rotation as its class index.
-/
theorem orientedIndexDisplacement_succ
    (orientation : ℕ)
    (tile : MetaTile) :
    capCoefficientPoint
        (orientedControlIndex (orientation + 1) tile) -
      capCoefficientPoint 0 =
    capRotate60
      (capCoefficientPoint
          (orientedControlIndex orientation tile) -
        capCoefficientPoint 0) := by
  rw [orientedControlPoint_succ]
  apply CAPPhysicalPoint.ext <;>
    simp [capCoefficientPoint_zero, capRotate60,
      CAPPhysicalPoint.sub_x, CAPPhysicalPoint.sub_y]

/--
Inflating any exact recipe candidate preserves its displacement ledger
without introducing a new translation term.
-/
theorem recipeDisplacementCandidate_inflation_covariant
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    inflatePhysicalPoint
        (recipeDisplacementCandidate parent slot) =
      inflatePhysicalPoint
          (recipeControlPointCandidate parent slot) -
        inflatePhysicalPoint
          (recipeControlPointCandidate parent
            (firstChildSlot parent)) := by
  exact inflatePhysicalPoint_sub _ _

/-! ## The exact boundary of this derivation -/

/--
The elementary CAP edge types visible, in boundary order, in the BGS
reference-tile vector figure.

The entries use the paper's `A,B,X,F,L` order, represented by `0,…,4`.
Only the edge *types* are recorded here.  Their oriented CAP vectors and the
coarse-side grouping still have to be used to execute the CAP substitution.
-/
def capFigureBoundaryEdgeTypes : MetaTile → List AP.Edge
  | H => [0, 2, 2, 1, 2, 2, 1, 2, 2]
  | T => [0, 0, 1]
  | P => [4, 2, 2, 0, 4, 2, 2, 1]
  | F => [4, 2, 2, 4, 2, 3, 3, 2, 1]

/--
One oriented elementary CAP boundary segment.

The orientation exponent is relative to the paper's upward reference edge:
the actual edge vector is a quarter-turn of
`ξ^orientation * capShape edge`.
-/
abbrev CAPFigureBoundaryStep :=
  AP.Edge × Fin 6

/--
Exact orientation transcription of the source vector figure, starting at
the black marked corner and following its drawn boundary direction.

The list contains no measured floating-point coordinate: each direction is
one of the six exact powers of `ξ`.
-/
def capFigureBoundarySteps :
    MetaTile → List CAPFigureBoundaryStep
  | H =>
      [(0, 3), (2, 3), (2, 4),
        (1, 5), (2, 5), (2, 0),
        (1, 1), (2, 1), (2, 2)]
  | T => [(0, 5), (0, 1), (1, 3)]
  | P =>
      [(4, 4), (2, 4), (2, 5), (0, 5),
        (4, 1), (2, 1), (2, 2), (1, 2)]
  | F =>
      [(4, 4), (2, 4), (2, 5),
        (4, 5), (2, 5), (3, 0),
        (3, 1), (2, 2), (1, 2)]

/-- Forgetting directions recovers the exact color/type transcription. -/
theorem capFigureBoundarySteps_edgeTypes
    (tile : MetaTile) :
    (capFigureBoundarySteps tile).map Prod.fst =
      capFigureBoundaryEdgeTypes tile := by
  cases tile <;> decide

/-- Algebraic coefficient of one directed CAP boundary segment. -/
def capFigureBoundaryStepCoefficient
    (step : CAPFigureBoundaryStep) : CAPCoeff :=
  capXi ^ step.2.1 * capShape step.1

/-- Algebraic sum of all directed segments of one CAP boundary. -/
def capFigureBoundaryTotal
    (tile : MetaTile) : CAPCoeff :=
  ((capFigureBoundarySteps tile).map
    capFigureBoundaryStepCoefficient).sum

/--
Every exact CAP reference boundary closes.

The common physical quarter-turn does not affect this identity, so it is
enough to calculate in `ℤ[ξ,φ]`.
-/
theorem capFigureBoundaryTotal_zero
    (tile : MetaTile) :
    capFigureBoundaryTotal tile = 0 := by
  cases tile <;> decide

/--
The exact vertex reached after the first `index` elementary CAP boundary
steps.  Vertex zero is the black marked corner.  The terminal index is
included, so a boundary with `n` elementary segments has `n+1` vertices in
this based walk.
-/
def capFigureBoundaryVertex
    (tile : MetaTile)
    (index :
      Fin ((capFigureBoundarySteps tile).length + 1)) :
    CAPCoeff :=
  (((capFigureBoundarySteps tile).take index.1).map
    capFigureBoundaryStepCoefficient).sum

/-- The exact terminal index of the based CAP boundary walk. -/
def capFigureBoundaryTerminalIndex
    (tile : MetaTile) :
    Fin ((capFigureBoundarySteps tile).length + 1) :=
  ⟨(capFigureBoundarySteps tile).length, by omega⟩

/-- Every CAP boundary walk starts at its authenticated black corner. -/
@[simp] theorem capFigureBoundaryVertex_zero
    (tile : MetaTile) :
    capFigureBoundaryVertex tile 0 = 0 := by
  simp [capFigureBoundaryVertex]

/--
The terminal vertex of every exact CAP boundary walk returns to the black
corner.  This is the based-polyline form of `capFigureBoundaryTotal_zero`.
-/
theorem capFigureBoundaryVertex_terminal
    (tile : MetaTile) :
    capFigureBoundaryVertex tile
        (capFigureBoundaryTerminalIndex tile) =
      0 := by
  simpa [capFigureBoundaryVertex,
    capFigureBoundaryTerminalIndex,
    capFigureBoundaryTotal] using
      capFigureBoundaryTotal_zero tile

/-- Exact elementary-segment counts in the source-visible CAP boundaries. -/
theorem capFigureBoundaryEdgeTypes_length :
    (capFigureBoundaryEdgeTypes H).length = 9 ∧
      (capFigureBoundaryEdgeTypes T).length = 3 ∧
      (capFigureBoundaryEdgeTypes P).length = 8 ∧
      (capFigureBoundaryEdgeTypes F).length = 9 := by
  decide

/--
The CAP `H` boundary is not indexed by the six straight sides of the
original affine `H` outline.
-/
theorem cap_H_boundary_not_affine_side_indexed :
    (capFigureBoundaryEdgeTypes H).length ≠
      initialBoundarySize H := by
  decide

/--
The CAP `P` boundary is not indexed by the four straight sides of the
original affine `P` outline.
-/
theorem cap_P_boundary_not_affine_side_indexed :
    (capFigureBoundaryEdgeTypes P).length ≠
      initialBoundarySize P := by
  decide

/--
The CAP `F` boundary is not indexed by the five straight sides of the
original affine `F` outline.
-/
theorem cap_F_boundary_not_affine_side_indexed :
    (capFigureBoundaryEdgeTypes F).length ≠
      initialBoundarySize F := by
  decide

/-- The marked affine corner used by the visualizer is vertex zero. -/
def affineVertexZero (tile : MetaTile) :
    InitialBoundarySlot tile :=
  ⟨0, by cases tile <;> decide⟩

/--
The current authenticated source proves that vertex zero is geometrically
the origin.
-/
theorem initialOutline_vertex_zero
    (tile : MetaTile) :
    initialOutline tile (affineVertexZero tile) = 0 := by
  cases tile <;> decide

/--
Proof-relevant data needed to identify the affine candidates with control
points from an independently constructed CAP substitution patch.

The equality `childControlPoint_eq_candidate` is intentionally explicit:
it is precisely what cannot be inferred merely from the fact that both
reference pictures mark their first vertex.  Likewise, the orientation
agreement is an equality for every typed occurrence, not an uninhabited
`Prop` field.
-/
structure CAPPlacementIdentification where
  /-- Actual CAP control point of each selected child occurrence. -/
  childControlPoint :
    (parent : MetaTile) →
      ChildSlot parent → CAPPhysicalPoint
  /-- Actual CAP control point of the new parent supertile. -/
  parentControlPoint :
    MetaTile → CAPPhysicalPoint
  /-- A CAP-specific placement calculation agrees with the affine candidate. -/
  childControlPoint_eq_candidate :
    ∀ parent slot,
      childControlPoint parent slot =
        recipeControlPointCandidate parent slot
  /-- Actual orientation of every selected CAP child. -/
  childOrientation :
    (parent : MetaTile) → ChildSlot parent → Fin 6
  /-- The affine and CAP reference rays induce the same orientation label. -/
  childOrientation_eq_classifier :
    ∀ parent slot,
      recipeChildOrientation? parent slot =
        some (childOrientation parent slot)

/-- Parent-anchored displacement in an authenticated CAP placement. -/
def CAPPlacementIdentification.relativeDisplacement
    (identification : CAPPlacementIdentification)
    (parent : MetaTile)
    (slot : ChildSlot parent) : CAPPhysicalPoint :=
  identification.childControlPoint parent slot -
    identification.parentControlPoint parent

/--
The parent-specific offset between the current first-child normalization
and an authenticated CAP parent control point.
-/
def CAPPlacementIdentification.parentAnchorOffset
    (identification : CAPPlacementIdentification)
    (parent : MetaTile) : CAPPhysicalPoint :=
  recipeControlPointCandidate parent (firstChildSlot parent) -
    identification.parentControlPoint parent

/--
Once CAP child placements are authenticated, every true parent-anchored
displacement is the present candidate plus one parent-specific anchor
offset.  Thus subtracting the first child removes global translation but
does not by itself identify the parent control point.
-/
theorem CAPPlacementIdentification.relativeDisplacement_eq_candidate_add_offset
    (identification : CAPPlacementIdentification)
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    identification.relativeDisplacement parent slot =
      recipeDisplacementCandidate parent slot +
        identification.parentAnchorOffset parent := by
  apply CAPPhysicalPoint.ext <;>
    simp [CAPPlacementIdentification.relativeDisplacement,
      CAPPlacementIdentification.parentAnchorOffset,
      identification.childControlPoint_eq_candidate,
      recipeDisplacementCandidate,
      CAPPhysicalPoint.sub_x, CAPPhysicalPoint.sub_y]

/--
The current candidates become the true parent-relative displacements only
under the additional assertion that the first selected child control point
is the new parent control point.
-/
theorem CAPPlacementIdentification.relativeDisplacement_eq_candidate
    (identification : CAPPlacementIdentification)
    (parent : MetaTile)
    (slot : ChildSlot parent)
    (hanchor :
      recipeControlPointCandidate parent (firstChildSlot parent) =
        identification.parentControlPoint parent) :
    identification.relativeDisplacement parent slot =
      recipeDisplacementCandidate parent slot := by
  rw [
    identification.relativeDisplacement_eq_candidate_add_offset
      parent slot]
  apply CAPPhysicalPoint.ext <;>
    simp [CAPPlacementIdentification.parentAnchorOffset,
      hanchor]

end

end CAPDisplacementDerivation
end HatHull
end EEPRH
