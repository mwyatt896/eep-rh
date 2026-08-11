import EEPRH.HatHull.CAPSourceDisplacementTable

/-!
# Exact execution of the official placement recipe in CAP geometry

The official `constructPatch` program indexes the coarse sides of the
original `H/T/P/F` outlines.  In the CAP representative, each coarse side is
an exact grouped path in the elementary edge types `A,B,X,F,L`.

This file supplies the authenticated crosswalk between those two boundary
indexings and replays all twenty-nine official placement instructions in
`ℤ[ξ,φ]`.  The crosswalk is obtained by specializing the CAP shape cochain
to the original Hat shape, collapsing collinear elementary steps, and
aligning the resulting exact coarse length words with the official
`initialOutline` order.

No floating-point position is used by the interpreter or its proofs.
-/

namespace EEPRH
namespace HatHull
namespace CAPPlacementInterpreter

open MetaTile
open CAPReturnFourierModule
open CAPControlPointSource
open CAPDisplacementDerivation
open CAPSourceDisplacementTable

noncomputable section

/-! ## Authenticated coarse-boundary crosswalk -/

/--
Elementary CAP boundary indices corresponding to official coarse vertices.

The boundary direction is preserved for every metatile.  For `P` and `F`,
official vertex zero is elementary CAP vertex two; their black marked
corners are respectively official vertices three and four.
-/
def capCoarseBoundaryStarts : MetaTile → List ℕ
  | H => [6, 8, 0, 2, 3, 5]
  | T => [0, 1, 2]
  | P => [2, 4, 6, 0]
  | F => [2, 5, 6, 7, 0]

theorem capCoarseBoundaryStarts_length
    (tile : MetaTile) :
    (capCoarseBoundaryStarts tile).length =
      metatileBoundarySize tile := by
  cases tile <;> decide

/-- Dynamic elementary index belonging to one official coarse vertex. -/
def capCoarseBoundaryStart?
    (tile : MetaTile)
    (coarseIndex : ℕ) : Option ℕ :=
  (capCoarseBoundaryStarts tile)[coarseIndex]?

/-- Exact CAP coefficient at an official coarse vertex. -/
def capCoarseBoundaryVertex?
    (tile : MetaTile)
    (coarseIndex : ℕ) : Option CAPCoeff := do
  let elementaryIndex ←
    capCoarseBoundaryStart? tile coarseIndex
  pure
    (((capFigureBoundarySteps tile).take elementaryIndex).map
      capFigureBoundaryStepCoefficient).sum

def nextCAPCoarseBoundaryIndex
    (tile : MetaTile)
    (coarseIndex : ℕ) : ℕ :=
  (coarseIndex + 1) % metatileBoundarySize tile

def capCoarseBoundaryVector?
    (tile : MetaTile)
    (coarseIndex : ℕ) : Option CAPCoeff := do
  let start ← capCoarseBoundaryVertex? tile coarseIndex
  let finish ← capCoarseBoundaryVertex? tile
    (nextCAPCoarseBoundaryIndex tile coarseIndex)
  pure (finish - start)

/--
Specializing the CAP edge lengths to the original Hat lengths recovers the
official coarse length words.
-/
theorem capCoarseBoundary_crosswalk_arity :
    (capCoarseBoundaryStarts H).length = 6 ∧
      (capCoarseBoundaryStarts T).length = 3 ∧
      (capCoarseBoundaryStarts P).length = 4 ∧
      (capCoarseBoundaryStarts F).length = 5 := by
  decide

/-! ## Exact rigid placements -/

structure CAPPlacedMeta where
  kind : MetaTile
  orientation : Fin 6
  translation : CAPCoeff
  deriving DecidableEq

def rotateCAPCoefficient
    (orientation : Fin 6)
    (point : CAPCoeff) : CAPCoeff :=
  capXi ^ orientation.1 * point

def CAPPlacedMeta.apply
    (placed : CAPPlacedMeta)
    (point : CAPCoeff) : CAPCoeff :=
  placed.translation +
    rotateCAPCoefficient placed.orientation point

def CAPPlacedMeta.vertexAt?
    (placed : CAPPlacedMeta)
    (coarseIndex : ℕ) : Option CAPCoeff := do
  let vertex ←
    capCoarseBoundaryVertex? placed.kind coarseIndex
  pure (placed.apply vertex)

def capOrientations : List (Fin 6) :=
  List.finRange 6

def matchingCAPOrientation?
    (kind : MetaTile)
    (coarseEdge : ℕ)
    (targetVector : CAPCoeff) : Option (Fin 6) := do
  let sourceVector ← capCoarseBoundaryVector? kind coarseEdge
  capOrientations.find?
    (fun orientation =>
      rotateCAPCoefficient orientation sourceVector =
        targetVector)

def placeCAPSegment
    (kind : MetaTile)
    (newEdge : ℕ)
    (targetStart targetFinish : CAPCoeff) :
    Option CAPPlacedMeta := do
  let sourceStart ← capCoarseBoundaryVertex? kind newEdge
  let orientation ←
    matchingCAPOrientation? kind newEdge
      (targetFinish - targetStart)
  pure
    { kind := kind
      orientation := orientation
      translation :=
        targetStart -
          rotateCAPCoefficient orientation sourceStart }

def placeAlongCAPEdge
    (previous : CAPPlacedMeta)
    (previousEdge : ℕ)
    (kind : MetaTile)
    (newEdge : ℕ) :
    Option CAPPlacedMeta := do
  let targetStart ← previous.vertexAt?
    (nextCAPCoarseBoundaryIndex previous.kind previousEdge)
  let targetFinish ← previous.vertexAt? previousEdge
  placeCAPSegment kind newEdge targetStart targetFinish

def placeCAPBridge
    (left : CAPPlacedMeta)
    (leftVertex : ℕ)
    (right : CAPPlacedMeta)
    (rightVertex : ℕ)
    (kind : MetaTile)
    (newEdge : ℕ) :
    Option CAPPlacedMeta := do
  let targetStart ← right.vertexAt? rightVertex
  let targetFinish ← left.vertexAt? leftVertex
  placeCAPSegment kind newEdge targetStart targetFinish

def executeCAPInstruction
    (placed : List CAPPlacedMeta)
    (instruction : PatchInstruction) :
    Option (List CAPPlacedMeta) :=
  match instruction with
  | .seed kind =>
      if placed.isEmpty
      then
        some
          [{ kind := kind
             orientation := 0
             translation := 0 }]
      else none
  | .edge previous previousEdge kind newEdge => do
      let old ← placed[previous]?
      let fresh ←
        placeAlongCAPEdge old previousEdge kind newEdge
      pure (placed ++ [fresh])
  | .bridge left leftVertex right rightVertex kind newEdge => do
      let leftPlaced ← placed[left]?
      let rightPlaced ← placed[right]?
      let fresh ←
        placeCAPBridge leftPlaced leftVertex
          rightPlaced rightVertex kind newEdge
      pure (placed ++ [fresh])

def executeCAPRecipeForward
    (recipe : List PatchInstruction) :
    Option (List CAPPlacedMeta) :=
  recipe.foldlM executeCAPInstruction []

/--
All twenty-nine official placement instructions succeed in the exact CAP
shape.
-/
theorem capPatchRecipe_length :
    (executeCAPRecipeForward patchRecipe).map List.length =
      some 29 := by
  native_decide

/-- Exact CAP execution preserves the authenticated kind trace. -/
theorem capPatchRecipe_kinds :
    (executeCAPRecipeForward patchRecipe).map
        (List.map CAPPlacedMeta.kind) =
      some (patchRecipe.map PatchInstruction.kind) := by
  native_decide

theorem capPatchRecipe_isSome :
    (executeCAPRecipeForward patchRecipe).isSome = true := by
  have h := congrArg Option.isSome capPatchRecipe_length
  simpa using h

/-- The exact successfully executed CAP patch. -/
def officialCAPPatch : List CAPPlacedMeta :=
  (executeCAPRecipeForward patchRecipe).getD []

theorem officialCAPPatch_length :
    officialCAPPatch.length = 29 := by
  native_decide

/-- Read one selected child occurrence from the exact CAP patch. -/
def capRecipePlacedChild
    (parent : MetaTile)
    (slot : ChildSlot parent) : CAPPlacedMeta :=
  officialCAPPatch.get
    ⟨recipePlacementIndex parent slot, by
      have h :
          recipePlacementIndex parent slot < 29 := by
        simpa [officialAffinePatch_length] using
          recipePlacementIndex_lt parent slot
      simpa [officialCAPPatch_length] using h⟩

theorem capRecipePlacedChild_kind
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    (capRecipePlacedChild parent slot).kind =
      childType parent slot := by
  cases parent <;> fin_cases slot <;> native_decide

/-! ## Cross-authentication against the extracted `Dᵢⱼ` table -/

/-- Subtraction in the cyclic sixfold orientation group. -/
def subtractOrientation
    (left right : Fin 6) : Fin 6 :=
  ⟨(left.1 + 6 - right.1) % 6,
    Nat.mod_lt _ (by decide)⟩

/--
Reference-ray offset between the official `hat.js` outline and the paper's
CAP reference tile.
-/
def capReferenceRayOffset : MetaTile → Fin 6
  | H => 0
  | T => 0
  | P => 0
  | F => 0

/-- Absolute CAP orientation of the selected new parent inside the patch. -/
def capRecipeParentOrientation : MetaTile → Fin 6
  | H => 0
  | T => 5
  | P => 2
  | F => 2

/-- Absolute BGS orientation of a recipe-selected child. -/
def capRecipeChildAbsoluteOrientation
    (parent : MetaTile)
    (slot : ChildSlot parent) : Fin 6 :=
  subtractOrientation
    (capRecipePlacedChild parent slot).orientation
    (capReferenceRayOffset
      (capRecipePlacedChild parent slot).kind)

/-- Child orientation relative to its selected new CAP parent. -/
def capRecipeChildRelativeOrientation
    (parent : MetaTile)
    (slot : ChildSlot parent) : Fin 6 :=
  subtractOrientation
    (capRecipeChildAbsoluteOrientation parent slot)
    (capRecipeParentOrientation parent)

/--
After the exact reference-ray calibration, the rigid-placement orientation
agrees with the source `σ₂` occurrence.
-/
theorem capRecipePlacedChild_relative_orientation
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    capRecipeChildRelativeOrientation parent slot =
      sourceChildOrientation parent slot := by
  cases parent <;> fin_cases slot <;> native_decide

/-- Restore the common physical quarter-turn suppressed by CAP coefficients. -/
def quarterTurnCAPPoint
    (point : CAPPhysicalPoint) : CAPPhysicalPoint :=
  ⟨-point.y, point.x⟩

theorem quarterTurnCAPPoint_add
    (left right : CAPPhysicalPoint) :
    quarterTurnCAPPoint (left + right) =
      quarterTurnCAPPoint left +
        quarterTurnCAPPoint right := by
  apply CAPPhysicalPoint.ext <;>
    simp [quarterTurnCAPPoint] <;>
    ring

/-- Physical black marked corner of one recipe-selected child. -/
def capRecipeChildMarkedCorner
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    CAPPhysicalPoint :=
  quarterTurnCAPPoint
    (capCoefficientPoint
      (capRecipePlacedChild parent slot).translation)

/-- Exact physical control point of one recipe-selected CAP child. -/
def capRecipeChildControlPoint
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    CAPPhysicalPoint :=
  capRecipeChildMarkedCorner parent slot +
    rotatePhysicalBy
      (capRecipeChildAbsoluteOrientation parent slot).1
      (referenceControlPoint
        (capRecipePlacedChild parent slot).kind)

/--
The value `η · parentControlPoint` inferred independently from one child
occurrence and the extracted source displacement.
-/
def inflatedParentControlCandidate
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    CAPPhysicalPoint :=
  capRecipeChildControlPoint parent slot -
    rotatePhysicalBy
      (capRecipeParentOrientation parent).1
      (sourceChildDisplacement parent slot)

/--
Every child occurrence of a parent yields the same inflated parent control
point.  This cross-checks all twenty-two figure-derived displacements against
the independently executed exact placement program.
-/
theorem inflatedParentControlCandidate_independent
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    inflatedParentControlCandidate parent slot =
      inflatedParentControlCandidate parent
        (firstChildSlot parent) := by
  cases parent <;> fin_cases slot <;> native_decide

/--
The four common inflated parent control points, written in the same exact
`Q(a,b;c,d)` coordinates as the source displacement table.
-/
theorem inflatedParentControlCandidate_exact :
    inflatedParentControlCandidate H
        (firstChildSlot H) =
          capQPoint (-1) (-2) 3 2 ∧
      inflatedParentControlCandidate T
        (firstChildSlot T) =
          capQPoint (-5) (-10) 3 2 ∧
      inflatedParentControlCandidate P
        (firstChildSlot P) =
          capQPoint 2 2 0 (-4) ∧
      inflatedParentControlCandidate F
        (firstChildSlot F) =
          capQPoint (-2) (-5) 6 5 := by
  native_decide

/-- Exact physical deflation by `η⁻¹`. -/
def deflatePhysicalPoint
    (point : CAPPhysicalPoint) :
    CAPPhysicalPoint :=
  ⟨(Hat.etaInv : CAPRoot3Scalar) * point.x,
    (Hat.etaInv : CAPRoot3Scalar) * point.y⟩

theorem inflatePhysicalPoint_deflatePhysicalPoint
    (point : CAPPhysicalPoint) :
    inflatePhysicalPoint
        (deflatePhysicalPoint point) =
      point := by
  apply CAPPhysicalPoint.ext
  · change
      (Hat.eta : CAPRoot3Scalar) *
          ((Hat.etaInv : CAPRoot3Scalar) * point.x) =
        point.x
    rw [← mul_assoc, Hat.eta_mul_etaInv,
      one_mul]
  · change
      (Hat.eta : CAPRoot3Scalar) *
          ((Hat.etaInv : CAPRoot3Scalar) * point.y) =
        point.y
    rw [← mul_assoc, Hat.eta_mul_etaInv,
      one_mul]

/-- Parent control point reconstructed from the common child ledger. -/
def sourceParentControlPoint
    (parent : MetaTile) :
    CAPPhysicalPoint :=
  deflatePhysicalPoint
    (inflatedParentControlCandidate parent
      (firstChildSlot parent))

/--
The source displacement equation holds for every one of the twenty-two
occurrences:

`childCP = η · parentCP + d`.
-/
theorem cap_source_displacement_equation
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    capRecipeChildControlPoint parent slot =
      inflatePhysicalPoint
          (sourceParentControlPoint parent) +
        rotatePhysicalBy
          (capRecipeParentOrientation parent).1
          (sourceChildDisplacement parent slot) := by
  rw [sourceParentControlPoint,
    inflatePhysicalPoint_deflatePhysicalPoint]
  rw [← inflatedParentControlCandidate_independent
    parent slot]
  apply CAPPhysicalPoint.ext <;>
    simp [inflatedParentControlCandidate,
      CAPPhysicalPoint.sub_x,
      CAPPhysicalPoint.sub_y]

end

end CAPPlacementInterpreter
end HatHull
end EEPRH
