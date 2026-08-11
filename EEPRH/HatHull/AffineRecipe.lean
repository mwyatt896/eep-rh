import EEPRH.HatHull.AffineGeometry
import EEPRH.HatHull.MetatileRecipe

/-!
# Exact execution of the published 29-placement Hat recipe

`MetatileRecipe` verifies the finite indices and the selected substitution
inventories.  This file executes the corresponding edge-matching construction
over `ℚ(√3)`.

The output is a list of actual affine placements, not merely a word in
`H/T/P/F`.  The interpreter is partial by design: an invalid source placement
or boundary index returns `none`.  Lean evaluates the official recipe and
proves that it succeeds with exactly 29 placements and exactly the declared
metatile-kind trace.

This establishes exact metric execution of one published substitution patch.
It does not by itself prove polygon-interior disjointness, border forcing, or
spatial-complement recovery.
-/

namespace EEPRH
namespace HatHull

open MetaTile

/-- Read one initial metatile boundary vertex using a dynamic index. -/
def initialOutlineAt (kind : MetaTile) (index : ℕ) :
    Option ExactPoint :=
  if h : index < initialBoundarySize kind
  then some (initialOutline kind ⟨index, h⟩)
  else none

/-- Cyclic successor of a dynamic boundary index. -/
def nextInitialBoundaryIndex (kind : MetaTile) (index : ℕ) : ℕ :=
  (index + 1) % initialBoundarySize kind

/-- Complex-similarity map carrying `(0,0)` to `start` and `(1,0)` to `end`. -/
def segmentMap (start finish : ExactPoint) : ExactAffine :=
  let dx := finish.x - start.x
  let dy := finish.y - start.y
  ⟨dx, -dy, start.x, dy, dx, start.y⟩

/--
The exact similarity carrying an oriented source segment to an oriented
target segment.
-/
def matchTwo
    (sourceStart sourceFinish targetStart targetFinish : ExactPoint) :
    ExactAffine :=
  ExactAffine.compose
    (segmentMap targetStart targetFinish)
    (ExactAffine.inverse (segmentMap sourceStart sourceFinish))

/-- One source metatile together with its exact placement in the patch. -/
structure PlacedMeta where
  kind : MetaTile
  transform : ExactAffine
  deriving DecidableEq

/-- Read a placed metatile vertex in patch coordinates. -/
def PlacedMeta.vertexAt? (placed : PlacedMeta) (index : ℕ) :
    Option ExactPoint := do
  let vertex ← initialOutlineAt placed.kind index
  pure (ExactAffine.apply placed.transform vertex)

/-- Place a new metatile by reversing and matching one existing edge. -/
def placeAlongEdge
    (previous : PlacedMeta)
    (previousEdge : ℕ)
    (kind : MetaTile)
    (newEdge : ℕ) :
    Option PlacedMeta := do
  let targetStart ← previous.vertexAt?
    (nextInitialBoundaryIndex previous.kind previousEdge)
  let targetFinish ← previous.vertexAt? previousEdge
  let sourceStart ← initialOutlineAt kind newEdge
  let sourceFinish ← initialOutlineAt kind
    (nextInitialBoundaryIndex kind newEdge)
  pure ⟨kind,
    matchTwo sourceStart sourceFinish targetStart targetFinish⟩

/-- Place a new metatile using two previously placed target vertices. -/
def placeBridge
    (left : PlacedMeta)
    (leftVertex : ℕ)
    (right : PlacedMeta)
    (rightVertex : ℕ)
    (kind : MetaTile)
    (newEdge : ℕ) :
    Option PlacedMeta := do
  let targetStart ← right.vertexAt? rightVertex
  let targetFinish ← left.vertexAt? leftVertex
  let sourceStart ← initialOutlineAt kind newEdge
  let sourceFinish ← initialOutlineAt kind
    (nextInitialBoundaryIndex kind newEdge)
  pure ⟨kind,
    matchTwo sourceStart sourceFinish targetStart targetFinish⟩

/-- Execute one instruction against the already placed prefix. -/
def executeInstruction
    (placed : List PlacedMeta)
    (instruction : PatchInstruction) :
    Option (List PlacedMeta) :=
  match instruction with
  | .seed kind =>
      if placed.isEmpty
      then some [⟨kind, ExactAffine.identity⟩]
      else none
  | .edge previous previousEdge kind newEdge => do
      let old ← placed[previous]?
      let fresh ← placeAlongEdge old previousEdge kind newEdge
      pure (placed ++ [fresh])
  | .bridge left leftVertex right rightVertex kind newEdge => do
      let leftPlaced ← placed[left]?
      let rightPlaced ← placed[right]?
      let fresh ← placeBridge leftPlaced leftVertex rightPlaced rightVertex
        kind newEdge
      pure (placed ++ [fresh])

/--
Forward-recursive executor.  This form follows the chronological order of the
official list.
-/
def executeRecipeForward
    (recipe : List PatchInstruction) :
    Option (List PlacedMeta) :=
  recipe.foldlM executeInstruction []

/-- The official exact affine recipe succeeds and has 29 placements. -/
theorem affinePatchRecipe_length :
    (executeRecipeForward patchRecipe).map List.length =
      some 29 := by
  decide

/-- The metric executor preserves the exact declared metatile-kind trace. -/
theorem affinePatchRecipe_kinds :
    (executeRecipeForward patchRecipe).map
        (List.map PlacedMeta.kind) =
      some (patchRecipe.map PatchInstruction.kind) := by
  decide

/-- In particular, the exact affine recipe is not a failed partial program. -/
theorem affinePatchRecipe_isSome :
    (executeRecipeForward patchRecipe).isSome = true := by
  have h := congrArg Option.isSome affinePatchRecipe_length
  simpa using h

end HatHull
end EEPRH
