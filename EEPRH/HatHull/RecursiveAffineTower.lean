import EEPRH.HatHull.AffineRecipe

/-!
# Recursive exact affine Hat metatiles

The one-step recipe in `AffineRecipe` reads the initial H/T/P/F outlines.
This file generalizes the same interpreter to a dynamically supplied affine
metatile family and ports `constructMetatiles` from the published Hat
visualizer.  Consequently `affineFamilyAtLevel n` is an exact, partial
interpreter for every requested finite substitution level over `ℚ(√3)`.

The use of `Option` is important: parallel source lines, an invalid dynamic
boundary index, or a failed placement is represented as failure rather than
silently divided by zero.
-/

namespace EEPRH
namespace HatHull

open MetaTile

/-- One affine metatile at a particular substitution level. -/
structure AffineMetatile where
  outline : List ExactPoint
  children : List PlacedMeta
  deriving DecidableEq

/-- The four affine metatiles at one common substitution level. -/
structure AffineFamily where
  h : AffineMetatile
  t : AffineMetatile
  p : AffineMetatile
  f : AffineMetatile
  deriving DecidableEq

/-- Select one member of an affine H/T/P/F family. -/
def AffineFamily.get (family : AffineFamily) : MetaTile → AffineMetatile
  | H => family.h
  | T => family.t
  | P => family.p
  | F => family.f

/-- Dynamic boundary lookup. -/
def AffineFamily.outlineAt?
    (family : AffineFamily)
    (kind : MetaTile)
    (index : ℕ) :
    Option ExactPoint :=
  (family.get kind).outline[index]?

/-- A placed dynamic boundary vertex in patch coordinates. -/
def placedFamilyVertexAt?
    (family : AffineFamily)
    (placed : PlacedMeta)
    (index : ℕ) :
    Option ExactPoint := do
  let vertex ← family.outlineAt? placed.kind index
  pure (ExactAffine.apply placed.transform vertex)

/-- Cyclic successor for a nonempty dynamic boundary. -/
def dynamicNextIndex
    (family : AffineFamily)
    (kind : MetaTile)
    (index : ℕ) :
    Option ℕ :=
  let size := (family.get kind).outline.length
  if size = 0 then none else some ((index + 1) % size)

/-- Place one dynamic metatile along an existing dynamic edge. -/
def placeDynamicAlongEdge
    (family : AffineFamily)
    (previous : PlacedMeta)
    (previousEdge : ℕ)
    (kind : MetaTile)
    (newEdge : ℕ) :
    Option PlacedMeta := do
  let previousNext ← dynamicNextIndex family previous.kind previousEdge
  let targetStart ← placedFamilyVertexAt? family previous previousNext
  let targetFinish ← placedFamilyVertexAt? family previous previousEdge
  let newNext ← dynamicNextIndex family kind newEdge
  let sourceStart ← family.outlineAt? kind newEdge
  let sourceFinish ← family.outlineAt? kind newNext
  pure ⟨kind,
    matchTwo sourceStart sourceFinish targetStart targetFinish⟩

/-- Place a dynamic metatile between two existing dynamic vertices. -/
def placeDynamicBridge
    (family : AffineFamily)
    (left : PlacedMeta)
    (leftVertex : ℕ)
    (right : PlacedMeta)
    (rightVertex : ℕ)
    (kind : MetaTile)
    (newEdge : ℕ) :
    Option PlacedMeta := do
  let targetStart ← placedFamilyVertexAt? family right rightVertex
  let targetFinish ← placedFamilyVertexAt? family left leftVertex
  let newNext ← dynamicNextIndex family kind newEdge
  let sourceStart ← family.outlineAt? kind newEdge
  let sourceFinish ← family.outlineAt? kind newNext
  pure ⟨kind,
    matchTwo sourceStart sourceFinish targetStart targetFinish⟩

/-- Execute one official instruction against a dynamic affine family. -/
def executeDynamicInstruction
    (family : AffineFamily)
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
      let fresh ←
        placeDynamicAlongEdge family old previousEdge kind newEdge
      pure (placed ++ [fresh])
  | .bridge left leftVertex right rightVertex kind newEdge => do
      let leftPlaced ← placed[left]?
      let rightPlaced ← placed[right]?
      let fresh ←
        placeDynamicBridge family leftPlaced leftVertex
          rightPlaced rightVertex kind newEdge
      pure (placed ++ [fresh])

/-- Execute the 29-placement recipe using a dynamic affine family. -/
def executeDynamicRecipe
    (family : AffineFamily) :
    Option (List PlacedMeta) :=
  patchRecipe.foldlM (executeDynamicInstruction family) []

/-- Initial family, including the exact physical Hat-leaf placements. -/
def initialAffineFamily : AffineFamily :=
  let make (kind : MetaTile) : AffineMetatile :=
    ⟨List.ofFn (initialOutline kind),
      List.ofFn (fun slot : InitialLeafSlot kind =>
        ⟨kind, initialLeafTransform kind slot⟩)⟩
  ⟨make H, make T, make P, make F⟩

/-- Read one child vertex from a completed dynamic patch. -/
def dynamicPatchVertexAt?
    (family : AffineFamily)
    (patch : List PlacedMeta)
    (child vertex : ℕ) :
    Option ExactPoint := do
  let placed ← patch[child]?
  placedFamilyVertexAt? family placed vertex

/-- Exact intersection of two nonparallel affine lines. -/
def exactLineIntersection
    (p₁ q₁ p₂ q₂ : ExactPoint) :
    Option ExactPoint :=
  let denominator :=
    (q₂.y - p₂.y) * (q₁.x - p₁.x) -
      (q₂.x - p₂.x) * (q₁.y - p₁.y)
  if h : denominator = 0 then none
  else
    let parameter :=
      ((q₂.x - p₂.x) * (p₁.y - p₂.y) -
        (q₂.y - p₂.y) * (p₁.x - p₂.x)) / denominator
    some
      ⟨p₁.x + parameter * (q₁.x - p₁.x),
        p₁.y + parameter * (q₁.y - p₁.y)⟩

/-- Sum a finite exact point list. -/
def sumExactPoints : List ExactPoint → ExactPoint
  | [] => 0
  | point :: rest => point + sumExactPoints rest

/-- Translate an affine placement by a fixed displacement. -/
def translatePlacement
    (shift : ExactPoint)
    (placed : PlacedMeta) :
    PlacedMeta :=
  ⟨placed.kind,
    ExactAffine.compose
      (ExactAffine.translation shift.x shift.y)
      placed.transform⟩

/-- Recenter one nonempty metatile at the arithmetic mean of its outline. -/
def recenterMetatile
    (outline : List ExactPoint)
    (children : List PlacedMeta) :
    Option AffineMetatile :=
  if h : outline.length = 0 then none
  else
    let count : Root3 := (outline.length : ℕ)
    let total := sumExactPoints outline
    let center : ExactPoint := ⟨total.x / count, total.y / count⟩
    let shift := -center
    some
      ⟨outline.map (fun point => point + shift),
        children.map (translatePlacement shift)⟩

/-- Select patch placements by their official child-index list. -/
def selectPlacements
    (patch : List PlacedMeta)
    (indices : List ℕ) :
    Option (List PlacedMeta) :=
  indices.mapM fun index => patch[index]?

/--
Construct the next H/T/P/F family from one successfully placed patch.
This is the exact `constructMetatiles` formula.
-/
def constructNextAffineFamily
    (family : AffineFamily) :
    Option AffineFamily := do
  let patch ← executeDynamicRecipe family
  let bps1 ← dynamicPatchVertexAt? family patch 8 2
  let bps2 ← dynamicPatchVertexAt? family patch 21 2
  let rbps :=
    ExactAffine.apply
      (ExactAffine.about bps1 ExactAffine.rotateNeg120) bps2
  let p72 ← dynamicPatchVertexAt? family patch 7 2
  let p252 ← dynamicPatchVertexAt? family patch 25 2
  let p62 ← dynamicPatchVertexAt? family patch 6 2
  let llc ← exactLineIntersection bps1 rbps p62 p72
  let w0 := p62 - llc
  let w1 := ExactAffine.apply ExactAffine.rotateNeg60 w0
  let p142 ← dynamicPatchVertexAt? family patch 14 2
  let w2 := ExactAffine.apply ExactAffine.rotateNeg60 w1
  let hOutline :=
    [llc, bps1, bps1 + w1, p142, p142 - w2, p62]
  let hChildren ← selectPlacements patch nextHIndices
  let nextH ← recenterMetatile hOutline hChildren

  let pOutline := [p72, p72 + (bps1 - llc), bps1, llc]
  let pChildren ← selectPlacements patch nextPIndices
  let nextP ← recenterMetatile pOutline pChildren

  let p242 ← dynamicPatchVertexAt? family patch 24 2
  let p250 ← dynamicPatchVertexAt? family patch 25 0
  let fOutline :=
    [bps2, p242, p250, p252, p252 + (llc - bps1)]
  let fChildren ← selectPlacements patch nextFIndices
  let nextF ← recenterMetatile fOutline fChildren

  let aaa := bps1 + w1
  let bbb := bps1 + ((p142 - w2) - p62)
  let ccc :=
    ExactAffine.apply
      (ExactAffine.about bbb ExactAffine.rotateNeg60) aaa
  let tOutline := [bbb, ccc, aaa]
  let tChildren ← selectPlacements patch nextTIndices
  let nextT ← recenterMetatile tOutline tChildren

  pure ⟨nextH, nextT, nextP, nextF⟩

/--
Exact recursive interpreter for the affine family at every requested finite
level.  Failure remains visible in the result.
-/
def affineFamilyAtLevel : ℕ → Option AffineFamily
  | 0 => some initialAffineFamily
  | level + 1 => do
      let previous ← affineFamilyAtLevel level
      constructNextAffineFamily previous

end HatHull
end EEPRH
