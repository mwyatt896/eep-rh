import EEPRH.HatHull.HierarchyRecovery
import EEPRH.HatHull.Geometry

/-!
# The official finite metatile gluing recipe

The Hat visualizer/paper constructs one 29-metatile patch by repeatedly
matching a new metatile edge to an already placed edge (or to two previously
placed vertices).  Four selected subfamilies become the next `H/T/P/F`
metatiles.

This file records that recipe as finite source data and verifies:

* every referenced placement occurs earlier in the recipe;
* every referenced polygon edge/vertex index is in range; and
* the four selections reproduce the exact substitution words used by the
  hierarchy tower.

The theorem is combinatorial legality of the construction recipe.  Metric
non-overlap and border forcing belong to the later affine/collared-hull
layer.
-/

namespace EEPRH
namespace HatHull

open MetaTile

/-- Number of boundary vertices of the four source metatile outlines. -/
def metatileBoundarySize : MetaTile → ℕ
  | H => 6
  | T => 3
  | P => 4
  | F => 5

/-- One raw instruction in the official 29-placement patch recipe. -/
inductive PatchInstruction where
  | seed (kind : MetaTile)
  | edge
      (previous previousEdge : ℕ)
      (kind : MetaTile)
      (newEdge : ℕ)
  | bridge
      (left leftVertex right rightVertex : ℕ)
      (kind : MetaTile)
      (newEdge : ℕ)
  deriving DecidableEq, Repr

/-- Metatile kind placed by one recipe instruction. -/
def PatchInstruction.kind : PatchInstruction → MetaTile
  | .seed kind => kind
  | .edge _ _ kind _ => kind
  | .bridge _ _ _ _ kind _ => kind

/-- Literal `constructPatch` recipe from the published Hat visualizer. -/
def patchRecipe : List PatchInstruction :=
  [ .seed H,
    .edge 0 0 P 2,
    .edge 1 0 H 2,
    .edge 2 0 P 2,
    .edge 3 0 H 2,
    .edge 4 4 P 2,
    .edge 0 4 F 3,
    .edge 2 4 F 3,
    .bridge 4 1 3 2 F 0,
    .edge 8 3 H 0,
    .edge 9 2 P 0,
    .edge 10 2 H 0,
    .edge 11 4 P 2,
    .edge 12 0 H 2,
    .edge 13 0 F 3,
    .edge 14 2 F 1,
    .edge 15 3 H 4,
    .edge 8 2 F 1,
    .edge 17 3 H 0,
    .edge 18 2 P 0,
    .edge 19 2 H 2,
    .edge 20 4 F 3,
    .edge 20 0 P 2,
    .edge 22 0 H 2,
    .edge 23 4 F 3,
    .edge 23 0 F 3,
    .edge 16 0 P 2,
    .bridge 9 4 0 2 T 2,
    .edge 4 0 F 3 ]

theorem patchRecipe_length :
    patchRecipe.length = 29 := by
  decide

/-- Kind of an already listed placement, if the index is valid. -/
def recipeKindAt (index : ℕ) : Option MetaTile :=
  (patchRecipe[index]?).map PatchInstruction.kind

/-- An edge/vertex index is valid for the referenced metatile kind. -/
def RecipeIndexValid (placement boundaryIndex : ℕ) : Prop :=
  ∃ kind : MetaTile,
    recipeKindAt placement = some kind ∧
      boundaryIndex < metatileBoundarySize kind

instance recipeIndexValidDecidable
    (placement boundaryIndex : ℕ) :
    Decidable (RecipeIndexValid placement boundaryIndex) := by
  unfold RecipeIndexValid
  infer_instance

/-- One instruction only uses earlier, valid placement data. -/
def InstructionWellFormed
    (current : ℕ) :
    PatchInstruction → Prop
  | .seed _ => current = 0
  | .edge previous previousEdge kind newEdge =>
      previous < current ∧
        RecipeIndexValid previous previousEdge ∧
        newEdge < metatileBoundarySize kind
  | .bridge left leftVertex right rightVertex kind newEdge =>
      left < current ∧ right < current ∧
        RecipeIndexValid left leftVertex ∧
        RecipeIndexValid right rightVertex ∧
        newEdge < metatileBoundarySize kind

instance instructionWellFormedDecidable
    (current : ℕ)
    (instruction : PatchInstruction) :
    Decidable (InstructionWellFormed current instruction) := by
  cases instruction <;>
    unfold InstructionWellFormed <;>
    infer_instance

/-- Every instruction in the official patch recipe is well formed. -/
theorem patchRecipe_wellFormed :
    ∀ index : Fin patchRecipe.length,
      InstructionWellFormed index.1 (patchRecipe.get index) := by
  decide

/-- Placement indices selected to form the next `H` metatile. -/
def nextHIndices : List ℕ :=
  [0, 9, 16, 27, 26, 6, 1, 8, 10, 15]

/-- Placement indices selected to form the next `T` metatile. -/
def nextTIndices : List ℕ :=
  [11]

/-- Placement indices selected to form the next `P` metatile. -/
def nextPIndices : List ℕ :=
  [7, 2, 3, 4, 28]

/-- Placement indices selected to form the next `F` metatile. -/
def nextFIndices : List ℕ :=
  [21, 20, 22, 23, 24, 25]

/-- Read the metatile kinds at a list of recipe indices. -/
def selectedKinds (indices : List ℕ) : List MetaTile :=
  indices.filterMap recipeKindAt

/-- The `H` selection is exactly the declared `H` substitution word. -/
theorem nextH_selectedKinds :
    selectedKinds nextHIndices = substitutionWord H := by
  decide

/-- The `T` selection is exactly the declared `T` substitution word. -/
theorem nextT_selectedKinds :
    selectedKinds nextTIndices = substitutionWord T := by
  decide

/-- The `P` selection is exactly the declared `P` substitution word. -/
theorem nextP_selectedKinds :
    selectedKinds nextPIndices = substitutionWord P := by
  decide

/-- The `F` selection is exactly the declared `F` substitution word. -/
theorem nextF_selectedKinds :
    selectedKinds nextFIndices = substitutionWord F := by
  decide

/-- All four source selections agree with the hierarchy substitution. -/
theorem recipe_realizes_substitution :
    (selectedKinds nextHIndices,
      selectedKinds nextTIndices,
      selectedKinds nextPIndices,
      selectedKinds nextFIndices) =
      (substitutionWord H,
        substitutionWord T,
        substitutionWord P,
        substitutionWord F) := by
  rw [nextH_selectedKinds, nextT_selectedKinds,
    nextP_selectedKinds, nextF_selectedKinds]

end HatHull
end EEPRH
