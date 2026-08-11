import EEPRH.HatHull.HierarchyRecovery
import EEPRH.HatHull.Geometry
import EEPRH.HatHull.AffineGeometry
import EEPRH.HatHull.AffineRecipe
import EEPRH.HatHull.MetatileRecipe
import EEPRH.HatHull.SpatialRecovery

/-!
# Zero-argument verified Hat/EEP source core

`hatVerifiedEEPSourceCore` packages the complete assumption-free chain that
has now been constructed directly from the published Hat source data:

* the exact thirteen-vertex prototile;
* the `H/T/P/F` substitution inventories;
* a finite hierarchy-prefix tower and completed inverse-limit branch;
* legal one-step inflation with exact restriction;
* a native fixed-carrier arithmetic and Fold;
* cofinal hierarchy recovery;
* persistent two-sector chirality;
* the published Anderson--Putnam chain identities; and
* the exact cohomology-basis/substitution bridge to the EEP arithmetic.

The separate `RecursiveAffineTower` module now also ports the recursive
metric constructor and kernel-checks its first two exact levels.  It is kept
separate because the record below packages the source-to-Fold interface rather
than one chosen finite-depth metric execution bound.

The record deliberately says `SourceCore`, not `CompleteEEP`.  A
`TilingExtensionPlane.CompleteEEP` additionally requires the full collared
two-dimensional hull, translation aperiodicity, and spatial-complement
recovery.  `SpatialRecovery` proves that the last item is exactly equivalent
to excluding bounded singular retiling pairs on the full hull.  Those are not
consequences of the ancestry tower alone.
-/

namespace EEPRH
namespace HatHull

open MetaTile
open EulerPatchSystem

/--
One proof record collecting every zero-argument theorem in the source-visible
Hat/EEP construction.
-/
structure VerifiedEEPSourceCore : Prop where
  prototile_thirteen_vertices :
    Fintype.card (Fin 13) = 13
  prototile_vertices_distinct :
    Function.Injective hatHexVertex
  prototile_positive_area :
    0 < hatAxialDoubleArea
  prototile_sides_nonzero :
    ∀ index : Fin 13,
      hatHexVertex index ≠
        hatHexVertex (nextHatVertex index)
  quadratic_coordinate :
    sqrt3 * sqrt3 = (3 : Root3)
  physical_vertices_distinct :
    Function.Injective hatPhysicalVertex
  initial_leaf_chirality :
    ∀ (parent : MetaTile)
      (slot : InitialLeafSlot parent),
      (initialLeafTransform parent slot).determinant =
        if initialLeafReflected parent slot
        then qroot (-1 / 4) 0
        else qroot (1 / 4) 0
  initial_leaf_nonsingular :
    ∀ (parent : MetaTile)
      (slot : InitialLeafSlot parent),
      (initialLeafTransform parent slot).determinant ≠ 0
  substitution_H :
    (incidence H H, incidence H T, incidence H P, incidence H F) =
      (3, 1, 3, 3)
  substitution_T :
    (incidence T H, incidence T T, incidence T P, incidence T F) =
      (1, 0, 0, 0)
  substitution_P :
    (incidence P H, incidence P T, incidence P P, incidence P F) =
      (2, 0, 1, 2)
  substitution_F :
    (incidence F H, incidence F T, incidence F P, incidence F F) =
      (2, 0, 1, 3)
  recipe_well_formed :
    ∀ index : Fin patchRecipe.length,
      InstructionWellFormed index.1 (patchRecipe.get index)
  recipe_realizes_substitution :
    (selectedKinds nextHIndices,
      selectedKinds nextTIndices,
      selectedKinds nextPIndices,
      selectedKinds nextFIndices) =
      (substitutionWord H,
        substitutionWord T,
        substitutionWord P,
        substitutionWord F)
  affine_recipe_succeeds :
    (executeRecipeForward patchRecipe).isSome = true
  affine_recipe_length :
    (executeRecipeForward patchRecipe).map List.length =
      some 29
  affine_recipe_kinds :
    (executeRecipeForward patchRecipe).map
        (List.map PlacedMeta.kind) =
      some (patchRecipe.map PatchInstruction.kind)
  hierarchy_complete :
    Nonempty hierarchySystem.Branch
  hierarchy_inflates :
    ∀ (depth : ℕ)
      (patch : hierarchySystem.LegalPatch depth),
      hierarchySystem.legalProject (Nat.le_succ depth)
          (inflateHierarchy depth patch) =
        patch
  arithmetic_native :
    hierarchySeriesArithmetic.ArithmeticNative
  fold_projective :
    ∀ {inner outer : ℕ}
      (hio : inner ≤ outer)
      (left right : hierarchySystem.LegalPatch outer),
      hierarchySystem.legalProject hio
          (hierarchyFold outer left right) =
        hierarchyFold inner
          (hierarchySystem.legalProject hio left)
          (hierarchySystem.legalProject hio right)
  fold_semantics :
    ∀ (depth : ℕ)
      (left right : hierarchySystem.LegalPatch depth),
      decodePrefix depth (hierarchyFold depth left right) =
        seriesMul (decodePrefix depth left)
          (decodePrefix depth right)
  cofinal_recovery :
    ∀ cutoff : ℕ,
      Function.Injective (cofinalTailView cutoff)
  chirality_persists :
    ∀ (level : ℕ) (parent : MetaTile),
      0 < chiralityImbalance level parent
  chirality_sectors :
    Function.Surjective hierarchySector
  ap_chain_complex :
    ∀ face : AP.Face,
      AP.boundaryComposite (R := ℚ) face = 0
  ap_mu1_cocycle :
    AP.IsCocycle (AP.mu1 (R := ℚ))
  ap_mu2_cocycle :
    AP.IsCocycle (AP.mu2 (R := ℚ))
  ap_mu3_cocycle :
    AP.IsCocycle (AP.mu3 (R := ℚ))
  ap_basis_left_inverse :
    APBridge.basisChange *
        APBridge.basisChangeInv =
      1
  ap_basis_right_inverse :
    APBridge.basisChangeInv *
        APBridge.basisChange =
      1
  substitution_bridge :
    APBridge.basisChange *
        APBridge.deterministicSubstitution =
      APBridge.publishedSubstitution *
        APBridge.basisChange

/--
The strongest fully constructed zero-argument Hat/EEP object in the current
formalization.
-/
def hatVerifiedEEPSourceCore : VerifiedEEPSourceCore where
  prototile_thirteen_vertices := by decide
  prototile_vertices_distinct := hatHexVertex_injective
  prototile_positive_area := by
    rw [hatAxialDoubleArea_eq]
    decide
  prototile_sides_nonzero := hat_side_ne_zero
  quadratic_coordinate := sqrt3_sq
  physical_vertices_distinct := hatPhysicalVertex_injective
  initial_leaf_chirality := initialLeaf_determinant
  initial_leaf_nonsingular := initialLeaf_nonsingular
  substitution_H := incidence_H
  substitution_T := incidence_T
  substitution_P := incidence_P
  substitution_F := incidence_F
  recipe_well_formed := patchRecipe_wellFormed
  recipe_realizes_substitution := recipe_realizes_substitution
  affine_recipe_succeeds := affinePatchRecipe_isSome
  affine_recipe_length := affinePatchRecipe_length
  affine_recipe_kinds := affinePatchRecipe_kinds
  hierarchy_complete := hierarchyBranch_nonempty
  hierarchy_inflates := restrict_inflateHierarchy
  arithmetic_native := hierarchySeriesArithmetic_native
  fold_projective := hierarchyFold_restrict
  fold_semantics := decode_hierarchyFold
  cofinal_recovery := cofinalTailView_injective
  chirality_persists := chiralityImbalance_pos
  chirality_sectors := hierarchySector_surjective
  ap_chain_complex := AP.boundary1_boundary2
  ap_mu1_cocycle := AP.mu1_cocycle
  ap_mu2_cocycle := AP.mu2_cocycle
  ap_mu3_cocycle := AP.mu3_cocycle
  ap_basis_left_inverse := APBridge.basisChange_mul_inverse
  ap_basis_right_inverse := APBridge.inverse_mul_basisChange
  substitution_bridge := APBridge.substitution_intertwines

end HatHull
end EEPRH
