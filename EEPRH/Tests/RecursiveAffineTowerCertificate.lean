import EEPRH.HatHull.RecursiveAffineTower

/-!
# Kernel certificate for the first recursive affine Hat levels

This file is a direct-check certificate rather than an imported library
module.  The expanded exact proof terms are expensive to serialize, while
Lean checks the calculations directly in a modest amount of time.

Run:

`lake env lean EEPRH/Tests/RecursiveAffineTowerCertificate.lean`

No `native_decide`, floating point, sampling, `sorry`, or custom axiom is used.
-/

set_option maxHeartbeats 0

namespace EEPRH
namespace HatHull

open MetaTile

macro "exact_affine_certificate" : tactic =>
  `(tactic|
    norm_num (config := { maxSteps := 1000000 })
      [affineFamilyAtLevel, constructNextAffineFamily,
        executeDynamicRecipe, executeDynamicInstruction,
        placeDynamicAlongEdge, placeDynamicBridge, dynamicNextIndex,
        AffineFamily.outlineAt?, AffineFamily.get, placedFamilyVertexAt?,
        dynamicPatchVertexAt?, exactLineIntersection, recenterMetatile,
        selectPlacements, initialAffineFamily, sumExactPoints,
        translatePlacement, ExactAffine.about, ExactAffine.rotateNeg60,
        ExactAffine.rotateNeg120, ExactAffine.apply, ExactAffine.compose,
        ExactAffine.translation, matchTwo, segmentMap, ExactAffine.inverse,
        ExactAffine.determinant, initialOutline, initialLeafTransform,
        patchRecipe, nextHIndices, nextTIndices, nextPIndices, nextFIndices,
        substitutionWord])

example :
    (affineFamilyAtLevel 1).isSome = true := by
  exact_affine_certificate

example :
    (affineFamilyAtLevel 2).isSome = true := by
  exact_affine_certificate

example :
    (affineFamilyAtLevel 1).map
      (fun family =>
        ((family.get H).outline.length,
          (family.get T).outline.length,
          (family.get P).outline.length,
          (family.get F).outline.length)) =
      some (6, 3, 4, 5) := by
  exact_affine_certificate

example :
    (affineFamilyAtLevel 1).map
      (fun family =>
        ((family.get H).children.map PlacedMeta.kind,
          (family.get T).children.map PlacedMeta.kind,
          (family.get P).children.map PlacedMeta.kind,
          (family.get F).children.map PlacedMeta.kind)) =
      some
        (substitutionWord H, substitutionWord T,
          substitutionWord P, substitutionWord F) := by
  exact_affine_certificate

end HatHull
end EEPRH
