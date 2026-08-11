import EEPRH.HatHull.CAPQECCPhysicalHBacktrackRefinement
import EEPRH.AnalyticEEP.NativeCanonicalEulerRoleScaleColouredOccurrenceGreen

/-!
# The QECC physical backtrack as the corrected role/scale Green seam

The reproduced B0/H panel contains one nondegenerate external-belt segment
traversed consecutively in the two directions `[-X,+X]`.  The corrected
canonical Euler Green construction reads those two traversals differently:

* the negative traversal is the additive boundary return; and
* the positive traversal is the hierarchy-scale trace.

This file proves that these are not two unrelated formal copies of `X`.
They are the two directed traversals of the same exact physical segment in
the Hat-QECC panel.  Forgetting the role colour recovers the physical AP word,
and ordered substitution preserves the reverse-path relation at every finite
depth.

The final theorem identifies the resulting physical-seam Green readout with
the already-defined corrected same-current flux mismatch.  It does **not**
assert that this signed mismatch is nonnegative; that remains the finite
physical Green--Stokes energy theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerQECCPhysicalBacktrackGreen

open CAPAPDirectedWords
open CAPQECCPhysicalHBacktrack
open CAPQECCPhysicalHBacktrackRefinement
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
open NativeCanonicalEulerTileCarrier

noncomputable section

/-- A physical QECC-panel traversal together with its Green role. -/
structure QECCPhysicalRoleScaleStep where
  physical : QECCPanelCarrierStep
  role : RoleScaleSeamRole
  deriving DecidableEq

/-- The two opposite physical traversals with their corrected Green roles. -/
def physicalHMiddleRoleScaleBacktrack :
    List QECCPhysicalRoleScaleStep :=
  [
    { physical := physicalHMiddleNegativeStep
      role := .boundaryReturn },
    { physical := physicalHMiddlePositiveStep
      role := .scale }
  ]

/-- Retain the directed AP token and role while forgetting panel metadata. -/
def physicalRoleScaleWord :
    List RoleScaleColouredDirectedEdgeLetter :=
  physicalHMiddleRoleScaleBacktrack.map fun step =>
    (step.physical.token, step.role)

/-- The physical QECC rows give exactly the corrected coloured H word. -/
theorem physicalRoleScaleWord_eq_hMiddleRoleScaleWord :
    physicalRoleScaleWord = hMiddleRoleScaleWord := by
  rfl

/-- The role-coloured integral boundary read from the physical panel. -/
def physicalRoleScaleBoundary : RoleScaleColouredEdgeChain :=
  roleScaleColouredWordChain physicalRoleScaleWord

/-- The physical boundary is definitionally the corrected coloured boundary. -/
theorem physicalRoleScaleBoundary_eq_hMiddleRoleScaleBoundary :
    physicalRoleScaleBoundary = hMiddleRoleScaleBoundary := by
  rw [physicalRoleScaleBoundary, hMiddleRoleScaleBoundary,
    physicalRoleScaleWord_eq_hMiddleRoleScaleWord]

/-- Forgetting Green roles recovers the exact reproduced physical AP word. -/
theorem physicalRoleScaleWord_forget_eq_physicalWord :
    physicalRoleScaleWord.map Prod.fst =
      physicalHMiddleBacktrackWord := by
  rfl

/-- Both role readings are carried by the same exact physical segment. -/
theorem physicalRoleScaleBacktrack_same_segment :
    (physicalHMiddleRoleScaleBacktrack[0]'(by decide)).physical.physicalSegmentId =
      (physicalHMiddleRoleScaleBacktrack[1]'(by decide)).physical.physicalSegmentId := by
  rfl

/-- The two role readings traverse that segment in opposite directions. -/
theorem physicalRoleScaleBacktrack_opposite_endpoints :
    (physicalHMiddleRoleScaleBacktrack[0]'(by decide)).physical.start =
        (physicalHMiddleRoleScaleBacktrack[1]'(by decide)).physical.finish ∧
      (physicalHMiddleRoleScaleBacktrack[0]'(by decide)).physical.finish =
        (physicalHMiddleRoleScaleBacktrack[1]'(by decide)).physical.start := by
  exact physicalHMiddle_opposite_endpoints

/-- Attach one fixed role to every letter of a refined directed path. -/
def colourRefinedPath
    (role : RoleScaleSeamRole)
    (word : List APDirectedEdgeLetter) :
    List RoleScaleColouredDirectedEdgeLetter :=
  word.map fun letter => (letter, role)

/-- Forgetting a constant path colour leaves the directed path unchanged. -/
@[simp]
theorem colourRefinedPath_forget
    (role : RoleScaleSeamRole)
    (word : List APDirectedEdgeLetter) :
    (colourRefinedPath role word).map Prod.fst = word := by
  rw [colourRefinedPath, List.map_map]
  have hfunction :
      (Prod.fst ∘ fun letter : APDirectedEdgeLetter => (letter, role)) =
        id := by
    funext letter
    rfl
  rw [hfunction, List.map_id]

/-- The physical role word after `depth` ordered AP substitutions. -/
def physicalRoleScaleRefinementWord (depth : Nat) :
    List RoleScaleColouredDirectedEdgeLetter :=
  colourRefinedPath .boundaryReturn
      (negativeXRefinementPath depth) ++
    colourRefinedPath .scale
      (positiveXRefinementPath depth)

/-- At depth zero the refined role word is the reproduced physical word. -/
@[simp]
theorem physicalRoleScaleRefinementWord_zero :
    physicalRoleScaleRefinementWord 0 = physicalRoleScaleWord := by
  rfl

/-- Forgetting roles at every depth gives the refined physical backtrack. -/
theorem physicalRoleScaleRefinementWord_forget
    (depth : Nat) :
    (physicalRoleScaleRefinementWord depth).map Prod.fst =
      physicalHMiddleBacktrackRefinementWord depth := by
  rw [physicalRoleScaleRefinementWord, List.map_append,
    physicalHMiddleBacktrackRefinementWord_eq_paths]
  rw [colourRefinedPath_forget, colourRefinedPath_forget]

/-- The uncoloured refined physical word is a path followed by its reverse. -/
theorem physicalRoleScaleRefinementWord_forget_eq_reverse_append
    (depth : Nat) :
    (physicalRoleScaleRefinementWord depth).map Prod.fst =
      reverseDirectedWord (positiveXRefinementPath depth) ++
        positiveXRefinementPath depth := by
  rw [physicalRoleScaleRefinementWord_forget,
    physicalHMiddleBacktrackRefinementWord_eq_reverse_append]

/--
The corrected canonical Euler Green functional evaluated on the exact
QECC-backed physical seam is the existing same-current scale/return mismatch.
No sign or closure premise is used.
-/
theorem correctedCarrier_physicalQECCGreenBoundary_eq_mismatch
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    roleScaleGreenPairing
        (correctedCarrierRoleScaleGreenLocalSystem carrier)
        physicalRoleScaleBoundary =
      correctedBoundaryScaleFluxMismatch carrier := by
  rw [physicalRoleScaleBoundary_eq_hMiddleRoleScaleBoundary]
  exact correctedCarrier_colouredGreenBoundary_eq_mismatch carrier

/-- Package the finite physical provenance and its Green interpretation. -/
structure QECCPhysicalRoleScaleGreenCertificate : Prop where
  physicalBacktrack : QECCPhysicalHMiddleBacktrackCertificate
  roleWordAgreement : physicalRoleScaleWord = hMiddleRoleScaleWord
  allDepthPathAgreement :
    ∀ depth,
      (physicalRoleScaleRefinementWord depth).map Prod.fst =
        reverseDirectedWord (positiveXRefinementPath depth) ++
          positiveXRefinementPath depth
  greenReadout :
    ∀ {sigma tau : ℝ}
      (carrier : CanonicalEulerTileCarrier sigma tau),
      roleScaleGreenPairing
          (correctedCarrierRoleScaleGreenLocalSystem carrier)
          physicalRoleScaleBoundary =
        correctedBoundaryScaleFluxMismatch carrier

/-- The reproduced panel and ordered AP substitution inhabit the certificate. -/
theorem qecCPhysicalRoleScaleGreenCertificate :
    QECCPhysicalRoleScaleGreenCertificate where
  physicalBacktrack := qecCPhysicalHMiddleBacktrackCertificate
  roleWordAgreement := physicalRoleScaleWord_eq_hMiddleRoleScaleWord
  allDepthPathAgreement :=
    physicalRoleScaleRefinementWord_forget_eq_reverse_append
  greenReadout := correctedCarrier_physicalQECCGreenBoundary_eq_mismatch

end

end NativeCanonicalEulerQECCPhysicalBacktrackGreen
end AnalyticEEP
end HatHull
end EEPRH
