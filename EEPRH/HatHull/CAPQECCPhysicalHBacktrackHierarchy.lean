import EEPRH.HatHull.CAPQECCPhysicalHBacktrackRefinement
import EEPRH.HatHull.CAPHierarchyTransversal

/-!
# A nonempty hierarchy cylinder carrying the QECC physical H backtrack

The finite QECC panel certificate identifies the selected seam inside the
substituted `H` face.  Independently, the authenticated CAP hierarchy has a
stationary all-`H` infinite address.  This file joins those two existing
objects and records a concrete nonempty clopen hierarchy cylinder containing
the seed address.

This is an occurrence certificate in the compact finite-alphabet hierarchy
transversal.  It is intentionally not described as the full physical
translation hull: the repository still keeps the physical re-rooting action
as a separate construction boundary.
-/

namespace EEPRH
namespace HatHull
namespace CAPQECCPhysicalHBacktrackHierarchy

open CAPHierarchyTransversal
open CAPQECCPhysicalHBacktrack
open CAPQECCPhysicalHBacktrackRefinement

noncomputable section

/-- The first stationary-`H` hierarchy letter. -/
def stationaryHOneWord : Fin 1 → CAPHierarchyLetter :=
  observeWord 1 stationaryHAddress

/-- The clopen cylinder fixing that first `H` hierarchy letter. -/
def physicalHBacktrackHierarchyCylinder :
    Set CAPHierarchyAddress :=
  hierarchyCylinder 1 stationaryHOneWord

/-- The stationary all-`H` address belongs to the selected cylinder. -/
theorem stationaryHAddress_mem_physicalHBacktrackHierarchyCylinder :
    stationaryHAddress ∈ physicalHBacktrackHierarchyCylinder := by
  rfl

/-- The selected hierarchy cylinder is nonempty. -/
theorem physicalHBacktrackHierarchyCylinder_nonempty :
    physicalHBacktrackHierarchyCylinder.Nonempty :=
  ⟨stationaryHAddress,
    stationaryHAddress_mem_physicalHBacktrackHierarchyCylinder⟩

/-- The selected hierarchy cylinder is clopen. -/
theorem physicalHBacktrackHierarchyCylinder_isClopen :
    IsClopen physicalHBacktrackHierarchyCylinder :=
  isClopen_hierarchyCylinder 1 stationaryHOneWord

/-- Its first hierarchy parent is exactly the `H` metatile. -/
theorem stationaryHAddress_first_parent_is_H :
    (stationaryHAddress.1 0).step.parent = MetaTile.H := by
  rfl

/-- The physical seam certificate is likewise rooted at the `H` AP face. -/
theorem physicalHMiddle_rootFace_is_H :
    physicalHMiddleNegativeStep.rootFace = 1 ∧
      physicalHMiddlePositiveStep.rootFace = 1 := by
  exact ⟨rfl, rfl⟩

/--
The exact finite physical seam, its nonempty hierarchy cylinder, and its
all-depth ordered AP refinement are simultaneously available.
-/
structure QECCPhysicalHBacktrackHierarchySeedCertificate : Prop where
  physical : QECCPhysicalHMiddleBacktrackCertificate
  cylinderNonempty : physicalHBacktrackHierarchyCylinder.Nonempty
  cylinderClopen : IsClopen physicalHBacktrackHierarchyCylinder
  rootParent : (stationaryHAddress.1 0).step.parent = MetaTile.H
  rootFace : physicalHMiddleNegativeStep.rootFace = 1
  allDepthReversePath :
    ∀ depth,
      physicalHMiddleBacktrackRefinementWord depth =
        reverseDirectedWord (positiveXRefinementPath depth) ++
          positiveXRefinementPath depth

/-- Closed hierarchy-seed certificate; no spectral statement is used. -/
theorem qecCPhysicalHBacktrackHierarchySeedCertificate :
    QECCPhysicalHBacktrackHierarchySeedCertificate where
  physical := qecCPhysicalHMiddleBacktrackCertificate
  cylinderNonempty := physicalHBacktrackHierarchyCylinder_nonempty
  cylinderClopen := physicalHBacktrackHierarchyCylinder_isClopen
  rootParent := stationaryHAddress_first_parent_is_H
  rootFace := rfl
  allDepthReversePath :=
    physicalHMiddleBacktrackRefinementWord_eq_reverse_append

end

end CAPQECCPhysicalHBacktrackHierarchy
end HatHull
end EEPRH
