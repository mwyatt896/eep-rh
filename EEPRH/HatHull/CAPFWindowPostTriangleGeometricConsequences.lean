import EEPRH.HatHull.CAPFWindowTerminalCertificateConsequences
import EEPRH.HatHull.CAPWindowInteriorDisjointness

/-!
# Automatic geometric consequences of exact source-triangle fill

The terminal-certificate consequence chain already produces an exact filled
source triangle in the canonical `F⁰` CAP window.  That one geometric fact
also discharges several obligations which live outside the model-set package:

* every one of the twenty-four oriented component windows has interior;
* every component and the total window are topologically regular;
* distinct incoming sibling intersections lie on sibling frontiers;
* no frontier-labelled branch is an exact whole-window coincidence; and
* no state in the frontier productive carrier is diagonal.

This file packages those implications once, generically.  It performs no
finite audit and introduces no new geometric assumption: both constructors
take either an arbitrary `CAPF0SourceTriangleFillCertificate` or an arbitrary
`TerminalCertificateConsequences` value as an explicit input.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowPostTriangleGeometricConsequences

open Set
open MetaTile
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPTotalInternalWindow
open CAPFWindowTriangleVertices
open CAPWindowTopologicalRegularity
open CAPFrontierBoundaryCarrier
open CAPPrunedBoundaryCarrier
open CAPWindowInteriorDisjointness
open CAPFWindowTerminalCertificateConsequences

noncomputable section

/--
The geometric regularity and frontier facts forced by one exact filled
source triangle.  The fields deliberately retain their existing theorem
types so downstream modules can consume the package without restating any
intermediate seed premise.
-/
structure PostTriangleGeometricConsequences : Prop where
  allComponentsInterior :
    ∀ component : CAPWindowClass,
      (interior
        (capInternalWindows component :
          Set CAPProjectionPlane)).Nonempty
  componentTopologicallyRegular :
    ∀ component : CAPWindowClass,
      closure
          (interior
            (capInternalWindows component :
              Set CAPProjectionPlane)) =
        (capInternalWindows component :
          Set CAPProjectionPlane)
  totalWindowTopologicallyRegular :
    closure
        (interior
          (capTotalInternalWindow :
            Set CAPProjectionPlane)) =
      (capTotalInternalWindow :
        Set CAPProjectionPlane)
  distinctSiblingFrontierClassification :
    DistinctSiblingFrontierClassification
  frontierNoExactBranchCoincidence :
    FrontierNoExactBranchCoincidence
  frontierStateNotDiagonal :
    ∀ state : FrontierProductiveContactState,
      ¬ IsDiagonalContact state.1.1

/--
Exact source-triangle fill automatically supplies the complete post-triangle
geometry package.  The only seed used is the native `(F, 0)` component whose
interior is proved directly by the filled nondegenerate source triangle.
-/
theorem consequences_of_sourceTriangleFill
    (fill : CAPF0SourceTriangleFillCertificate) :
    PostTriangleGeometricConsequences := by
  have hseed :
      (interior
        (capInternalWindows (F, 0) :
          Set CAPProjectionPlane)).Nonempty :=
    fill.f0_interior_nonempty
  have hseedExists :
      ∃ seed : CAPWindowClass,
        (interior
          (capInternalWindows seed :
            Set CAPProjectionPlane)).Nonempty :=
    ⟨(F, 0), hseed⟩
  exact
    { allComponentsInterior :=
        fill.all_components_interior_nonempty
      componentTopologicallyRegular :=
        closure_interior_capInternalWindows_of_seed
          hseedExists
      totalWindowTopologicallyRegular :=
        closure_interior_capTotalInternalWindow_of_seed
          hseedExists
      distinctSiblingFrontierClassification :=
        CAPWindowInteriorDisjointness.distinctSiblingFrontierClassification_of_seed
          (F, 0) hseed
      frontierNoExactBranchCoincidence :=
        frontierNoExactBranchCoincidence_of_seed
          (F, 0) hseed
      frontierStateNotDiagonal :=
        frontier_state_not_diagonal_of_seed
          (F, 0) hseed }

/--
Any terminal-certificate consequence bundle therefore carries the same
twenty-four-component regularity and frontier conclusions automatically.
-/
theorem consequences_of_terminalCertificateConsequences
    (consequences : TerminalCertificateConsequences) :
    PostTriangleGeometricConsequences :=
  consequences_of_sourceTriangleFill
    consequences.sourceTriangleFill

end
end CAPFWindowPostTriangleGeometricConsequences
end HatHull
end EEPRH
