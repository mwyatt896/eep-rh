import EEPRH.HatHull.CAPFWindowPostTriangleGeometricConsequences
import EEPRH.HatHull.CAPWindowBoundaryHausdorff

/-!
# Strict CAP boundary consequences of exact source-triangle fill

One exact filled source triangle gives a nonempty interior in the canonical
`(F, 0)` component.  The symbolic deleted-cylinder argument then constructs
one common strict-dimension certificate for all twenty-four oriented CAP
component windows.  This file packages the resulting componentwise and
total-window frontier conclusions behind the same two generic inputs used by
the post-triangle geometric package.

No concrete terminal audit is imported or executed here.  In particular,
the constructors below require either an arbitrary
`CAPF0SourceTriangleFillCertificate` or an arbitrary
`TerminalCertificateConsequences` value as an explicit premise.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowPostTriangleBoundaryConsequences

open scoped MeasureTheory ENNReal NNReal Topology
open Set
open MeasureTheory
open MetaTile
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPTotalInternalWindow
open CAPFWindowTriangleVertices
open CAPWindowBoundaryStrictDimension
open CAPWindowBoundaryHausdorff
open CAPFWindowTerminalCertificateConsequences

noncomputable section

/--
The strict boundary package forced by exact source-triangle fill.

The first field retains a single common exponent and deleted-cylinder block,
rather than merely recording twenty-four unrelated strict inequalities.  The
remaining fields expose the componentwise and total-window consequences in
the forms normally consumed downstream.
-/
structure PostTriangleBoundaryConsequences : Prop where
  commonStrictDimensionCertificate :
    ∃ (block : UniformInteriorBlock)
      (certificate : StrictDimensionCertificate block),
      ∀ source : CAPWindowClass,
        dimH
            (frontier
              (capInternalWindows source :
                Set CAPProjectionPlane)) ≤
          (certificate.exponent : ℝ≥0∞) ∧
        (certificate.exponent : ℝ≥0∞) < 2
  allComponentFrontiersStrictlySubplanar :
    ∀ source : CAPWindowClass,
      dimH
          (frontier
            (capInternalWindows source :
              Set CAPProjectionPlane)) <
        (2 : ℝ≥0∞)
  allComponentFrontiersPlanarNull :
    ∀ source : CAPWindowClass,
      volume
          (frontier
            (capInternalWindows source :
              Set CAPProjectionPlane)) = 0
  totalWindowFrontierStrictlySubplanar :
    dimH
        (frontier
          (capTotalInternalWindow :
            Set CAPProjectionPlane)) <
      (2 : ℝ≥0∞)
  totalWindowFrontierPlanarNull :
    volume
        (frontier
          (capTotalInternalWindow :
            Set CAPProjectionPlane)) = 0

/--
Exact source-triangle fill supplies a common strict Hausdorff-dimension
certificate and all componentwise and total-window null-boundary results.
-/
theorem boundaryConsequences_of_sourceTriangleFill
    (fill : CAPF0SourceTriangleFillCertificate) :
    PostTriangleBoundaryConsequences := by
  have hseed :
      (interior
        (capInternalWindows (F, 0) :
          Set CAPProjectionPlane)).Nonempty :=
    fill.f0_interior_nonempty
  obtain ⟨block⟩ :=
    exists_uniformInteriorBlock (F, 0) hseed
  obtain ⟨certificate⟩ :=
    exists_strictDimensionCertificate block
  exact
    { commonStrictDimensionCertificate :=
        ⟨block, certificate, fun source =>
          ⟨dimH_componentFrontier_le_certificate
              certificate source,
            by exact_mod_cast certificate.exponent_lt_two⟩⟩
      allComponentFrontiersStrictlySubplanar :=
        fun source =>
          dimH_componentFrontier_lt_two certificate source
      allComponentFrontiersPlanarNull :=
        fun source =>
          volume_componentFrontier_eq_zero_of_certificate
            certificate source
      totalWindowFrontierStrictlySubplanar :=
        dimH_totalWindowFrontier_lt_two certificate
      totalWindowFrontierPlanarNull :=
        volume_totalWindowFrontier_eq_zero_of_certificate
          certificate }

/--
Any terminal-certificate consequence package therefore supplies the complete
strict component and total-window boundary package without another audit.
-/
theorem boundaryConsequences_of_terminalCertificateConsequences
    (consequences : TerminalCertificateConsequences) :
    PostTriangleBoundaryConsequences :=
  boundaryConsequences_of_sourceTriangleFill
    consequences.sourceTriangleFill

end
end CAPFWindowPostTriangleBoundaryConsequences
end HatHull
end EEPRH
