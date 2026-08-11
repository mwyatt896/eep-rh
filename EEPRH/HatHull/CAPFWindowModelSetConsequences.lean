import EEPRH.HatHull.CAPFWindowTriangleVertices
import EEPRH.HatHull.CAPModelSetUniformDiscreteness

/-!
# Model-set consequences of filling the exact `F⁰` triangle

The source-triangle lower inclusion is the concrete geometric seed currently
targeted by the first-return renewal argument.  This file connects that one
certificate directly to the cut-and-project conclusions already proved
elsewhere.

A filled source triangle has nonempty `F⁰` interior.  Any interior point has
a positive open metric ball; halving its radius places a closed ball inside
the component and therefore inside the total window.  This constructs the
exact `CAPTotalWindowBallCertificate` required by the relative-density
theorem.  Uniform discreteness is unconditional, so the same certificate
immediately yields a Delone model set.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowModelSetConsequences

open Set
open MetaTile
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPTotalInternalWindow
open CAPWindowSeedInteriorCertificate
open CAPModelSetInclusion
open CAPModelSetRelativeDensity
open CAPModelSetUniformDiscreteness
open CAPFWindowTriangleVertices

noncomputable section

/--
Filling the exact source triangle constructs a positive-radius closed ball
inside the canonical total CAP window.
-/
def CAPF0SourceTriangleFillCertificate.totalWindowBallCertificate
    (certificate : CAPF0SourceTriangleFillCertificate) :
    CAPTotalWindowBallCertificate := by
  let center : CAPProjectionPlane :=
    Classical.choose certificate.f0_interior_nonempty
  have centerInterior :
      center ∈
        interior
          (capInternalWindows (F, 0) :
            Set CAPProjectionPlane) :=
    Classical.choose_spec certificate.f0_interior_nonempty
  have radiusExists :
      ∃ radius > 0,
        Metric.ball center radius ⊆
          interior
            (capInternalWindows (F, 0) :
              Set CAPProjectionPlane) :=
    Metric.isOpen_iff.mp isOpen_interior
      center centerInterior
  let radius : ℝ :=
    Classical.choose radiusExists
  have radiusProperties :
      radius > 0 ∧
        Metric.ball center radius ⊆
          interior
            (capInternalWindows (F, 0) :
              Set CAPProjectionPlane) :=
    Classical.choose_spec radiusExists
  refine
    { center := center
      radius := radius / 2
      radius_pos := half_pos radiusProperties.1
      closedBall_subset_total := ?_ }
  intro point pointMembership
  apply capInternalWindows_subset_total (F, 0)
  apply interior_subset
  apply radiusProperties.2
  exact
    Metric.closedBall_subset_ball
      (half_lt_self radiusProperties.1)
      pointMembership

/-- A filled `F⁰` triangle makes the total-window model set relatively dense. -/
theorem CAPF0SourceTriangleFillCertificate.modelSet_relativelyDense
    (certificate : CAPF0SourceTriangleFillCertificate) :
    IsRelativelyDense capTotalWindowModelSet :=
  capTotalWindowModelSet_relativelyDense
    (CAPF0SourceTriangleFillCertificate.totalWindowBallCertificate
      certificate)

/-- A filled `F⁰` triangle makes the total-window model set syndetic. -/
theorem CAPF0SourceTriangleFillCertificate.modelSet_syndetic
    (certificate : CAPF0SourceTriangleFillCertificate) :
    IsSyndetic capTotalWindowModelSet :=
  capTotalWindowModelSet_syndetic
    (CAPF0SourceTriangleFillCertificate.totalWindowBallCertificate
      certificate)

/-- A filled `F⁰` triangle makes the total-window model set Delone. -/
theorem CAPF0SourceTriangleFillCertificate.modelSet_delone
    (certificate : CAPF0SourceTriangleFillCertificate) :
    IsDelone capTotalWindowModelSet :=
  capTotalWindowModelSet_delone
    (CAPF0SourceTriangleFillCertificate.totalWindowBallCertificate
      certificate)

end

end CAPFWindowModelSetConsequences
end HatHull
end EEPRH
