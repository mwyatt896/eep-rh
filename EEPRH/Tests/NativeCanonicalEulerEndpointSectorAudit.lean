import EEPRH.AnalyticEEP.NativeCanonicalEulerAnalyticPacket

/-!
# Audit: canonical Euler endpoint sector and coupled analytic packet

This audit checks the non-circular finite conclusions of the canonical-sector
execution.  In particular, the typed all-strip packet exists without an RH
premise, its boundary is native Xi, and the proper tangent sector is separated
by a defect-dependent Hat-cohomology observation.  The audit also records that
the scalar exterior seam alone still has a nontrivial kernel.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace Tests

open NativeCanonicalEulerAnalyticPacket
open NativeCanonicalEulerEndpointSector
open NativeEulerCAPTileFirst
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane

noncomputable section

example (cutoff : ℕ) (s : ℂ) :
    canonicalEulerEndpointSector cutoff s ≠ ⊤ :=
  canonicalEulerEndpointSector_ne_top cutoff s

example (cutoff : ℕ) (s : ℂ) :
    Function.Injective
      (canonicalEulerAPObservation.domRestrict
        (canonicalEulerEndpointSector cutoff s)) :=
  canonicalEulerAPObservation_separates_sector cutoff s

example (cutoff : ℕ) (s : ℂ) :
    ∃ endpoint : CanonicalEulerEndpoint,
      endpoint ≠ 0 ∧
        endpoint ∈ canonicalEulerEndpointSector cutoff s ∧
        canonicalEulerExteriorSeam endpoint = 0 :=
  exists_nonzero_canonicalEndpoint_with_zero_scalarSeam cutoff s

example (sigma tau : ℝ) :
    SatisfiesCanonicalEulerAnalyticJunction sigma tau
      (canonicalEulerAnalyticSource sigma tau) :=
  canonicalEulerAnalyticSource_legal sigma tau

example (sigma tau : ℝ) :
    closedCAPCoordinatesToReciprocal
        (((canonicalEulerAnalyticCurrent sigma tau).coordinateLayer 0)
          |>.coordinate boundaryCell) 0 =
      NativeCompletedXiEEP.nativeXiEEP sigma tau :=
  canonicalEulerAnalyticCurrent_boundary sigma tau

example (sigma tau : ℝ) :
    ¬ SatisfiesCanonicalEulerAnalyticJunction sigma tau
      (NativeIntrinsicEulerCAPCurrent.intrinsicEulerCellReciprocal
        sigma tau) :=
  intrinsicEulerCellReciprocal_not_coupledTypedRoot sigma tau

end

end Tests
end AnalyticEEP
end HatHull
end EEPRH
