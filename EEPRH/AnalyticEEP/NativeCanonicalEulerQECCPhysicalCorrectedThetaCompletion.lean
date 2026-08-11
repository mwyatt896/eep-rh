import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalCorrectedThetaRouter
import EEPRH.AnalyticEEP.NativeEulerCAPAnalyticCompletion

/-!
# Completion square for the corrected physical theta router

The corrected additive all-strip carrier has two distinct native traces:

* its exterior boundary is the completed Euler/Xi value; and
* its Fold collar is that boundary with the neutral half-reservoir removed.

The bilateral analytic CAP construction independently represents the same
exterior boundary by two theta primitives whose native tails vanish at the
opposite ends of the logarithmic hierarchy.  This file proves the exact
commuting square between those constructions on the same spectral indices.

The result is deliberately source-aware.  At an Xi zero the exterior seam
closes, but the corrected collar is `-1/2`, not zero.  Therefore completion
does not erase the root/source trace exposed by finite Green--Stokes.  Any
Dirichlet-to-Neumann sign theorem must account for this neutral reservoir;
it cannot be obtained by renaming the collar as an outer tail.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerQECCPhysicalCorrectedThetaCompletion

open Filter
open NativeCanonicalEulerAnalyticPacket
open NativeCanonicalEulerQECCPhysicalCorrectedThetaRouter
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerTileCarrier
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeEulerCAPAnalyticCompletion
open NativeIntrinsicEulerCAPCurrent

noncomputable section

/-! ## Exact additive-carrier decomposition -/

/-- The corrected Fold collar is the completed boundary after removal of
the native neutral half-reservoir. -/
theorem carrierCollarSource_eq_boundary_sub_neutral
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierCollarSource carrier =
      carrierBoundarySource carrier - analyticEulerNeutralSource := by
  rw [carrierCollarSource_eq, carrierBoundarySource_eq]
  unfold analyticEulerBoundarySource
  abel

/-- The corrected Fold collar is the cut-independent bilateral theta seam
minus the neutral half-reservoir.  This is the completed arithmetic/
physical commuting square; no zero or critical-line premise is used. -/
theorem carrierCollarSource_eq_bilateralMismatch_sub_nativeHalf
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (level : ℤ) :
    carrierCollarSource carrier =
      2 * analyticCAPExteriorMismatch
          (centeredSpectralParameter sigma tau) level - nativeHalf := by
  rw [carrierCollarSource_eq_boundary_sub_neutral,
    carrierBoundarySource_eq_nativeXiEEP]
  have hboundary :=
    analyticCAPExteriorMismatch_eq_intrinsicCAPOuterBoundary_unconditional
      sigma tau level
  rw [intrinsicCAPOuterBoundary_eq_nativeXiEEP] at hboundary
  rw [hboundary]
  rfl

/-- Equivalently, restoring the neutral cell recovers the full bilateral
theta/Xi exterior seam. -/
theorem carrierCollarSource_add_nativeHalf_eq_bilateralMismatch
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (level : ℤ) :
    carrierCollarSource carrier + nativeHalf =
      2 * analyticCAPExteriorMismatch
        (centeredSpectralParameter sigma tau) level := by
  rw [carrierCollarSource_eq_bilateralMismatch_sub_nativeHalf]
  abel

/-! ## What completion does and does not close -/

/-- At an Xi zero the corrected collar is the negative neutral reservoir,
not the zero current. -/
theorem carrierCollarSource_eq_neg_nativeHalf_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    carrierCollarSource carrier = -nativeHalf := by
  rw [carrierCollarSource_eq_boundary_sub_neutral,
    carrierBoundarySource_eq_nativeXiEEP, hzero]
  simp [analyticEulerNeutralSource]

/-- Consequently the same-current collar remains nonzero at every native
Xi zero. -/
theorem carrierCollarSource_ne_zero_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    carrierCollarSource carrier ≠ 0 := by
  rw [carrierCollarSource_eq_neg_nativeHalf_of_nativeXiEEP_eq_zero
    carrier hzero]
  exact neg_ne_zero.mpr analyticEulerNeutralSource_ne_zero

/-- The root of the corrected physical hierarchy therefore also remains
the negative neutral reservoir at an Xi zero. -/
theorem carrierCorrectedThetaCollarPotential_zero_eq_neg_nativeHalf
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    carrierCorrectedThetaCollarPotential carrier 0 = -nativeHalf := by
  rw [carrierCorrectedThetaCollarPotential_zero,
    carrierCollarSource_eq_neg_nativeHalf_of_nativeXiEEP_eq_zero carrier hzero]

/-! ## Closed completion certificate -/

/-- The corrected carrier and the bilateral theta completion agree on the
full exterior boundary, while preserving the neutral-reservoir distinction
at the root.  No positivity or spectral-selection field is bundled here. -/
structure QECCPhysicalCorrectedThetaCompletionCertificate : Prop where
  sourceSquare :
    ∀ {sigma tau : ℝ}
      (carrier : CanonicalEulerTileCarrier sigma tau)
      (level : ℤ),
      carrierCollarSource carrier + nativeHalf =
        2 * analyticCAPExteriorMismatch
          (centeredSpectralParameter sigma tau) level
  lowerTail :
    ∀ alpha : ℂ,
      Tendsto (lowerCAPCollarPrimitive alpha) atBot (nhds 0)
  upperTail :
    ∀ alpha : ℂ,
      Tendsto (upperCAPCollarPrimitive alpha) atTop (nhds 0)

theorem qecCPhysicalCorrectedThetaCompletionCertificate :
    QECCPhysicalCorrectedThetaCompletionCertificate where
  sourceSquare := carrierCollarSource_add_nativeHalf_eq_bilateralMismatch
  lowerTail := lowerCAPCollarPrimitive_tendsto_zero
  upperTail := upperCAPCollarPrimitive_tendsto_zero

end

end NativeCanonicalEulerQECCPhysicalCorrectedThetaCompletion
end AnalyticEEP
end HatHull
end EEPRH
