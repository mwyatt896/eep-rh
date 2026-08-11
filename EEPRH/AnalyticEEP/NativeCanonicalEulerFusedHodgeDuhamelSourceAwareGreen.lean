import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelPhysicalMixedTrace
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelMixedTraceFirewall

/-!
# Source-aware Green law for the fused Duhamel carrier

The two-ended physical incidence energy is the norm square of the complete
translation defect.  It cannot be identified with the one-ended Fold flux:
that would erase the affine theta source.  The correct finite Green law
retains three terms on one and the same fused arithmetic--geometry--topology
current:

`return trace + positive Duhamel energy = root/source trace`.

This file constructs those traces directly from the already authenticated
physical segment and the zero-free canonical fused current.  No Xi zero,
admission, sign, critical-line, or RH premise occurs in the construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeDuhamelSourceAwareGreen

open scoped RealInnerProductSpace
open NativeCanonicalEulerFusedHodgeDuhamelFiniteCarrier
open NativeCanonicalEulerFusedHodgeDuhamelPhysicalMixedTrace
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen

noncomputable section

/-! ## Three traces of one physical current -/

/-- The complete initial normal of the zero-free fused Duhamel current. -/
def canonicalFusedThetaDuhamelFiniteNormal
    (sigma tau : ℝ) (n : ℕ) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  physicalRoleScaleBoundaryOperator
    (canonicalFusedThetaDuhamelFinitePhysicalCurrent sigma tau n) .initial

/-- The parent/root trace retained by finite Green summation. -/
def canonicalFusedThetaDuhamelFiniteRootSourceTrace
    (sigma tau : ℝ) (n : ℕ) : ℝ :=
  2 * (inner ℂ
    (canonicalFusedThetaDuhamelFinitePhysicalCurrent sigma tau n .scale)
    (canonicalFusedThetaDuhamelFiniteNormal sigma tau n)).re

/-- The oppositely oriented return-side trace.  This is a one-ended Green
quantity; it is not the two-ended incidence energy. -/
def canonicalFusedThetaDuhamelFiniteReturnTrace
    (sigma tau : ℝ) (n : ℕ) : ℝ :=
  2 * (inner ℂ
    (canonicalFusedThetaDuhamelFinitePhysicalCurrent sigma tau n
      .boundaryReturn)
    (canonicalFusedThetaDuhamelFiniteNormal sigma tau n)).re

@[simp]
theorem canonicalFusedThetaDuhamelFiniteNormal_eq_scaleDefect
    (sigma tau : ℝ) (n : ℕ) :
    canonicalFusedThetaDuhamelFiniteNormal sigma tau n =
      canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n := by
  exact canonicalFusedThetaDuhamelFiniteInitialTrace_eq_scaleDefect
    sigma tau n

/-! ## Exact source-aware finite Green law -/

/-- The full physical incidence energy is the difference between root and
return traces.  This is the one-cell Green identity with the affine source
trace retained. -/
theorem canonicalFusedThetaDuhamelFinitePhysicalEnergy_eq_root_sub_return
    (sigma tau : ℝ) (n : ℕ) :
    canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau n =
      canonicalFusedThetaDuhamelFiniteRootSourceTrace sigma tau n -
        canonicalFusedThetaDuhamelFiniteReturnTrace sigma tau n := by
  let current :=
    canonicalFusedThetaDuhamelFinitePhysicalCurrent sigma tau n
  have hnormal :
      canonicalFusedThetaDuhamelFiniteNormal sigma tau n =
        current .scale - current .boundaryReturn := by
    rw [canonicalFusedThetaDuhamelFiniteNormal]
    exact physicalRoleScaleBoundaryOperator_initial current
  unfold canonicalFusedThetaDuhamelFinitePhysicalEnergy
    canonicalFusedThetaDuhamelFiniteRootSourceTrace
    canonicalFusedThetaDuhamelFiniteReturnTrace
  rw [physicalRoleScaleIncidenceEnergy_eq, hnormal]
  change
    2 * ‖current RoleScaleSeamRole.scale -
          current RoleScaleSeamRole.boundaryReturn‖ ^ 2 =
      2 * (inner ℂ (current RoleScaleSeamRole.scale)
          (current RoleScaleSeamRole.scale -
            current RoleScaleSeamRole.boundaryReturn)).re -
        2 * (inner ℂ (current RoleScaleSeamRole.boundaryReturn)
          (current RoleScaleSeamRole.scale -
            current RoleScaleSeamRole.boundaryReturn)).re
  have hinner :
      (inner ℂ (current RoleScaleSeamRole.scale)
          (current RoleScaleSeamRole.scale -
            current RoleScaleSeamRole.boundaryReturn)).re -
        (inner ℂ (current RoleScaleSeamRole.boundaryReturn)
          (current RoleScaleSeamRole.scale -
            current RoleScaleSeamRole.boundaryReturn)).re =
        ‖current RoleScaleSeamRole.scale -
          current RoleScaleSeamRole.boundaryReturn‖ ^ 2 := by
    simpa only [inner_sub_left, map_sub, RCLike.re_eq_complex_re] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)
        (current RoleScaleSeamRole.scale -
          current RoleScaleSeamRole.boundaryReturn)).symm
  nlinarith

/-- Correct finite three-term Green--Stokes law on the fused carrier. -/
theorem canonicalFusedThetaDuhamelFiniteReturn_add_energy_eq_root
    (sigma tau : ℝ) (n : ℕ) :
    canonicalFusedThetaDuhamelFiniteReturnTrace sigma tau n +
        canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau n =
      canonicalFusedThetaDuhamelFiniteRootSourceTrace sigma tau n := by
  rw [canonicalFusedThetaDuhamelFinitePhysicalEnergy_eq_root_sub_return]
  ring

/-- Expand the same law into the positive Duhamel interior and the two
exposed endpoint collars. -/
theorem canonicalFusedThetaDuhamelFiniteReturn_add_bulk_add_endpoint_eq_root
    (sigma tau : ℝ) (n : ℕ) :
    canonicalFusedThetaDuhamelFiniteReturnTrace sigma tau n +
        canonicalFusedThetaDuhamelFinitePositiveBulkEnergy sigma tau n +
        canonicalFusedThetaDuhamelFinitePositiveEndpointError sigma tau n =
      canonicalFusedThetaDuhamelFiniteRootSourceTrace sigma tau n := by
  have hgreen :=
    canonicalFusedThetaDuhamelFiniteReturn_add_energy_eq_root sigma tau n
  rw [canonicalFusedThetaDuhamelFinitePhysicalGreenIdentity] at hgreen
  linarith

/-- The source-aware residual vanishes identically, before inspecting any
zero.  This is the corrected replacement for the rejected two-term
mixed-trace residual. -/
def canonicalFusedThetaDuhamelFiniteSourceAwareResidual
    (sigma tau : ℝ) (n : ℕ) : ℝ :=
  canonicalFusedThetaDuhamelFiniteReturnTrace sigma tau n +
    canonicalFusedThetaDuhamelFinitePositiveBulkEnergy sigma tau n +
    canonicalFusedThetaDuhamelFinitePositiveEndpointError sigma tau n -
    canonicalFusedThetaDuhamelFiniteRootSourceTrace sigma tau n

@[simp]
theorem canonicalFusedThetaDuhamelFiniteSourceAwareResidual_eq_zero
    (sigma tau : ℝ) (n : ℕ) :
    canonicalFusedThetaDuhamelFiniteSourceAwareResidual sigma tau n = 0 := by
  unfold canonicalFusedThetaDuhamelFiniteSourceAwareResidual
  rw [canonicalFusedThetaDuhamelFiniteReturn_add_bulk_add_endpoint_eq_root]
  ring

/-! ## Provenance certificate -/

structure CanonicalFusedThetaDuhamelSourceAwareGreenCertificate : Prop where
  normal :
    ∀ sigma tau n,
      canonicalFusedThetaDuhamelFiniteNormal sigma tau n =
        canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n
  sourceAwareGreen :
    ∀ sigma tau n,
      canonicalFusedThetaDuhamelFiniteReturnTrace sigma tau n +
          canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau n =
        canonicalFusedThetaDuhamelFiniteRootSourceTrace sigma tau n
  resolved :
    ∀ sigma tau n,
      canonicalFusedThetaDuhamelFiniteSourceAwareResidual sigma tau n = 0

theorem canonicalFusedThetaDuhamelSourceAwareGreenCertificate :
    CanonicalFusedThetaDuhamelSourceAwareGreenCertificate where
  normal := canonicalFusedThetaDuhamelFiniteNormal_eq_scaleDefect
  sourceAwareGreen :=
    canonicalFusedThetaDuhamelFiniteReturn_add_energy_eq_root
  resolved := canonicalFusedThetaDuhamelFiniteSourceAwareResidual_eq_zero

end

end NativeCanonicalEulerFusedHodgeDuhamelSourceAwareGreen
end AnalyticEEP
end HatHull
end EEPRH
