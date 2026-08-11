import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeFiniteDifferential

/-!
# Exhaustive finite Green census on the fused Euler/Hat carrier

This file gives one name to every term already constructed on the fused
arithmetic--geometry--topology carrier before the final normal-trace theorem:

* the mixed physical boundary response;
* its explicitly retained cross-role residual;
* the positive hierarchy bulk;
* the positive stationary-`H` theta detail;
* the root theta-source trace;
* the completed Xi-return flux; and
* the nonzero role-coloured AP boundary.

The universal source-aware Green balance and all of its closed-boundary
consequences are proved below.  The file deliberately does not assert that
the boundary response is nonnegative or that its normal-trace remainder
vanishes.  That is the remaining H4 Dirichlet-to-Neumann theorem, not a
field of the census.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeFiniteGreenCensus

open scoped RealInnerProductSpace
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeFiniteDifferential
open NativeCanonicalEulerFullHodgeFiniteAcceptance
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
open NativeCanonicalEulerQECCPhysicalThetaSourceBalance
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen

noncomputable section

/-! ## Every finite Green term as a projection of one cutoff -/

def fusedHodgeBoundaryResponse
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  fullHodgeFiniteBoundaryResponse
    (cutoffPhysicalCurrent cutoff.toThetaCutoff)

def fusedHodgeCrossResidual
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  carrierPhysicalRoleScaleCrossResidual cutoff.carrier.tile

def fusedHodgeHierarchyPositiveBulk
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  carrierPhysicalHierarchyPositiveBulk cutoff.carrier.tile

def fusedHodgeThetaTransverseEnergy
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  cutoffThetaTransverseEnergy cutoff.toThetaCutoff

def fusedHodgeRootSourceTrace
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  carrierPhysicalHierarchyRootSourceTrace cutoff.carrier.tile

def fusedHodgeXiReturnFlux
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  signedGreenFlux (carrierBoundaryReturnPort cutoff.carrier.tile)

def fusedHodgeTopologicalBoundary
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    RoleScaleColouredEdgeChain :=
  (fusedHodgeFiniteDifferential cutoff).topologicalBoundary

/-- The positive Hilbert-row energy already constructed by the fused finite
differential. -/
def fusedHodgePositiveEnergy
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  fusedHodgeFiniteEnergy cutoff

/-- The exact finite normal-trace remainder.  It is a diagnostic readout,
not a statement that the remainder vanishes. -/
def fusedHodgeNormalTraceRemainder
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  fusedHodgeBoundaryResponse cutoff - fusedHodgePositiveEnergy cutoff

/-! ## Universal census identities -/

theorem fusedHodgePositiveEnergy_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    0 ≤ fusedHodgePositiveEnergy cutoff := by
  exact fusedHodgeFiniteEnergy_nonnegative cutoff

theorem fusedHodgeHierarchyPositiveBulk_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    0 ≤ fusedHodgeHierarchyPositiveBulk cutoff := by
  exact carrierPhysicalHierarchyPositiveBulk_nonnegative cutoff.carrier.tile

theorem fusedHodgeThetaTransverseEnergy_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    0 ≤ fusedHodgeThetaTransverseEnergy cutoff := by
  exact cutoffThetaTransverseEnergy_nonnegative cutoff.toThetaCutoff

theorem fusedHodgeTopologicalBoundary_ne_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedHodgeTopologicalBoundary cutoff ≠ 0 := by
  exact fusedHodgeFiniteDifferential_topology_ne_zero cutoff

/-- The universal source-aware finite Green census.  The cross residual is
visible: it is not silently set to zero away from a closed Xi boundary. -/
theorem fusedHodgeFiniteGreenCensus
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedHodgeBoundaryResponse cutoff + fusedHodgeCrossResidual cutoff +
        fusedHodgeHierarchyPositiveBulk cutoff =
      fusedHodgeRootSourceTrace cutoff - fusedHodgeXiReturnFlux cutoff := by
  unfold fusedHodgeBoundaryResponse fusedHodgeCrossResidual
    fusedHodgeHierarchyPositiveBulk fusedHodgeRootSourceTrace
    fusedHodgeXiReturnFlux
  change
    carrierPhysicalRoleScaleIncidenceGreenPairing cutoff.carrier.tile +
          carrierPhysicalRoleScaleCrossResidual cutoff.carrier.tile +
          carrierPhysicalHierarchyPositiveBulk cutoff.carrier.tile =
        carrierPhysicalHierarchyRootSourceTrace cutoff.carrier.tile -
          signedGreenFlux (carrierBoundaryReturnPort cutoff.carrier.tile)
  rw [← correctedBoundaryScaleFluxMismatch_eq_physicalPairing_add_residual]
  exact correctedMismatch_add_positiveBulk_eq_rootSource_sub_return
    cutoff.carrier.tile

/-- The positive fused Hilbert energy is the already audited normal energy
plus the authenticated theta transverse energy. -/
theorem fusedHodgePositiveEnergy_eq_normal_add_theta
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedHodgePositiveEnergy cutoff =
      fullHodgeFiniteEnergy (cutoffPhysicalCurrent cutoff.toThetaCutoff) +
        fusedHodgeThetaTransverseEnergy cutoff := by
  rw [fusedHodgePositiveEnergy, fusedHodgeFiniteEnergy_eq_cutoffFullHodgeEnergy]
  rfl

/-! ## Consequences at a closed native-Xi return -/

theorem fusedHodgeCrossResidual_eq_zero_of_nativeXi_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    fusedHodgeCrossResidual cutoff = 0 := by
  exact carrierPhysicalRoleScaleCrossResidual_eq_zero_of_nativeXiEEP_eq_zero
    cutoff.carrier.tile hzero

theorem fusedHodgeXiReturnFlux_eq_zero_of_nativeXi_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    fusedHodgeXiReturnFlux cutoff = 0 := by
  exact signedGreenFlux_carrierBoundaryReturnPort_eq_zero_of_nativeXiEEP_eq_zero
    cutoff.carrier.tile hzero

theorem fusedHodgeBoundary_add_bulk_eq_root_of_nativeXi_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    fusedHodgeBoundaryResponse cutoff +
        fusedHodgeHierarchyPositiveBulk cutoff =
      fusedHodgeRootSourceTrace cutoff := by
  have hcensus := fusedHodgeFiniteGreenCensus cutoff
  rw [fusedHodgeCrossResidual_eq_zero_of_nativeXi_zero cutoff hzero,
    fusedHodgeXiReturnFlux_eq_zero_of_nativeXi_zero cutoff hzero] at hcensus
  simpa using hcensus

theorem fusedHodgeNormalEnergy_eq_bulk_of_nativeXi_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    fullHodgeFiniteEnergy (cutoffPhysicalCurrent cutoff.toThetaCutoff) =
      fusedHodgeHierarchyPositiveBulk cutoff := by
  exact carrierFullHodgeFiniteEnergy_eq_positiveBulk_of_nativeXiEEP_eq_zero
    cutoff.carrier.tile hzero

/-- Exact same-current identity after the Xi-return closes.  It records why
the theta block cannot simply be added and then declared to be the normal
trace: its positive energy remains explicitly on the right. -/
theorem fusedHodgeBoundary_add_positiveEnergy_eq_root_add_theta_of_nativeXi_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    fusedHodgeBoundaryResponse cutoff + fusedHodgePositiveEnergy cutoff =
      fusedHodgeRootSourceTrace cutoff +
        fusedHodgeThetaTransverseEnergy cutoff := by
  rw [fusedHodgePositiveEnergy_eq_normal_add_theta,
    fusedHodgeNormalEnergy_eq_bulk_of_nativeXi_zero cutoff hzero]
  have hgreen :=
    fusedHodgeBoundary_add_bulk_eq_root_of_nativeXi_zero cutoff hzero
  linarith

/-- The existing diagnostic normal form, now stated entirely through the
fused-census interface. -/
theorem fusedHodgeNormalTraceRemainder_of_nativeXi_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    fusedHodgeNormalTraceRemainder cutoff =
      2 * (1 - hierarchyMultiplier (sigma, tau)) *
          (2 * hierarchyMultiplier (sigma, tau) - 1) *
          ‖carrierCollarMode cutoff.carrier.tile‖ ^ 2 -
        fusedHodgeThetaTransverseEnergy cutoff := by
  simpa [fusedHodgeNormalTraceRemainder, fusedHodgeBoundaryResponse,
    fusedHodgePositiveEnergy, fusedHodgeThetaTransverseEnergy,
    fusedHodgeFiniteEnergy_eq_cutoffFullHodgeEnergy] using
      cutoff_boundary_sub_fullHodgeEnergy_of_nativeXi_zero
        cutoff.toThetaCutoff hzero

/-! ## Closed census certificate -/

structure FusedHodgeFiniteGreenCensusCertificate : Prop where
  topologyRetained :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      fusedHodgeTopologicalBoundary cutoff ≠ 0
  positiveEnergy :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      0 ≤ fusedHodgePositiveEnergy cutoff
  positiveBulk :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      0 ≤ fusedHodgeHierarchyPositiveBulk cutoff
  positiveTheta :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      0 ≤ fusedHodgeThetaTransverseEnergy cutoff
  sourceAwareBalance :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      fusedHodgeBoundaryResponse cutoff + fusedHodgeCrossResidual cutoff +
          fusedHodgeHierarchyPositiveBulk cutoff =
        fusedHodgeRootSourceTrace cutoff - fusedHodgeXiReturnFlux cutoff

theorem fusedHodgeFiniteGreenCensusCertificate :
    FusedHodgeFiniteGreenCensusCertificate where
  topologyRetained := fusedHodgeTopologicalBoundary_ne_zero
  positiveEnergy := fusedHodgePositiveEnergy_nonnegative
  positiveBulk := fusedHodgeHierarchyPositiveBulk_nonnegative
  positiveTheta := fusedHodgeThetaTransverseEnergy_nonnegative
  sourceAwareBalance := fusedHodgeFiniteGreenCensus

end

end NativeCanonicalEulerFusedHodgeFiniteGreenCensus
end AnalyticEEP
end HatHull
end EEPRH
