import EEPRH.AnalyticEEP.NativeCanonicalEulerFullHodgeThetaProfileBridge
import EEPRH.AnalyticEEP.NativeCanonicalEulerNormalizedTileCarrier
import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalHierarchyGreenStokes
import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalThetaSourceBalance
import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalCorrectedThetaCompletion

/-!
# The fused arithmetic--geometry--topology Euler/Hat carrier

The earlier checkpoints proved compatible arithmetic, physical-QECC, AP,
hierarchy-Green, theta-source, and analytic-completion facts, but the main
carrier type itself still exposed only the arithmetic source.  This file
closes that packaging gap without adding a mathematical premise.

`CanonicalEulerFusedHodgeCarrier` stores one tile-native Euler carrier
together with the already constructed, parameter-independent physical and
topological certificates.  All arithmetic, Mellin, Xi, physical boundary,
and AP reads below are projections of this one record.  In particular, code
using the fused API cannot silently combine an arithmetic carrier from one
spectral point with a physical current read from another carrier.

No admission, positivity-at-a-zero, critical-line, or RH statement occurs in
the type.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeCarrier

open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeCanonicalEulerNormalizedTileCarrier
open NativeCanonicalEulerQECCPhysicalBacktrackGreen
open NativeCanonicalEulerQECCPhysicalHierarchyGreenStokes
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
open NativeCanonicalEulerQECCPhysicalThetaSourceBalance
open NativeCanonicalEulerQECCPhysicalCorrectedThetaCompletion
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeEulerCAPTileFirst

noncomputable section

/-! ## One fused carrier -/

/--
One corrected EEP state retaining its arithmetic source, normalized
all-depth CAP tower, exact physical QECC/AP seam, positive hierarchy
Green--Stokes block, theta-source routing, and bilateral completion data.

All proof fields are constructed below from fixed authenticated data.  They
do not add a selectable witness or a spectral assumption.
-/
structure CanonicalEulerFusedHodgeCarrier (sigma tau : ℝ) where
  tile : CanonicalEulerTileCarrier sigma tau
  normalized : HasNormalizedAllDepthCarrier tile
  physicalGreen : QECCPhysicalRoleScaleGreenCertificate
  physicalIncidence : QECCPhysicalRoleScaleIncidenceCertificate.{0, 0}
  hierarchyGreen : QECCPhysicalHierarchyGreenStokesCertificate.{0, 0}
  thetaSource : QECCPhysicalThetaSourceBalanceCertificate
  thetaCompletion : QECCPhysicalCorrectedThetaCompletionCertificate

/-- The canonical fused carrier, constructed without inspecting a zero. -/
def canonicalFusedHodgeCarrier (sigma tau : ℝ) :
    CanonicalEulerFusedHodgeCarrier sigma tau where
  tile := canonicalCarrier sigma tau
  normalized := normalizedAllDepthCarrier (canonicalCarrier sigma tau)
  physicalGreen := qecCPhysicalRoleScaleGreenCertificate
  physicalIncidence := qecCPhysicalRoleScaleIncidenceCertificate.{0, 0}
  hierarchyGreen := qecCPhysicalHierarchyGreenStokesCertificate.{0, 0}
  thetaSource := qecCPhysicalThetaSourceBalanceCertificate
  thetaCompletion := qecCPhysicalCorrectedThetaCompletionCertificate

/-! ## Same-record projections -/

/-- Arithmetic source of the fused state. -/
def fusedRootSource
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau) :=
  rootSource carrier.tile

/-- Completed CAP current of the fused state. -/
def fusedCompletedCurrent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau) :=
  completedCurrent carrier.tile

/-- Normalized all-depth arithmetic readout of the fused state. -/
def fusedNormalizedSourceAt
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau)
    (depth : ℕ) :=
  normalizedSourceAt carrier.tile depth

/-- Physical Dirichlet current read from the same fused tile carrier. -/
def fusedPhysicalDirichletCurrent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau) :=
  carrierPhysicalRoleDirichletCurrent carrier.tile

/-- Physical normal current read from the same fused tile carrier. -/
def fusedPhysicalNormalCurrent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau) :=
  carrierPhysicalRoleNormalCurrent carrier.tile

/-- Exact role-labelled AP boundary carried by the physical QECC seam. -/
def fusedPhysicalAPBoundary
    {_sigma _tau : ℝ}
    (_carrier : CanonicalEulerFusedHodgeCarrier _sigma _tau) :=
  physicalRoleScaleBoundary

/-- The fused physical AP boundary is the corrected coloured AP boundary. -/
theorem fusedPhysicalAPBoundary_eq_coloured
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau) :
    fusedPhysicalAPBoundary carrier = hMiddleRoleScaleBoundary := by
  exact physicalRoleScaleBoundary_eq_hMiddleRoleScaleBoundary

/-- The physical Green read of the fused state is its corrected Fold/return
boundary mismatch. -/
theorem fusedPhysicalGreen_eq_correctedMismatch
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau) :
    roleScaleGreenPairing
        (correctedCarrierRoleScaleGreenLocalSystem carrier.tile)
        (fusedPhysicalAPBoundary carrier) =
      NativeCanonicalEulerCorrectedBoundaryScaleFlux.correctedBoundaryScaleFluxMismatch
        carrier.tile := by
  exact carrier.physicalGreen.greenReadout carrier.tile

/-- Native Xi is the normalized exterior read of the same fused carrier at
every depth. -/
theorem fusedNormalizedBoundary_eq_nativeXi
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau)
    (depth : ℕ) :
    fusedNormalizedSourceAt carrier depth boundaryCell 0 =
      nativeXiEEP sigma tau := by
  exact carrier.normalized.boundaryRead depth

/-- The paired Mellin integral is the normalized arithmetic read of the same
fused carrier at every depth. -/
theorem fusedNormalizedMellin_eq_paired
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau)
    (depth : ℕ) :
    fusedNormalizedSourceAt carrier depth primeCell 1 =
      pairedMellinIntegral sigma tau := by
  exact carrier.normalized.mellinRead depth

/-! ## The analytic cutoff remains a projection of the fused record -/

/-- A finite analytic cutoff of one fused EEP state. -/
structure FusedHodgeThetaCutoff (sigma tau : ℝ) where
  carrier : CanonicalEulerFusedHodgeCarrier sigma tau
  radius : ℝ

/-- Forget only the certificate packaging, retaining the very same tile
carrier and cutoff radius. -/
def FusedHodgeThetaCutoff.toThetaCutoff
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    CanonicalEulerFullHodgeThetaCutoff sigma tau where
  carrier := cutoff.carrier.tile
  radius := cutoff.radius

/-- The physical finite current used by the analytic cutoff is definitionally
read from the fused carrier's tile field. -/
theorem fusedCutoff_physicalCurrent
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    cutoffPhysicalCurrent cutoff.toThetaCutoff =
      NativeCanonicalEulerFullHodgeFiniteAcceptance.carrierFullHodgeFiniteCurrent
        cutoff.carrier.tile :=
  rfl

/-! ## One constructive provenance theorem -/

/--
The complete premise-free provenance needed before the Hodge port census.
Every component is read from one fused record; no terminal statement is
stored in it.
-/
structure HasFusedHodgeProvenance
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau) : Prop where
  normalizedAtEveryDepth :
    ∀ depth,
      fusedNormalizedSourceAt carrier depth = rootSource carrier.tile
  boundaryAtEveryDepth :
    ∀ depth,
      fusedNormalizedSourceAt carrier depth boundaryCell 0 =
        nativeXiEEP sigma tau
  mellinAtEveryDepth :
    ∀ depth,
      fusedNormalizedSourceAt carrier depth primeCell 1 =
        pairedMellinIntegral sigma tau
  physicalAPAgreement :
    fusedPhysicalAPBoundary carrier = hMiddleRoleScaleBoundary
  physicalGreenAgreement :
    roleScaleGreenPairing
        (correctedCarrierRoleScaleGreenLocalSystem carrier.tile)
        (fusedPhysicalAPBoundary carrier) =
      NativeCanonicalEulerCorrectedBoundaryScaleFlux.correctedBoundaryScaleFluxMismatch
        carrier.tile

/-- The fused carrier has constructive arithmetic--geometry--topology
provenance. -/
theorem fusedHodgeProvenance
    {sigma tau : ℝ}
    (carrier : CanonicalEulerFusedHodgeCarrier sigma tau) :
    HasFusedHodgeProvenance carrier where
  normalizedAtEveryDepth := carrier.normalized.decodeRoot
  boundaryAtEveryDepth := fusedNormalizedBoundary_eq_nativeXi carrier
  mellinAtEveryDepth := fusedNormalizedMellin_eq_paired carrier
  physicalAPAgreement := fusedPhysicalAPBoundary_eq_coloured carrier
  physicalGreenAgreement := fusedPhysicalGreen_eq_correctedMismatch carrier

end

end NativeCanonicalEulerFusedHodgeCarrier
end AnalyticEEP
end HatHull
end EEPRH
