import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelEndpointCompletion
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeFullThetaSourceOccurrenceGreen

/-!
# Same-current Duhamel source on the fused Hat occurrence

The earlier finite occurrence block subtracted the instantaneous theta source
from a finite logarithmic translation defect.  The affine theta equation says
that the correct finite source is instead its Duhamel memory over the complete
translated interval.

This file makes that replacement without changing carriers.  On each
canonical fused cutoff it proves that the transported occurrence-scale defect
is the sum of

* the interval-integrated Duhamel memory on the same boundary role, and
* the two exposed endpoint collars.

Consequently the corrected same-current occurrence defect is literally the
endpoint-collar occurrence already proved to vanish after completion.  No
Xi-zero location, passivity, admission, critical-line law, or RH premise is
used; the Xi-zero hypothesis enters only through the independently proved
`L²` completion of the explicit theta state.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeDuhamelSameCurrentOccurrence

open Filter Topology
open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeDuhamelEndpointCompletion
open NativeCanonicalEulerFusedHodgeFullThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerFusedHodgeRoleTransportGreenAudit
open NativeCanonicalEulerFusedHodgeThetaSourceOccurrenceGreen
open NativeCanonicalEulerThetaDuhamelEndpointCompletion
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeFullScaleEulerThetaPencil
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-! ## The canonical finite profile partition -/

/-- Interior Duhamel memory on the same completed coefficient carrier as the
canonical fused cutoff. -/
def canonicalFusedThetaDuhamelInteriorProfile
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :=
  thetaDuhamelNaturalInteriorProfile n
    (centeredSpectralParameter sigma tau)
    physicalHierarchyLogStep
    (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)

/-- The fused profile-scale defect is definitionally the finite Duhamel
scale defect at the native Hat step. -/
theorem fusedThetaProfileScaleDefect_canonical_eq_duhamelScaleDefect
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    fusedThetaProfileScaleDefect
        (canonicalFusedHodgeThetaCutoffNat sigma tau n)
        fusedCanonicalPhysicalScaleStep
        (fusedCanonicalPhysicalMellinMultiplier
          (canonicalFusedHodgeThetaCutoffNat sigma tau n)) =
      finiteThetaDuhamelScaleDefectProfile n
        (centeredSpectralParameter sigma tau)
        physicalHierarchyLogStep := by
  simp [fusedThetaProfileScaleDefect,
    NativeCanonicalEulerFusedHodgeInteriorEquation.fusedThetaEnergyProfile,
    NativeCanonicalEulerFullHodgeThetaProfileBridge.cutoffThetaEnergyProfile,
    canonicalFusedHodgeThetaCutoffNat,
    NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff.toThetaCutoff,
    fusedCanonicalPhysicalScaleStep,
    fusedCanonicalPhysicalMellinMultiplier,
    NativeCanonicalEulerFullHodgeThetaProfileBridge.cutoffCenteredParameter,
    finiteThetaDuhamelScaleDefectProfile]

/-- Exact finite partition on the complete two-channel coefficient profile. -/
theorem fusedThetaProfileScaleDefect_eq_duhamelInterior_add_endpoint
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    fusedThetaProfileScaleDefect
        (canonicalFusedHodgeThetaCutoffNat sigma tau n)
        fusedCanonicalPhysicalScaleStep
        (fusedCanonicalPhysicalMellinMultiplier
          (canonicalFusedHodgeThetaCutoffNat sigma tau n)) =
      canonicalFusedThetaDuhamelInteriorProfile n hzero +
        canonicalFusedThetaDuhamelEndpointCollarProfile n hzero := by
  rw [fusedThetaProfileScaleDefect_canonical_eq_duhamelScaleDefect n hzero]
  unfold canonicalFusedThetaDuhamelInteriorProfile
    canonicalFusedThetaDuhamelEndpointCollarProfile
    finiteThetaDuhamelEndpointCollarProfile
  abel

/-! ## The same partition before occurrence coarsening -/

/-- Duhamel memory inserted into the authenticated refined Hat occurrence
and then transported to the physical boundary role. -/
def canonicalFusedThetaDuhamelInteriorOccurrence
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
    (thetaProfileHatJ 1
      (canonicalFusedThetaDuhamelInteriorProfile n hzero))

/-- The exposed collar occurrence on the same physical boundary role. -/
def canonicalFusedThetaDuhamelEndpointRoleOccurrence
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
    (canonicalFusedThetaDuhamelEndpointCollarOccurrence 0 n hzero)

/-- The original transported scale defect is exactly the Duhamel interior
memory plus the two endpoint collars on the same authenticated occurrence. -/
theorem fusedRoleTransportScaleDefect_eq_duhamelInterior_add_endpoint
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    fusedRoleTransportScaleDefect
        (canonicalFusedHodgeThetaCutoffNat sigma tau n) 0
        fusedCanonicalPhysicalScaleStep
        (fusedCanonicalPhysicalMellinMultiplier
          (canonicalFusedHodgeThetaCutoffNat sigma tau n)) =
      canonicalFusedThetaDuhamelInteriorOccurrence n hzero +
        canonicalFusedThetaDuhamelEndpointRoleOccurrence n hzero := by
  rw [fusedRoleTransportScaleDefect_eq_transport_uncoloured]
  rw [fusedUncolouredThetaScaleDefect_eq_hatJ]
  unfold canonicalFusedThetaDuhamelInteriorOccurrence
    canonicalFusedThetaDuhamelEndpointRoleOccurrence
    canonicalFusedThetaDuhamelEndpointCollarOccurrence
    canonicalFusedThetaDuhamelEndpointCollarHatState
  rw [fusedThetaProfileScaleDefect_eq_duhamelInterior_add_endpoint n hzero]
  calc
    thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
        (thetaProfileHatJ 1
          (canonicalFusedThetaDuhamelInteriorProfile n hzero +
            canonicalFusedThetaDuhamelEndpointCollarProfile n hzero)) =
      thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
        (thetaProfileHatJ 1
            (canonicalFusedThetaDuhamelInteriorProfile n hzero) +
          thetaProfileHatJ 1
            (canonicalFusedThetaDuhamelEndpointCollarProfile n hzero)) := by
              rw [map_add]
    _ =
      thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
          (thetaProfileHatJ 1
            (canonicalFusedThetaDuhamelInteriorProfile n hzero)) +
        thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
          (thetaProfileHatJ 1
            (canonicalFusedThetaDuhamelEndpointCollarProfile n hzero)) := by
              rw [map_add]
    _ = _ := by
      rw [← thetaProfileHatRefine_J 0
        (canonicalFusedThetaDuhamelEndpointCollarProfile n hzero)]
      rfl

/-- Corrected occurrence defect after subtracting the finite Duhamel memory. -/
def canonicalFusedThetaDuhamelCorrectedOccurrenceDefect
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    ThetaProfileOccurrenceHilbert 0 :=
  fusedRoleTransportScaleDefect
      (canonicalFusedHodgeThetaCutoffNat sigma tau n) 0
      fusedCanonicalPhysicalScaleStep
      (fusedCanonicalPhysicalMellinMultiplier
        (canonicalFusedHodgeThetaCutoffNat sigma tau n)) -
    canonicalFusedThetaDuhamelInteriorOccurrence n hzero

/-- The corrected same-current occurrence defect is exactly the exposed
endpoint collar, not an independently attached readout. -/
theorem canonicalFusedThetaDuhamelCorrectedOccurrenceDefect_eq_endpoint
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    canonicalFusedThetaDuhamelCorrectedOccurrenceDefect n hzero =
      canonicalFusedThetaDuhamelEndpointRoleOccurrence n hzero := by
  unfold canonicalFusedThetaDuhamelCorrectedOccurrenceDefect
  rw [fusedRoleTransportScaleDefect_eq_duhamelInterior_add_endpoint n hzero]
  abel

/-- The physical role transport preserves the compiled endpoint limit. -/
theorem canonicalFusedThetaDuhamelEndpointRoleOccurrence_tendsto_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        canonicalFusedThetaDuhamelEndpointRoleOccurrence n hzero)
      atTop (nhds 0) := by
  change Tendsto
    (thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary ∘
      fun n : ℕ =>
        canonicalFusedThetaDuhamelEndpointCollarOccurrence 0 n hzero)
    atTop (nhds 0)
  simpa using
    (((thetaProfileArithmeticScaleRoleTransport
        0 .archimedean .boundary).continuous.tendsto 0).comp
      (canonicalFusedThetaDuhamelEndpointCollarOccurrence_tendsto_zero
        0 hzero))

/-- Therefore the corrected same-current occurrence defect itself vanishes
in the complete authenticated occurrence norm. -/
theorem canonicalFusedThetaDuhamelCorrectedOccurrenceDefect_tendsto_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        canonicalFusedThetaDuhamelCorrectedOccurrenceDefect n hzero)
      atTop (nhds 0) := by
  exact
    (canonicalFusedThetaDuhamelEndpointRoleOccurrence_tendsto_zero hzero).congr'
      (Filter.Eventually.of_forall fun n =>
        (canonicalFusedThetaDuhamelCorrectedOccurrenceDefect_eq_endpoint
          n hzero).symm)

theorem norm_canonicalFusedThetaDuhamelCorrectedOccurrenceDefect_tendsto_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        ‖canonicalFusedThetaDuhamelCorrectedOccurrenceDefect n hzero‖)
      atTop (nhds 0) := by
  simpa using
    (canonicalFusedThetaDuhamelCorrectedOccurrenceDefect_tendsto_zero
      hzero).norm

end

end NativeCanonicalEulerFusedHodgeDuhamelSameCurrentOccurrence
end AnalyticEEP
end HatHull
end EEPRH
