import EEPRH.AnalyticEEP.NativeCanonicalEulerThetaDuhamelFiniteCutoff
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget

/-!
# Zero-free finite Duhamel current on the fused carrier

This file transports the unconditional compact-cutoff Duhamel partition
through the same Hat synthesis, authenticated occurrence, arithmetic role,
and positive CAP metric used by the corrected fused Euler carrier.  Every
finite object is defined for arbitrary `(sigma,tau)`; a Xi-zero witness is
needed only to compare with the already constructed whole-line completion.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeDuhamelFiniteCarrier

open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeDuhamelEndpointCompletion
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerFusedHodgeDuhamelSameCurrentOccurrence
open NativeCanonicalEulerFusedHodgeFullThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerFusedHodgeRoleTransportGreenAudit
open NativeCanonicalEulerFusedHodgeThetaSourceOccurrenceGreen
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeCanonicalEulerThetaDuhamelEndpointCompletion
open NativeCanonicalEulerThetaDuhamelFiniteCutoff
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeFullScaleEulerThetaPencil
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-! ## Finite coefficient profiles with no zero witness -/

def canonicalFusedThetaDuhamelFiniteInteriorProfile
    (sigma tau : ℝ) (n : ℕ) :=
  finiteThetaDuhamelInteriorProfile (n : ℝ)
    (centeredSpectralParameter sigma tau) physicalHierarchyLogStep

def canonicalFusedThetaDuhamelFiniteEndpointProfile
    (sigma tau : ℝ) (n : ℕ) :=
  finiteThetaDuhamelEndpointProfile n
    (centeredSpectralParameter sigma tau) physicalHierarchyLogStep

theorem canonicalFusedThetaDuhamelFiniteProfile_partition
    (sigma tau : ℝ) (n : ℕ) :
    finiteThetaDuhamelScaleDefectProfile n
        (centeredSpectralParameter sigma tau) physicalHierarchyLogStep =
      canonicalFusedThetaDuhamelFiniteInteriorProfile sigma tau n +
        canonicalFusedThetaDuhamelFiniteEndpointProfile sigma tau n := by
  exact finiteThetaDuhamelScaleDefectProfile_eq_interior_add_endpoint
    n (centeredSpectralParameter sigma tau) physicalHierarchyLogStep

theorem canonicalFusedThetaDuhamelFiniteInteriorProfile_eq_old
    {sigma tau : ℝ} (n : ℕ) (hzero : nativeXiEEP sigma tau = 0) :
    canonicalFusedThetaDuhamelFiniteInteriorProfile sigma tau n =
      canonicalFusedThetaDuhamelInteriorProfile n hzero := by
  exact finiteThetaDuhamelInteriorProfile_eq_natural n
    (centeredSpectralParameter sigma tau) physicalHierarchyLogStep
    physicalHierarchyLogStep_pos.le
    (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)

theorem canonicalFusedThetaDuhamelFiniteEndpointProfile_eq_old
    {sigma tau : ℝ} (n : ℕ) (hzero : nativeXiEEP sigma tau = 0) :
    canonicalFusedThetaDuhamelFiniteEndpointProfile sigma tau n =
      canonicalFusedThetaDuhamelEndpointCollarProfile n hzero := by
  exact finiteThetaDuhamelEndpointProfile_eq_zeroSpecialized n
    (centeredSpectralParameter sigma tau) physicalHierarchyLogStep
    physicalHierarchyLogStep_pos.le
    (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)

/-! ## One same-current refined occurrence -/

def canonicalFusedThetaDuhamelFiniteInteriorOccurrence
    (sigma tau : ℝ) (n : ℕ) : ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
    (thetaProfileHatJ 1
      (canonicalFusedThetaDuhamelFiniteInteriorProfile sigma tau n))

def canonicalFusedThetaDuhamelFiniteEndpointOccurrence
    (sigma tau : ℝ) (n : ℕ) : ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
    (thetaProfileOccurrenceW 0
      (thetaProfileHatJ 0
        (canonicalFusedThetaDuhamelFiniteEndpointProfile sigma tau n)))

/-- The finite profile defect is the zero-free Duhamel scale defect.  This is
the earlier canonical calculation with its unused zero argument removed. -/
theorem fusedThetaProfileScaleDefect_canonical_eq_duhamelScaleDefect_zeroFree
    (sigma tau : ℝ) (n : ℕ) :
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
    cutoffThetaEnergyProfile, canonicalFusedHodgeThetaCutoffNat,
    NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff.toThetaCutoff,
    fusedCanonicalPhysicalScaleStep,
    fusedCanonicalPhysicalMellinMultiplier,
    cutoffCenteredParameter, finiteThetaDuhamelScaleDefectProfile]

theorem canonicalFusedThetaDuhamelFiniteOccurrence_partition
    (sigma tau : ℝ) (n : ℕ) :
    fusedRoleTransportScaleDefect
        (canonicalFusedHodgeThetaCutoffNat sigma tau n) 0
        fusedCanonicalPhysicalScaleStep
        (fusedCanonicalPhysicalMellinMultiplier
          (canonicalFusedHodgeThetaCutoffNat sigma tau n)) =
      canonicalFusedThetaDuhamelFiniteInteriorOccurrence sigma tau n +
        canonicalFusedThetaDuhamelFiniteEndpointOccurrence sigma tau n := by
  rw [fusedRoleTransportScaleDefect_eq_transport_uncoloured]
  rw [fusedUncolouredThetaScaleDefect_eq_hatJ]
  unfold canonicalFusedThetaDuhamelFiniteInteriorOccurrence
    canonicalFusedThetaDuhamelFiniteEndpointOccurrence
  rw [fusedThetaProfileScaleDefect_canonical_eq_duhamelScaleDefect_zeroFree]
  rw [canonicalFusedThetaDuhamelFiniteProfile_partition]
  rw [map_add, map_add]
  rfl

theorem canonicalFusedThetaDuhamelFiniteInteriorOccurrence_eq_old
    {sigma tau : ℝ} (n : ℕ) (hzero : nativeXiEEP sigma tau = 0) :
    canonicalFusedThetaDuhamelFiniteInteriorOccurrence sigma tau n =
      canonicalFusedThetaDuhamelInteriorOccurrence n hzero := by
  unfold canonicalFusedThetaDuhamelFiniteInteriorOccurrence
    canonicalFusedThetaDuhamelInteriorOccurrence
  rw [canonicalFusedThetaDuhamelFiniteInteriorProfile_eq_old n hzero]

theorem canonicalFusedThetaDuhamelFiniteEndpointOccurrence_eq_old
    {sigma tau : ℝ} (n : ℕ) (hzero : nativeXiEEP sigma tau = 0) :
    canonicalFusedThetaDuhamelFiniteEndpointOccurrence sigma tau n =
      canonicalFusedThetaDuhamelEndpointRoleOccurrence n hzero := by
  unfold canonicalFusedThetaDuhamelFiniteEndpointOccurrence
    canonicalFusedThetaDuhamelEndpointRoleOccurrence
    canonicalFusedThetaDuhamelEndpointCollarOccurrence
    canonicalFusedThetaDuhamelEndpointCollarHatState
  rw [canonicalFusedThetaDuhamelFiniteEndpointProfile_eq_old n hzero]

/-! ## Positive metric promotion, still before any zero -/

def canonicalFusedThetaDuhamelFinitePositiveScaleDefect
    (sigma tau : ℝ) (n : ℕ) : PositiveThetaProfileOccurrenceHilbert 0 :=
  fusedPositiveRoleTransportScaleDefect
    (canonicalFusedHodgeThetaCutoffNat sigma tau n)
    fusedCanonicalPhysicalScaleStep
    (fusedCanonicalPhysicalMellinMultiplier
      (canonicalFusedHodgeThetaCutoffNat sigma tau n))

def canonicalFusedThetaDuhamelFinitePositiveInterior
    (sigma tau : ℝ) (n : ℕ) : PositiveThetaProfileOccurrenceHilbert 0 :=
  positiveThetaProfileOccurrence 0
    (canonicalFusedThetaDuhamelFiniteInteriorOccurrence sigma tau n)

def canonicalFusedThetaDuhamelFinitePositiveEndpoint
    (sigma tau : ℝ) (n : ℕ) : PositiveThetaProfileOccurrenceHilbert 0 :=
  positiveThetaProfileOccurrence 0
    (canonicalFusedThetaDuhamelFiniteEndpointOccurrence sigma tau n)

theorem canonicalFusedThetaDuhamelFinitePositive_partition
    (sigma tau : ℝ) (n : ℕ) :
    canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n =
      canonicalFusedThetaDuhamelFinitePositiveInterior sigma tau n +
        canonicalFusedThetaDuhamelFinitePositiveEndpoint sigma tau n := by
  unfold canonicalFusedThetaDuhamelFinitePositiveScaleDefect
    fusedPositiveRoleTransportScaleDefect
    canonicalFusedThetaDuhamelFinitePositiveInterior
    canonicalFusedThetaDuhamelFinitePositiveEndpoint
  rw [canonicalFusedThetaDuhamelFiniteOccurrence_partition]
  exact positiveThetaProfileOccurrence_add 0 _ _

def canonicalFusedThetaDuhamelFinitePositiveBulkEnergy
    (sigma tau : ℝ) (n : ℕ) : ℝ :=
  2 * ‖canonicalFusedThetaDuhamelFinitePositiveInterior sigma tau n‖ ^ 2

def canonicalFusedThetaDuhamelFinitePositiveEndpointError
    (sigma tau : ℝ) (n : ℕ) : ℝ :=
  2 * ‖canonicalFusedThetaDuhamelFinitePositiveEndpoint sigma tau n‖ ^ 2 +
    4 * (inner ℂ
      (canonicalFusedThetaDuhamelFinitePositiveInterior sigma tau n)
      (canonicalFusedThetaDuhamelFinitePositiveEndpoint sigma tau n)).re

theorem canonicalFusedThetaDuhamelFinitePositiveBulkEnergy_nonnegative
    (sigma tau : ℝ) (n : ℕ) :
    0 ≤ canonicalFusedThetaDuhamelFinitePositiveBulkEnergy sigma tau n := by
  unfold canonicalFusedThetaDuhamelFinitePositiveBulkEnergy
  positivity

theorem two_norm_sq_finitePositiveScaleDefect_eq_bulk_add_endpoint
    (sigma tau : ℝ) (n : ℕ) :
    2 * ‖canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n‖ ^ 2 =
      canonicalFusedThetaDuhamelFinitePositiveBulkEnergy sigma tau n +
        canonicalFusedThetaDuhamelFinitePositiveEndpointError sigma tau n := by
  rw [canonicalFusedThetaDuhamelFinitePositive_partition]
  unfold canonicalFusedThetaDuhamelFinitePositiveBulkEnergy
    canonicalFusedThetaDuhamelFinitePositiveEndpointError
  rw [@norm_add_sq ℂ (PositiveThetaProfileOccurrenceHilbert 0) _ _ _]
  change _ = _ +
    (2 * ‖canonicalFusedThetaDuhamelFinitePositiveEndpoint sigma tau n‖ ^ 2 +
      4 * RCLike.re (inner ℂ
        (canonicalFusedThetaDuhamelFinitePositiveInterior sigma tau n)
        (canonicalFusedThetaDuhamelFinitePositiveEndpoint sigma tau n)))
  ring_nf

theorem canonicalFusedThetaDuhamelFinitePositiveBulkEnergy_eq_old
    {sigma tau : ℝ} (n : ℕ) (hzero : nativeXiEEP sigma tau = 0) :
    canonicalFusedThetaDuhamelFinitePositiveBulkEnergy sigma tau n =
      canonicalFusedThetaDuhamelPositiveBulkEnergy n hzero := by
  unfold canonicalFusedThetaDuhamelFinitePositiveBulkEnergy
    canonicalFusedThetaDuhamelPositiveBulkEnergy
    canonicalFusedThetaDuhamelFinitePositiveInterior
    canonicalFusedThetaDuhamelPositiveInteriorOccurrence
  rw [canonicalFusedThetaDuhamelFiniteInteriorOccurrence_eq_old n hzero]

theorem canonicalFusedThetaDuhamelFinitePositiveEndpointError_eq_old
    {sigma tau : ℝ} (n : ℕ) (hzero : nativeXiEEP sigma tau = 0) :
    canonicalFusedThetaDuhamelFinitePositiveEndpointError sigma tau n =
      canonicalFusedThetaDuhamelPositiveEndpointError n hzero := by
  unfold canonicalFusedThetaDuhamelFinitePositiveEndpointError
    canonicalFusedThetaDuhamelPositiveEndpointError
    canonicalFusedThetaDuhamelFinitePositiveInterior
    canonicalFusedThetaDuhamelFinitePositiveEndpoint
    canonicalFusedThetaDuhamelPositiveInteriorOccurrence
    canonicalFusedThetaDuhamelPositiveEndpointOccurrence
  rw [canonicalFusedThetaDuhamelFiniteInteriorOccurrence_eq_old n hzero,
    canonicalFusedThetaDuhamelFiniteEndpointOccurrence_eq_old n hzero]

end

end NativeCanonicalEulerFusedHodgeDuhamelFiniteCarrier
end AnalyticEEP
end HatHull
end EEPRH
