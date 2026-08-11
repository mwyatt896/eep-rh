import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelSameCurrentOccurrence
import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary

/-!
# Positive Duhamel bulk and the exact remaining physical Stokes target

The corrected fused carrier now has an exact finite affine-source partition:
the physical role-transport defect is the interval Duhamel memory plus the
two exposed endpoint collars.  This file promotes that equality occurrence
by occurrence into the already constructed positive CAP metric.

The resulting norm polarization separates a nonnegative Duhamel bulk from
an explicit endpoint error.  At a native Xi zero the endpoint error tends to
zero.  The sole residual left visible here is the comparison between this
positive Duhamel bulk and the independently authenticated physical
Fold/return Green boundary.

No equality of that residual with zero is assumed or asserted.  In
particular this file does not insert passivity, a critical-line statement,
or RH through a definition.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget

open Filter Topology
open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeDuhamelSameCurrentOccurrence
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
open NativeCanonicalEulerThetaDuhamelEndpointCompletion
open NativeContinuousThetaCAPHilbertCarrier
open NativeFullScaleEulerThetaPencil
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-! ## A continuous occurrence-wise positive CAP lift -/

/-- The occurrence-wise positive CAP promotion as one continuous linear map.
This packages the pointwise definition already used by the finite positive
Green block and makes completion transport available without a new carrier. -/
def positiveThetaProfileOccurrenceCLM
    (depth : ℕ) :
    ThetaProfileOccurrenceHilbert depth →L[ℂ]
      PositiveThetaProfileOccurrenceHilbert depth :=
  (PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : hierarchySystem.LegalPatch depth.succ.succ =>
        ContinuousThetaCAPPositiveHilbert)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun occurrence =>
      continuousThetaCAPPositiveEmbedding.comp
        (PiLp.proj 2
          (fun _ : hierarchySystem.LegalPatch depth.succ.succ =>
            ContinuousThetaCAPCoefficientHilbert)
          occurrence))

@[simp]
theorem positiveThetaProfileOccurrenceCLM_apply
    (depth : ℕ) (state : ThetaProfileOccurrenceHilbert depth) :
    positiveThetaProfileOccurrenceCLM depth state =
      positiveThetaProfileOccurrence depth state := by
  apply PiLp.ext
  intro occurrence
  simp [positiveThetaProfileOccurrenceCLM,
    positiveThetaProfileOccurrence]

/-! ## The positive Duhamel partition on one fused occurrence -/

def canonicalFusedThetaDuhamelPositiveScaleDefect
    {sigma tau : ℝ} (n : ℕ)
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  fusedPositiveRoleTransportScaleDefect
    (canonicalFusedHodgeThetaCutoffNat sigma tau n)
    fusedCanonicalPhysicalScaleStep
    (fusedCanonicalPhysicalMellinMultiplier
      (canonicalFusedHodgeThetaCutoffNat sigma tau n))

def canonicalFusedThetaDuhamelPositiveInteriorOccurrence
    {sigma tau : ℝ} (n : ℕ)
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  positiveThetaProfileOccurrence 0
    (canonicalFusedThetaDuhamelInteriorOccurrence n hzero)

def canonicalFusedThetaDuhamelPositiveEndpointOccurrence
    {sigma tau : ℝ} (n : ℕ)
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  positiveThetaProfileOccurrence 0
    (canonicalFusedThetaDuhamelEndpointRoleOccurrence n hzero)

/-- The same-current affine-source partition survives the positive CAP
metric promotion occurrence by occurrence. -/
theorem canonicalFusedThetaDuhamelPositiveScaleDefect_eq_interior_add_endpoint
    {sigma tau : ℝ} (n : ℕ)
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    canonicalFusedThetaDuhamelPositiveScaleDefect n hzero =
      canonicalFusedThetaDuhamelPositiveInteriorOccurrence n hzero +
        canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero := by
  unfold canonicalFusedThetaDuhamelPositiveScaleDefect
    fusedPositiveRoleTransportScaleDefect
    canonicalFusedThetaDuhamelPositiveInteriorOccurrence
    canonicalFusedThetaDuhamelPositiveEndpointOccurrence
  rw [fusedRoleTransportScaleDefect_eq_duhamelInterior_add_endpoint n hzero]
  exact positiveThetaProfileOccurrence_add 0 _ _

/-! ## Positive bulk and explicit endpoint error -/

/-- Positive physical-metric energy of the interval Duhamel memory. -/
def canonicalFusedThetaDuhamelPositiveBulkEnergy
    {sigma tau : ℝ} (n : ℕ)
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) : ℝ :=
  2 * ‖canonicalFusedThetaDuhamelPositiveInteriorOccurrence n hzero‖ ^ 2

theorem canonicalFusedThetaDuhamelPositiveBulkEnergy_nonnegative
    {sigma tau : ℝ} (n : ℕ)
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    0 ≤ canonicalFusedThetaDuhamelPositiveBulkEnergy n hzero := by
  unfold canonicalFusedThetaDuhamelPositiveBulkEnergy
  positivity

/-- The exact polarization correction contributed by the two exposed
endpoint collars.  It is named rather than discarded. -/
def canonicalFusedThetaDuhamelPositiveEndpointError
    {sigma tau : ℝ} (n : ℕ)
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) : ℝ :=
  2 * ‖canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero‖ ^ 2 +
    4 * (inner ℂ
      (canonicalFusedThetaDuhamelPositiveInteriorOccurrence n hzero)
      (canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero)).re

/-- Exact finite positive-metric polarization.  This is a proved identity,
not a boundary-condition hypothesis. -/
theorem two_norm_sq_positiveScaleDefect_eq_bulk_add_endpointError
    {sigma tau : ℝ} (n : ℕ)
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    2 * ‖canonicalFusedThetaDuhamelPositiveScaleDefect n hzero‖ ^ 2 =
      canonicalFusedThetaDuhamelPositiveBulkEnergy n hzero +
        canonicalFusedThetaDuhamelPositiveEndpointError n hzero := by
  rw [canonicalFusedThetaDuhamelPositiveScaleDefect_eq_interior_add_endpoint]
  unfold canonicalFusedThetaDuhamelPositiveBulkEnergy
    canonicalFusedThetaDuhamelPositiveEndpointError
  rw [@norm_add_sq ℂ
    (PositiveThetaProfileOccurrenceHilbert 0) _ _ _]
  change _ = _ +
    (2 * ‖canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero‖ ^ 2 +
      4 * RCLike.re (inner ℂ
        (canonicalFusedThetaDuhamelPositiveInteriorOccurrence n hzero)
        (canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero)))
  ring_nf

/-! ## Completion of the positive endpoint error -/

theorem canonicalFusedThetaDuhamelPositiveEndpointOccurrence_tendsto_zero
    {sigma tau : ℝ}
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero)
      atTop (nhds 0) := by
  have hlimit :=
    (((positiveThetaProfileOccurrenceCLM 0).continuous.tendsto 0).comp
      (canonicalFusedThetaDuhamelEndpointRoleOccurrence_tendsto_zero hzero))
  change Tendsto
    (fun n : ℕ =>
      positiveThetaProfileOccurrenceCLM 0
        (canonicalFusedThetaDuhamelEndpointRoleOccurrence n hzero))
    atTop (nhds ((positiveThetaProfileOccurrenceCLM 0) 0)) at hlimit
  simpa only [canonicalFusedThetaDuhamelPositiveEndpointOccurrence,
    positiveThetaProfileOccurrenceCLM_apply,
    ContinuousLinearMap.map_zero] using hlimit

/-- Completed Duhamel memory on the same physical occurrence. -/
def canonicalFusedThetaDuhamelCompletedInteriorOccurrence
    {sigma tau : ℝ}
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
    (thetaProfileHatJ 1
      (completedThetaDuhamelMemoryProfile
        (NativeCenteredThetaGaugePencil.centeredSpectralParameter sigma tau)
        NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection.physicalHierarchyLogStep
        (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)))

def canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence
    {sigma tau : ℝ}
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  positiveThetaProfileOccurrence 0
    (canonicalFusedThetaDuhamelCompletedInteriorOccurrence hzero)

theorem canonicalFusedThetaDuhamelInteriorOccurrence_tendsto
    {sigma tau : ℝ}
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ => canonicalFusedThetaDuhamelInteriorOccurrence n hzero)
      atTop
      (nhds (canonicalFusedThetaDuhamelCompletedInteriorOccurrence hzero)) := by
  have hprofile := thetaDuhamelNaturalInteriorProfile_tendsto
    (NativeCenteredThetaGaugePencil.centeredSpectralParameter sigma tau)
    NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection.physicalHierarchyLogStep
    (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)
  have hhat :=
    ((thetaProfileHatJ 1).continuous.tendsto
      (completedThetaDuhamelMemoryProfile
        (NativeCenteredThetaGaugePencil.centeredSpectralParameter sigma tau)
        NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection.physicalHierarchyLogStep
        (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero))).comp hprofile
  exact
    ((thetaProfileArithmeticScaleRoleTransport
        0 .archimedean .boundary).continuous.tendsto _).comp hhat

theorem canonicalFusedThetaDuhamelPositiveInteriorOccurrence_tendsto
    {sigma tau : ℝ}
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        canonicalFusedThetaDuhamelPositiveInteriorOccurrence n hzero)
      atTop
      (nhds
        (canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence
          hzero)) := by
  have hlimit :=
    ((positiveThetaProfileOccurrenceCLM 0).continuous.tendsto _).comp
      (canonicalFusedThetaDuhamelInteriorOccurrence_tendsto hzero)
  change Tendsto
    (fun n : ℕ =>
      positiveThetaProfileOccurrenceCLM 0
        (canonicalFusedThetaDuhamelInteriorOccurrence n hzero))
    atTop
    (nhds
      ((positiveThetaProfileOccurrenceCLM 0)
        (canonicalFusedThetaDuhamelCompletedInteriorOccurrence hzero))) at hlimit
  simpa only [canonicalFusedThetaDuhamelPositiveInteriorOccurrence,
    canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence,
    positiveThetaProfileOccurrenceCLM_apply] using hlimit

theorem canonicalFusedThetaDuhamelPositiveEndpointError_tendsto_zero
    {sigma tau : ℝ}
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        canonicalFusedThetaDuhamelPositiveEndpointError n hzero)
      atTop (nhds 0) := by
  have hendpoint :=
    canonicalFusedThetaDuhamelPositiveEndpointOccurrence_tendsto_zero hzero
  have hinterior :=
    canonicalFusedThetaDuhamelPositiveInteriorOccurrence_tendsto hzero
  have hendpointNormSq : Tendsto
      (fun n : ℕ =>
        ‖canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero‖ ^ 2)
      atTop (nhds 0) := by
    simpa using hendpoint.norm.pow 2
  have hinner := Filter.Tendsto.inner (𝕜 := ℂ) hinterior hendpoint
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hinner
  unfold canonicalFusedThetaDuhamelPositiveEndpointError
  simpa using
    (Filter.Tendsto.const_mul 2 hendpointNormSq).add
      (Filter.Tendsto.const_mul 4 hre)

/-! ## The one remaining physical comparison -/

/-- The exact remaining finite residual.  Its first term is the authenticated
physical Fold/return boundary; its second term is the positive Duhamel bulk
on the same fused occurrence.  The endpoint polarization is explicit and is
already proved to vanish after completion. -/
def canonicalFusedThetaDuhamelPhysicalStokesResidual
    {sigma tau : ℝ} (n : ℕ)
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) : ℝ :=
  carrierPhysicalRoleScaleIncidenceGreenPairing
      (NativeCanonicalEulerTileCarrier.canonicalCarrier sigma tau) -
    (canonicalFusedThetaDuhamelPositiveBulkEnergy n hzero +
      canonicalFusedThetaDuhamelPositiveEndpointError n hzero)

theorem canonicalFusedThetaDuhamelPhysicalStokesResidual_eq_zero_iff
    {sigma tau : ℝ} (n : ℕ)
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    canonicalFusedThetaDuhamelPhysicalStokesResidual n hzero = 0 ↔
      carrierPhysicalRoleScaleIncidenceGreenPairing
          (NativeCanonicalEulerTileCarrier.canonicalCarrier sigma tau) =
        canonicalFusedThetaDuhamelPositiveBulkEnergy n hzero +
          canonicalFusedThetaDuhamelPositiveEndpointError n hzero := by
  unfold canonicalFusedThetaDuhamelPhysicalStokesResidual
  exact sub_eq_zero

end

end NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
end AnalyticEEP
end HatHull
end EEPRH
