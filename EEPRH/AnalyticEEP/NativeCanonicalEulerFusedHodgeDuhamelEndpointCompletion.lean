import EEPRH.AnalyticEEP.NativeCanonicalEulerThetaDuhamelEndpointCompletion
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeProfileXiCompletion
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaScaleMemoryColligation

/-!
# Duhamel endpoint completion on the corrected fused Hat carrier

The coefficient-level Duhamel calculation produces two exposed cutoff
collars.  This file specializes that construction to the native Hat
logarithmic step and transports the *whole two-channel profile* through the
authenticated Hat synthesis and one primitive occurrence refinement.

The finite partition used below is unconditional.  At a native Xi zero, the
independently proved theta asymptotics place its completed profile in `L²`;
the two endpoint collars then converge to zero in the coefficient, positive
CAP, Hat, and refined Hat-occurrence carriers.  No zero location, passivity,
critical-line law, admission predicate, or RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeDuhamelEndpointCompletion

open Filter Topology
open NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerThetaDuhamelEndpointCompletion
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeContinuousThetaCAPHilbertCarrier
open NativeFullScaleEulerThetaPencil
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-! ## Native specialization of the two collars -/

/-- The complete two-ended Duhamel collar at the unique physical Hat scale. -/
def canonicalFusedThetaDuhamelEndpointCollarProfile
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    ContinuousThetaCAPCoefficientHilbert :=
  finiteThetaDuhamelEndpointCollarProfile n
    (centeredSpectralParameter sigma tau)
    physicalHierarchyLogStep
    (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)

/-- The complete two-ended collar disappears in the native coefficient
profile. -/
theorem canonicalFusedThetaDuhamelEndpointCollarProfile_tendsto_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        canonicalFusedThetaDuhamelEndpointCollarProfile n hzero)
      atTop (nhds 0) := by
  exact finiteThetaDuhamelEndpointCollarProfile_tendsto_zero
    (centeredSpectralParameter sigma tau)
    physicalHierarchyLogStep
    (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)

theorem norm_canonicalFusedThetaDuhamelEndpointCollarProfile_tendsto_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        ‖canonicalFusedThetaDuhamelEndpointCollarProfile n hzero‖)
      atTop (nhds 0) := by
  exact norm_finiteThetaDuhamelEndpointCollarProfile_tendsto_zero
    (centeredSpectralParameter sigma tau)
    physicalHierarchyLogStep
    (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)

/-! ## Transport through the positive CAP and Hat occurrence carriers -/

/-- The same endpoint collar after the fixed positive chiral CAP embedding. -/
def canonicalFusedThetaDuhamelPositiveEndpointCollarProfile
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    ContinuousThetaCAPPositiveHilbert :=
  continuousThetaCAPPositiveEmbedding
    (canonicalFusedThetaDuhamelEndpointCollarProfile n hzero)

theorem canonicalFusedThetaDuhamelPositiveEndpointCollarProfile_tendsto_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        canonicalFusedThetaDuhamelPositiveEndpointCollarProfile n hzero)
      atTop (nhds 0) := by
  change Tendsto
    (continuousThetaCAPPositiveEmbedding ∘
      fun n : ℕ => canonicalFusedThetaDuhamelEndpointCollarProfile n hzero)
    atTop (nhds 0)
  simpa using
    ((continuousThetaCAPPositiveEmbedding.continuous.tendsto 0).comp
      (canonicalFusedThetaDuhamelEndpointCollarProfile_tendsto_zero hzero))

/-- The same full profile inserted at an arbitrary authenticated Hat depth. -/
def canonicalFusedThetaDuhamelEndpointCollarHatState
    (depth : ℕ) {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    ThetaProfileHatHilbert depth :=
  thetaProfileHatJ depth
    (canonicalFusedThetaDuhamelEndpointCollarProfile n hzero)

@[simp]
theorem norm_canonicalFusedThetaDuhamelEndpointCollarHatState
    (depth : ℕ) {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    ‖canonicalFusedThetaDuhamelEndpointCollarHatState depth n hzero‖ =
      ‖canonicalFusedThetaDuhamelEndpointCollarProfile n hzero‖ := by
  exact norm_thetaProfileHatJ depth _

theorem canonicalFusedThetaDuhamelEndpointCollarHatState_tendsto_zero
    (depth : ℕ) {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        canonicalFusedThetaDuhamelEndpointCollarHatState depth n hzero)
      atTop (nhds 0) := by
  change Tendsto
    (thetaProfileHatJ depth ∘
      fun n : ℕ => canonicalFusedThetaDuhamelEndpointCollarProfile n hzero)
    atTop (nhds 0)
  simpa using
    (((thetaProfileHatJ depth).continuous.tendsto 0).comp
      (canonicalFusedThetaDuhamelEndpointCollarProfile_tendsto_zero hzero))

/-- One primitive occurrence refinement of the same collar.  This is the
carrier used by the finite role-coloured Green census; no conditional
expectation is taken. -/
def canonicalFusedThetaDuhamelEndpointCollarOccurrence
    (depth : ℕ) {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    ThetaProfileOccurrenceHilbert depth :=
  thetaProfileOccurrenceW depth
    (canonicalFusedThetaDuhamelEndpointCollarHatState depth n hzero)

@[simp]
theorem norm_canonicalFusedThetaDuhamelEndpointCollarOccurrence
    (depth : ℕ) {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    ‖canonicalFusedThetaDuhamelEndpointCollarOccurrence depth n hzero‖ =
      ‖canonicalFusedThetaDuhamelEndpointCollarProfile n hzero‖ := by
  rw [canonicalFusedThetaDuhamelEndpointCollarOccurrence,
    norm_thetaProfileOccurrenceW,
    norm_canonicalFusedThetaDuhamelEndpointCollarHatState]

theorem canonicalFusedThetaDuhamelEndpointCollarOccurrence_tendsto_zero
    (depth : ℕ) {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        canonicalFusedThetaDuhamelEndpointCollarOccurrence depth n hzero)
      atTop (nhds 0) := by
  change Tendsto
    (thetaProfileOccurrenceW depth ∘
      fun n : ℕ =>
        canonicalFusedThetaDuhamelEndpointCollarHatState depth n hzero)
    atTop (nhds 0)
  simpa using
    (((thetaProfileOccurrenceW depth).continuous.tendsto 0).comp
      (canonicalFusedThetaDuhamelEndpointCollarHatState_tendsto_zero
        depth hzero))

/-- Machine-checkable checkpoint: the corrected finite Duhamel collar is
the same vanishing state in the analytic, positive-CAP, Hat, and refined
Hat-occurrence views. -/
structure FusedHodgeDuhamelEndpointCompletionCertificate : Prop where
  coefficientTail :
    ∀ {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0),
      Tendsto
        (fun n : ℕ =>
          canonicalFusedThetaDuhamelEndpointCollarProfile n hzero)
        atTop (nhds 0)
  positiveCAPTail :
    ∀ {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0),
      Tendsto
        (fun n : ℕ =>
          canonicalFusedThetaDuhamelPositiveEndpointCollarProfile n hzero)
        atTop (nhds 0)
  hatTail :
    ∀ (depth : ℕ) {sigma tau : ℝ}
      (hzero : nativeXiEEP sigma tau = 0),
      Tendsto
        (fun n : ℕ =>
          canonicalFusedThetaDuhamelEndpointCollarHatState depth n hzero)
        atTop (nhds 0)
  occurrenceTail :
    ∀ (depth : ℕ) {sigma tau : ℝ}
      (hzero : nativeXiEEP sigma tau = 0),
      Tendsto
        (fun n : ℕ =>
          canonicalFusedThetaDuhamelEndpointCollarOccurrence depth n hzero)
        atTop (nhds 0)

theorem fusedHodgeDuhamelEndpointCompletionCertificate :
    FusedHodgeDuhamelEndpointCompletionCertificate where
  coefficientTail :=
    canonicalFusedThetaDuhamelEndpointCollarProfile_tendsto_zero
  positiveCAPTail :=
    canonicalFusedThetaDuhamelPositiveEndpointCollarProfile_tendsto_zero
  hatTail := canonicalFusedThetaDuhamelEndpointCollarHatState_tendsto_zero
  occurrenceTail :=
    canonicalFusedThetaDuhamelEndpointCollarOccurrence_tendsto_zero

end

end NativeCanonicalEulerFusedHodgeDuhamelEndpointCompletion
end AnalyticEEP
end HatHull
end EEPRH
