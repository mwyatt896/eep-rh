import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeChiralXiGreenIdentification

/-!
# Positive occurrence realization of the chiral Xi Green seam

The symmetric cross-role source port measures the sum of the lower and upper
theta channels and therefore belongs to hierarchy storage.  The exterior Xi
seam is the antisymmetric channel.  This file lifts that corrected chiral
Hodge port through the *same* fused Hat occurrence carrier, physical
arithmetic-role transport, and positive CAP metric used by the canonical
Euler scale defect.

The main finite theorem identifies the resulting occurrence correlation with
the integral of the concrete chiral Green boundary form.  At a native Xi zero
that integral, and hence the full positive occurrence correlation, vanishes.
No zero location, admission, critical-line statement, or RH premise is used.

This is the exterior-boundary half of the finite Hodge decomposition.  The
separate symmetric source/storage contribution must still be identified as a
telescoping hierarchy difference before positivity can yield the terminal
scale inequality.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgePositiveChiralXiOccurrenceGreen

open MeasureTheory Set
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeChiralXiGreenIdentification
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeFullThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgePositiveOccurrenceProfileReduction
open NativeCanonicalEulerFusedHodgePositiveProfileGreenIdentification
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerFusedHodgeRoleTransportGreenAudit
open NativeCanonicalEulerFusedHodgeThetaSourceOccurrenceGreen
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeContinuousThetaCAPHilbertCarrier
open NativeChiralCAPFiberHilbertLift
open NativeHedenmalmThetaGaugeCandidate
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeProfileFaithfulHatThetaSourceSystemNode
open NativeProfileFaithfulHatThetaSynthesis
open MetaTile

noncomputable section

/-! ## Lift the chiral Hodge port to the continuous profile -/

/-- The orientation-sensitive source injection as a bounded fibre map. -/
def chiralHodgeSourceInjectionCLM :
    ContinuousThetaCAPCoefficientFiber →L[ℂ]
      ContinuousThetaCAPCoefficientFiber :=
  LinearMap.toContinuousLinearMap chiralHodgeSourceInjection

/-- Apply the fixed Hodge-star source injection at every logarithmic scale. -/
def chiralHodgeSourceInjectionProfileCLM :
    ContinuousThetaCAPCoefficientHilbert →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  chiralHodgeSourceInjectionCLM.compLpL 2 volume

theorem chiralHodgeSourceInjectionProfileCLM_ae
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    chiralHodgeSourceInjectionProfileCLM profile =ᵐ[volume]
      fun x ↦ chiralHodgeSourceInjection (profile x) := by
  exact ContinuousLinearMap.coeFn_compLpL
    chiralHodgeSourceInjectionCLM profile

/-- The canonical theta source after orientation-sensitive Hodge routing. -/
def fusedChiralHodgeThetaSourceProfile
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ContinuousThetaCAPCoefficientHilbert :=
  chiralHodgeSourceInjectionProfileCLM (fusedThetaSourceProfile cutoff)

theorem fusedChiralHodgeThetaSourceProfile_ae
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedChiralHodgeThetaSourceProfile cutoff =ᵐ[volume]
      fun x => chiralHodgeSourceInjection
        (thetaKernelSourceCutoffFunction cutoff.radius x) := by
  filter_upwards [
      chiralHodgeSourceInjectionProfileCLM_ae
        (fusedThetaSourceProfile cutoff),
      fusedThetaSourceProfile_ae cutoff] with x hinjection hsource
  unfold fusedChiralHodgeThetaSourceProfile
  rw [hinjection, hsource]

/-! ## Same physical Hat occurrence and role transport -/

/-- The chiral source occupies the same stationary `H` occurrence and is
transported by the same authenticated collar-to-boundary role map. -/
def fusedBoundaryRoleChiralHodgeThetaSourceOccurrence
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
    (thetaSourceOccurrenceSeed (fusedChiralHodgeThetaSourceProfile cutoff))

/-- Positive CAP promotion is performed occurrence by occurrence, so no Hat
address or chiral channel is discarded. -/
def fusedPositiveBoundaryRoleChiralHodgeThetaSourceOccurrence
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  positiveThetaProfileOccurrence 0
    (fusedBoundaryRoleChiralHodgeThetaSourceOccurrence cutoff)

/-- The full occurrence pairing reduces to the positive continuous-profile
pairing with only the authenticated stationary-H incidence coefficient. -/
theorem inner_fusedPositiveRoleTransportScaleDefect_chiralHodgeSourceOccurrence
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    inner ℂ
        (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
        (fusedPositiveBoundaryRoleChiralHodgeThetaSourceOccurrence cutoff) =
      (stationaryHSourceIncidenceCoefficient : ℂ) *
        inner ℂ
          (continuousThetaCAPPositiveEmbedding
            (fusedThetaProfileScaleDefect cutoff a scalar))
          (continuousThetaCAPPositiveEmbedding
            (fusedChiralHodgeThetaSourceProfile cutoff)) := by
  unfold fusedPositiveRoleTransportScaleDefect
    fusedPositiveBoundaryRoleChiralHodgeThetaSourceOccurrence
    fusedBoundaryRoleChiralHodgeThetaSourceOccurrence
  rw [fusedRoleTransportScaleDefect_eq_transport_uncoloured]
  rw [inner_positiveOccurrence_roleTransport]
  rw [fusedUncolouredThetaScaleDefect_eq_hatJ]
  change
    inner ℂ
        (positiveThetaProfileOccurrence 0
          (thetaProfileOccurrenceW 0
            (thetaProfileHatJ 0
              (fusedThetaProfileScaleDefect cutoff a scalar))))
        (positiveThetaProfileOccurrence 0
          (thetaSourceOccurrenceSeed
            (fusedChiralHodgeThetaSourceProfile cutoff))) = _
  exact inner_positiveOccurrence_refine_sourceSeed _ _

/-! ## Pointwise positive pairing and concrete Green integral -/

/-- The real positive pairing is exactly the orientation-sensitive Green
boundary form. -/
theorem positivePairing_fusedThetaDefect_chiralHodgeSource_eq_green
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) (x : ℝ) :
    (inner ℂ
      (continuousThetaCAPPositiveFiberCLM
        (fusedThetaScaleDefectFunction cutoff a scalar x))
      (continuousThetaCAPPositiveFiberCLM
        (chiralHodgeSourceInjection
          (thetaKernelSourceCutoffFunction cutoff.radius x)))).re =
      (chiralHodgeBoundaryGreenForm
        (thetaKernelSourceCutoffFunction cutoff.radius x)
        (fusedThetaScaleDefectFunction cutoff a scalar x)).re := by
  have hgreen := chiralHodgeSourceInjection_green_eq_boundaryGreenForm
    (thetaKernelSourceCutoffFunction cutoff.radius x)
    (fusedThetaScaleDefectFunction cutoff a scalar x)
  simp only [
    eraseThetaSourceCoefficientFiber_thetaKernelSourceCutoffFunction,
    eraseThetaSourceCoefficientFiber_fusedThetaScaleDefectFunction,
    map_zero, inner_zero_left, sub_zero] at hgreen
  change
    (inner ℂ
      (capFiberPositiveEmbedding ContinuousThetaRoleFiber
        (fusedThetaScaleDefectFunction cutoff a scalar x))
      (capFiberPositiveEmbedding ContinuousThetaRoleFiber
        (chiralHodgeSourceInjection
          (thetaKernelSourceCutoffFunction cutoff.radius x)))).re = _
  rw [← inner_conj_symm]
  rw [Complex.conj_re, hgreen]

/-- Concrete finite chiral Xi exterior response. -/
def fusedChiralHodgeThetaGreenIntegral
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) : ℝ :=
  ∫ x : ℝ,
    (chiralHodgeBoundaryGreenForm
      (thetaKernelSourceCutoffFunction cutoff.radius x)
      (fusedThetaScaleDefectFunction cutoff a scalar x)).re

/-- The positive profile correlation equals the concrete chiral Green
integral before any zero is inspected. -/
theorem positiveProfileChiralCorrelation_eq_greenIntegral
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    (inner ℂ
      (continuousThetaCAPPositiveEmbedding
        (fusedThetaProfileScaleDefect cutoff a scalar))
      (continuousThetaCAPPositiveEmbedding
        (fusedChiralHodgeThetaSourceProfile cutoff))).re =
      fusedChiralHodgeThetaGreenIntegral cutoff a scalar := by
  rw [MeasureTheory.L2.inner_def]
  have hintegrable := MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
    (continuousThetaCAPPositiveEmbedding
      (fusedThetaProfileScaleDefect cutoff a scalar))
    (continuousThetaCAPPositiveEmbedding
      (fusedChiralHodgeThetaSourceProfile cutoff))
  change
    RCLike.re
      (∫ x : ℝ,
        inner ℂ
          ((continuousThetaCAPPositiveEmbedding
            (fusedThetaProfileScaleDefect cutoff a scalar)) x)
          ((continuousThetaCAPPositiveEmbedding
            (fusedChiralHodgeThetaSourceProfile cutoff)) x)) = _
  rw [← integral_re hintegrable]
  unfold fusedChiralHodgeThetaGreenIntegral
  apply integral_congr_ae
  filter_upwards [
      continuousThetaCAPPositiveEmbedding_ae
        (fusedThetaProfileScaleDefect cutoff a scalar),
      continuousThetaCAPPositiveEmbedding_ae
        (fusedChiralHodgeThetaSourceProfile cutoff),
      fusedThetaProfileScaleDefect_ae cutoff a scalar,
      fusedChiralHodgeThetaSourceProfile_ae cutoff] with
      x hpositiveDefect hpositiveSource hdefect hsource
  rw [hpositiveDefect, hpositiveSource, hdefect, hsource]
  exact positivePairing_fusedThetaDefect_chiralHodgeSource_eq_green
    cutoff a scalar x

/-- The real occurrence-level correlation is the finite chiral Green
integral multiplied only by the fixed positive Hat incidence coefficient. -/
theorem re_inner_fusedPositiveRoleTransportScaleDefect_chiralHodgeSourceOccurrence
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    (inner ℂ
        (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
        (fusedPositiveBoundaryRoleChiralHodgeThetaSourceOccurrence cutoff)).re =
      stationaryHSourceIncidenceCoefficient *
        fusedChiralHodgeThetaGreenIntegral cutoff a scalar := by
  rw [
    inner_fusedPositiveRoleTransportScaleDefect_chiralHodgeSourceOccurrence]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [positiveProfileChiralCorrelation_eq_greenIntegral]

/-! ## Native Xi zero closes the full fused exterior correlation -/

theorem fusedChiralHodgeThetaGreenIntegral_eq_zero_of_nativeXi
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ)
    (hzero : centeredXiEEP
      (cutoffCenteredParameter cutoff.toThetaCutoff) = 0) :
    fusedChiralHodgeThetaGreenIntegral cutoff a scalar = 0 := by
  exact integral_chiralHodgeGreen_fusedThetaScaleDefect_eq_zero_of_nativeXi
    cutoff a scalar hzero

/-- Xi closure now reaches the positive, role-labelled, occurrence-faithful
Hat carrier rather than only a scalar or coefficient-level readout. -/
theorem re_inner_fusedPositiveRoleTransportScaleDefect_chiralHodgeSourceOccurrence_eq_zero_of_nativeXi
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ)
    (hzero : centeredXiEEP
      (cutoffCenteredParameter cutoff.toThetaCutoff) = 0) :
    (inner ℂ
        (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
        (fusedPositiveBoundaryRoleChiralHodgeThetaSourceOccurrence cutoff)).re =
      0 := by
  rw [
    re_inner_fusedPositiveRoleTransportScaleDefect_chiralHodgeSourceOccurrence,
    fusedChiralHodgeThetaGreenIntegral_eq_zero_of_nativeXi
      cutoff a scalar hzero,
    mul_zero]

/-! ## Constructive checkpoint -/

structure FusedHodgePositiveChiralXiOccurrenceGreenCertificate : Prop where
  finiteIdentification :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      (inner ℂ
          (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
          (fusedPositiveBoundaryRoleChiralHodgeThetaSourceOccurrence
            cutoff)).re =
        stationaryHSourceIncidenceCoefficient *
          fusedChiralHodgeThetaGreenIntegral cutoff a scalar
  xiClosure :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      centeredXiEEP (cutoffCenteredParameter cutoff.toThetaCutoff) = 0 →
      (inner ℂ
          (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
          (fusedPositiveBoundaryRoleChiralHodgeThetaSourceOccurrence
            cutoff)).re = 0

theorem fusedHodgePositiveChiralXiOccurrenceGreenCertificate :
    FusedHodgePositiveChiralXiOccurrenceGreenCertificate where
  finiteIdentification :=
    re_inner_fusedPositiveRoleTransportScaleDefect_chiralHodgeSourceOccurrence
  xiClosure :=
    re_inner_fusedPositiveRoleTransportScaleDefect_chiralHodgeSourceOccurrence_eq_zero_of_nativeXi

end

end NativeCanonicalEulerFusedHodgePositiveChiralXiOccurrenceGreen
end AnalyticEEP
end HatHull
end EEPRH
