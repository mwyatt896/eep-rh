import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeFullThetaSourceOccurrenceGreen
import EEPRH.AnalyticEEP.NativeContinuousThetaCrossRoleBoundaryPort

/-!
# Cross-role theta-source occurrence Green block on the fused carrier

The detail-only and full-seed source candidates both split orthogonally from
the fused theta scale defect.  The first fails at the Hat refinement level;
the second fails at the continuous coefficient-role level.  This file makes
the required dependency inversion explicit: apply the already authenticated,
parameter-independent cross-role source injection to the theta source
profile **before** Hat synthesis and physical role transport.

The resulting source occurrence is carried by the same stationary `H` seed
and the same phase-5 physical segment as the canonical scale defect.  Its
finite physical incidence energy has an exact positive Gram form and retains
the cross-role source/normal correlation instead of erasing it.

This file does not identify that correlation with Xi, assume a zero, assert
a sign for the correlation, or state RH.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen

open MeasureTheory
open NativeCanonicalEulerFusedHodgeArithmeticScaleOccurrence
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeFullThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerFusedHodgeRoleTransportGreenAudit
open NativeCanonicalEulerFusedHodgeRoleTransportIncidenceGreen
open NativeCanonicalEulerFusedHodgeThetaSourceOccurrenceGreen
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCrossRoleBoundaryPort
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceSystemNode
open NativeProfileFaithfulHatThetaSynthesis
open NativeThetaProfileOccurrenceScaleAction
open MetaTile

noncomputable section

/-! ## Lift the authenticated finite-fibre cross-role map to the profile -/

/-- The finite-dimensional cross-role source injection as a bounded map. -/
def crossRoleSourceInjectionCLM :
    ContinuousThetaCAPCoefficientFiber →L[ℂ]
      ContinuousThetaCAPCoefficientFiber :=
  LinearMap.toContinuousLinearMap crossRoleSourceInjection

/-- Apply the same fixed cross-role injection at almost every logarithmic
scale. -/
def crossRoleSourceInjectionProfileCLM :
    ContinuousThetaCAPCoefficientHilbert →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  crossRoleSourceInjectionCLM.compLpL 2 volume

theorem crossRoleSourceInjectionProfileCLM_ae
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    crossRoleSourceInjectionProfileCLM profile =ᵐ[volume]
      fun x ↦ crossRoleSourceInjection (profile x) := by
  exact ContinuousLinearMap.coeFn_compLpL
    crossRoleSourceInjectionCLM profile

/-- The canonical theta source after its authenticated source-to-energy-role
routing. -/
def fusedCrossRoleThetaSourceProfile
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ContinuousThetaCAPCoefficientHilbert :=
  crossRoleSourceInjectionProfileCLM (fusedThetaSourceProfile cutoff)

/-! ## Same-occurrence synthesis and exact pairing -/

/-- The cross-role source is synthesized at the stationary `H` source slot
and transported onto the physical boundary role. -/
def fusedBoundaryRoleCrossRoleThetaSourceOccurrence
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
    (thetaSourceOccurrenceSeed (fusedCrossRoleThetaSourceProfile cutoff))

theorem norm_fusedBoundaryRoleCrossRoleThetaSourceOccurrence
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ‖fusedBoundaryRoleCrossRoleThetaSourceOccurrence cutoff‖ =
      ‖fusedCrossRoleThetaSourceProfile cutoff‖ := by
  unfold fusedBoundaryRoleCrossRoleThetaSourceOccurrence
  rw [(thetaProfileArithmeticScaleRoleTransport
    0 .archimedean .boundary).norm_map]
  exact norm_thetaSourceOccurrenceSeed _

/-- The cross-role occurrence pairing reduces exactly to a pairing on the
complete continuous profile carrier, with only the fixed Hat incidence
coefficient. -/
theorem inner_fusedRoleTransportScaleDefect_crossRoleSourceOccurrence
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    inner ℂ (fusedRoleTransportScaleDefect cutoff 0 a scalar)
        (fusedBoundaryRoleCrossRoleThetaSourceOccurrence cutoff) =
      (stationaryHSourceIncidenceCoefficient : ℂ) *
        inner ℂ (fusedThetaProfileScaleDefect cutoff a scalar)
          (fusedCrossRoleThetaSourceProfile cutoff) := by
  rw [fusedRoleTransportScaleDefect_eq_transport_uncoloured]
  unfold fusedBoundaryRoleCrossRoleThetaSourceOccurrence
  rw [(thetaProfileArithmeticScaleRoleTransport
    0 .archimedean .boundary).inner_map_map]
  rw [fusedUncolouredThetaScaleDefect_eq_hatJ]
  change
    inner ℂ
        (thetaProfileOccurrenceWCLM 0
          (thetaProfileHatJ 0
            (fusedThetaProfileScaleDefect cutoff a scalar)))
        (thetaSourceOccurrenceSeed
          (fusedCrossRoleThetaSourceProfile cutoff)) = _
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change
    inner ℂ
        (thetaProfileHatJ 0
          (fusedThetaProfileScaleDefect cutoff a scalar))
        (thetaProfileOccurrenceP 0
          (thetaSourceOccurrenceSeed
            (fusedCrossRoleThetaSourceProfile cutoff))) = _
  rw [thetaProfileOccurrenceP_sourceSeed]
  rw [inner_smul_right]
  unfold stationaryHSourceIncidenceCoefficient
  rw [(thetaProfileHatJ 0).inner_map_map]

/-! ## The cross-role physical incidence block -/

def fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    PhysicalRoleScaleCurrent (ThetaProfileOccurrenceHilbert 0)
  | .scale =>
      thetaProfileHatLogShiftEquiv 1 a
        (fusedArithmeticScaleOccurrence cutoff 0 .boundary)
  | .boundaryReturn =>
      scalar •
          thetaProfileArithmeticScaleRoleTransport 0 .collar .boundary
            (fusedArithmeticScaleOccurrence cutoff 0 .collar) +
        fusedBoundaryRoleCrossRoleThetaSourceOccurrence cutoff

def fusedCrossRoleThetaSourceNormalOccurrenceCorrelation
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) : ℝ :=
  4 * (inner ℂ
    (fusedRoleTransportScaleDefect cutoff 0 a scalar)
    (fusedBoundaryRoleCrossRoleThetaSourceOccurrence cutoff)).re

theorem fusedCrossRoleThetaSourceNormalOccurrenceCorrelation_eq_profile
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    fusedCrossRoleThetaSourceNormalOccurrenceCorrelation cutoff a scalar =
      4 * stationaryHSourceIncidenceCoefficient *
        (inner ℂ (fusedThetaProfileScaleDefect cutoff a scalar)
          (fusedCrossRoleThetaSourceProfile cutoff)).re := by
  unfold fusedCrossRoleThetaSourceNormalOccurrenceCorrelation
  rw [inner_fusedRoleTransportScaleDefect_crossRoleSourceOccurrence]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

theorem physicalIncidenceEnergy_fusedCrossRoleThetaSourceOccurrence_eq
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleIncidenceEnergy
        (fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
          cutoff a scalar) =
      2 * ‖fusedRoleTransportScaleDefect cutoff 0 a scalar -
        fusedBoundaryRoleCrossRoleThetaSourceOccurrence cutoff‖ ^ 2 := by
  have hnormal :
      fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
            cutoff a scalar .scale -
          fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
            cutoff a scalar .boundaryReturn =
        fusedRoleTransportScaleDefect cutoff 0 a scalar -
          fusedBoundaryRoleCrossRoleThetaSourceOccurrence cutoff := by
    unfold fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
      fusedRoleTransportScaleDefect
    module
  rw [physicalRoleScaleIncidenceEnergy_eq, hnormal]

set_option maxHeartbeats 1000000 in
/-- Exact finite Gram expansion retaining the authenticated cross-role
source/normal term. -/
theorem physicalIncidenceEnergy_fusedCrossRoleThetaSourceOccurrence_expansion
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleIncidenceEnergy
        (fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
          cutoff a scalar) =
      physicalRoleScaleIncidenceEnergy
          (fusedRoleTransportIncidenceCurrent cutoff 0 a scalar) +
        2 * ‖fusedCrossRoleThetaSourceProfile cutoff‖ ^ 2 -
        fusedCrossRoleThetaSourceNormalOccurrenceCorrelation
          cutoff a scalar := by
  rw [physicalIncidenceEnergy_fusedCrossRoleThetaSourceOccurrence_eq,
    physicalIncidenceEnergy_fusedRoleTransport_eq]
  unfold fusedCrossRoleThetaSourceNormalOccurrenceCorrelation
  rw [← norm_fusedBoundaryRoleCrossRoleThetaSourceOccurrence]
  simp only [pow_two]
  rw [norm_sub_mul_self (𝕜 := ℂ)]
  rw [RCLike.re_eq_complex_re]
  ring

theorem physicalIncidenceEnergy_fusedCrossRoleThetaSourceOccurrence_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    0 ≤ physicalRoleScaleIncidenceEnergy
      (fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
        cutoff a scalar) := by
  exact physicalRoleScaleIncidenceEnergy_nonnegative _

/-! ## Constructive checkpoint -/

structure FusedHodgeCrossRoleThetaSourceOccurrenceGreenCertificate : Prop where
  profileLift :
    ∀ profile : ContinuousThetaCAPCoefficientHilbert,
      crossRoleSourceInjectionProfileCLM profile =ᵐ[volume]
        fun x ↦ crossRoleSourceInjection (profile x)
  correlationFormula :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      fusedCrossRoleThetaSourceNormalOccurrenceCorrelation
          cutoff a scalar =
        4 * stationaryHSourceIncidenceCoefficient *
          (inner ℂ (fusedThetaProfileScaleDefect cutoff a scalar)
            (fusedCrossRoleThetaSourceProfile cutoff)).re
  exactPolarization :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      physicalRoleScaleIncidenceEnergy
          (fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
            cutoff a scalar) =
        physicalRoleScaleIncidenceEnergy
            (fusedRoleTransportIncidenceCurrent cutoff 0 a scalar) +
          2 * ‖fusedCrossRoleThetaSourceProfile cutoff‖ ^ 2 -
          fusedCrossRoleThetaSourceNormalOccurrenceCorrelation
            cutoff a scalar
  positive :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      0 ≤ physicalRoleScaleIncidenceEnergy
        (fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
          cutoff a scalar)

theorem fusedHodgeCrossRoleThetaSourceOccurrenceGreenCertificate :
    FusedHodgeCrossRoleThetaSourceOccurrenceGreenCertificate where
  profileLift := crossRoleSourceInjectionProfileCLM_ae
  correlationFormula :=
    fusedCrossRoleThetaSourceNormalOccurrenceCorrelation_eq_profile
  exactPolarization :=
    physicalIncidenceEnergy_fusedCrossRoleThetaSourceOccurrence_expansion
  positive :=
    physicalIncidenceEnergy_fusedCrossRoleThetaSourceOccurrence_nonnegative

end

end NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
end AnalyticEEP
end HatHull
end EEPRH
