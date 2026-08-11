import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgePositiveChiralXiOccurrenceGreen
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceMemoryHilbert

/-!
# Symmetric/antisymmetric source-channel decomposition on the fused carrier

The earlier same-sign cross-role source port and the corrected opposite-sign
chiral port are complementary Hodge channels of one theta source.  This file
makes that statement exact before any Green--Stokes or spectral argument.

The decomposition is carried through three levels without coarsening:

* the finite two-channel CAP coefficient fibre;
* the continuous logarithmic-scale profile; and
* the authenticated stationary-`H`, collar-to-boundary occurrence.

The antisymmetric channel is already identified with the Xi exterior seam.
The symmetric channel is exposed here as a distinct positive source channel;
this file deliberately does not call its energy a telescoping hierarchy
storage until a finite source-companion recurrence proves that fact.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeSourceChannelDecomposition

open MeasureTheory
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeChiralXiGreenIdentification
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgePositiveChiralXiOccurrenceGreen
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgePositiveProfileGreenIdentification
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCrossRoleBoundaryPort
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceMemoryHilbert
open NativeProfileFaithfulHatThetaSourceSystemNode
open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-! ## Finite coefficient-fibre Hodge projectors -/

/-- Lower-oriented component of the source-to-energy-role injection. -/
def lowerHodgeSourceInjection :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPCoefficientFiber :=
  (2 : ℂ)⁻¹ • (crossRoleSourceInjection + chiralHodgeSourceInjection)

/-- Upper-oriented component of the source-to-energy-role injection. -/
def upperHodgeSourceInjection :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPCoefficientFiber :=
  (2 : ℂ)⁻¹ • (crossRoleSourceInjection - chiralHodgeSourceInjection)

/-- The original same-sign source port is the sum of the two oriented
components. -/
theorem lower_add_upperHodgeSourceInjection
    (state : ContinuousThetaCAPCoefficientFiber) :
    lowerHodgeSourceInjection state + upperHodgeSourceInjection state =
      crossRoleSourceInjection state := by
  simp [lowerHodgeSourceInjection, upperHodgeSourceInjection]
  module

/-- The corrected chiral source port is the difference of the two oriented
components. -/
theorem lower_sub_upperHodgeSourceInjection
    (state : ContinuousThetaCAPCoefficientFiber) :
    lowerHodgeSourceInjection state - upperHodgeSourceInjection state =
      chiralHodgeSourceInjection state := by
  simp [lowerHodgeSourceInjection, upperHodgeSourceInjection]
  module

/-- On the canonical equal-channel theta source, the symmetric and
antisymmetric source traces are orthogonal in the positive CAP metric. -/
theorem symmetric_chiral_thetaSourceTrace_orthogonal (x : ℝ) :
    capScalarPositivePairing
        (crossRoleSourceTrace (thetaKernelSourceCoefficientFiber x))
        (chiralHodgeSourceTrace (thetaKernelSourceCoefficientFiber x)) = 0 := by
  unfold capScalarPositivePairing
  rw [capFiberPositivePairing_eq]
  simp [
    crossRoleSourceTrace, chiralHodgeSourceTrace,
    thetaKernelSourceCoefficientFiber, thetaKernelSourceRoleFiber,
    inner_add_left, inner_add_right]
  rw [RCLike.mul_conj]
  simp

theorem thetaSourceOccurrenceSeed_sub
    (left right : ContinuousThetaCAPCoefficientHilbert) :
    thetaSourceOccurrenceSeed (left - right) =
      thetaSourceOccurrenceSeed left - thetaSourceOccurrenceSeed right := by
  rw [sub_eq_add_neg, thetaSourceOccurrenceSeed_add]
  have hneg := thetaSourceOccurrenceSeed_smul (-1 : ℂ) right
  have hneg' : thetaSourceOccurrenceSeed (-right) =
      -thetaSourceOccurrenceSeed right := by
    simpa using hneg
  rw [hneg']
  simp [sub_eq_add_neg]

/-! ## Continuous profile decomposition -/

/-- Lower Hodge component of the canonical finite theta source profile. -/
def fusedLowerHodgeThetaSourceProfile
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ContinuousThetaCAPCoefficientHilbert :=
  (2 : ℂ)⁻¹ •
    (fusedCrossRoleThetaSourceProfile cutoff +
      fusedChiralHodgeThetaSourceProfile cutoff)

/-- Upper Hodge component of the canonical finite theta source profile. -/
def fusedUpperHodgeThetaSourceProfile
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ContinuousThetaCAPCoefficientHilbert :=
  (2 : ℂ)⁻¹ •
    (fusedCrossRoleThetaSourceProfile cutoff -
      fusedChiralHodgeThetaSourceProfile cutoff)

theorem fusedLower_add_upperHodgeThetaSourceProfile
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedLowerHodgeThetaSourceProfile cutoff +
        fusedUpperHodgeThetaSourceProfile cutoff =
      fusedCrossRoleThetaSourceProfile cutoff := by
  simp [fusedLowerHodgeThetaSourceProfile,
    fusedUpperHodgeThetaSourceProfile]
  module

theorem fusedLower_sub_upperHodgeThetaSourceProfile
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedLowerHodgeThetaSourceProfile cutoff -
        fusedUpperHodgeThetaSourceProfile cutoff =
      fusedChiralHodgeThetaSourceProfile cutoff := by
  simp [fusedLowerHodgeThetaSourceProfile,
    fusedUpperHodgeThetaSourceProfile]
  module

/-! ## The same decomposition after physical Hat synthesis -/

/-- Lower source component at the authenticated stationary-`H` occurrence,
after the fixed Archimedean-to-boundary role transport. -/
def fusedBoundaryRoleLowerHodgeThetaSourceOccurrence
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
    (thetaSourceOccurrenceSeed (fusedLowerHodgeThetaSourceProfile cutoff))

/-- Upper source component on the same occurrence and role transport. -/
def fusedBoundaryRoleUpperHodgeThetaSourceOccurrence
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
    (thetaSourceOccurrenceSeed (fusedUpperHodgeThetaSourceProfile cutoff))

theorem fusedBoundaryRoleLower_add_upperHodgeThetaSourceOccurrence
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedBoundaryRoleLowerHodgeThetaSourceOccurrence cutoff +
        fusedBoundaryRoleUpperHodgeThetaSourceOccurrence cutoff =
      fusedBoundaryRoleCrossRoleThetaSourceOccurrence cutoff := by
  unfold fusedBoundaryRoleLowerHodgeThetaSourceOccurrence
    fusedBoundaryRoleUpperHodgeThetaSourceOccurrence
    fusedBoundaryRoleCrossRoleThetaSourceOccurrence
  rw [← map_add]
  rw [← thetaSourceOccurrenceSeed_add]
  rw [fusedLower_add_upperHodgeThetaSourceProfile]

theorem fusedBoundaryRoleLower_sub_upperHodgeThetaSourceOccurrence
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedBoundaryRoleLowerHodgeThetaSourceOccurrence cutoff -
        fusedBoundaryRoleUpperHodgeThetaSourceOccurrence cutoff =
      fusedBoundaryRoleChiralHodgeThetaSourceOccurrence cutoff := by
  unfold fusedBoundaryRoleLowerHodgeThetaSourceOccurrence
    fusedBoundaryRoleUpperHodgeThetaSourceOccurrence
    fusedBoundaryRoleChiralHodgeThetaSourceOccurrence
  rw [← map_sub]
  rw [← thetaSourceOccurrenceSeed_sub]
  rw [fusedLower_sub_upperHodgeThetaSourceProfile]

/-! ## Positive occurrence realization -/

def fusedPositiveBoundaryRoleLowerHodgeThetaSourceOccurrence
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  positiveThetaProfileOccurrence 0
    (fusedBoundaryRoleLowerHodgeThetaSourceOccurrence cutoff)

def fusedPositiveBoundaryRoleUpperHodgeThetaSourceOccurrence
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  positiveThetaProfileOccurrence 0
    (fusedBoundaryRoleUpperHodgeThetaSourceOccurrence cutoff)

theorem fusedPositiveBoundaryRoleLower_add_upperHodgeThetaSourceOccurrence
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedPositiveBoundaryRoleLowerHodgeThetaSourceOccurrence cutoff +
        fusedPositiveBoundaryRoleUpperHodgeThetaSourceOccurrence cutoff =
      fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence cutoff := by
  unfold fusedPositiveBoundaryRoleLowerHodgeThetaSourceOccurrence
    fusedPositiveBoundaryRoleUpperHodgeThetaSourceOccurrence
    fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence
  rw [← positiveThetaProfileOccurrence_add]
  exact congrArg (positiveThetaProfileOccurrence 0)
    (fusedBoundaryRoleLower_add_upperHodgeThetaSourceOccurrence cutoff)

theorem fusedPositiveBoundaryRoleLower_sub_upperHodgeThetaSourceOccurrence
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedPositiveBoundaryRoleLowerHodgeThetaSourceOccurrence cutoff -
        fusedPositiveBoundaryRoleUpperHodgeThetaSourceOccurrence cutoff =
      fusedPositiveBoundaryRoleChiralHodgeThetaSourceOccurrence cutoff := by
  unfold fusedPositiveBoundaryRoleLowerHodgeThetaSourceOccurrence
    fusedPositiveBoundaryRoleUpperHodgeThetaSourceOccurrence
    fusedPositiveBoundaryRoleChiralHodgeThetaSourceOccurrence
  rw [← positiveThetaProfileOccurrence_sub]
  exact congrArg (positiveThetaProfileOccurrence 0)
    (fusedBoundaryRoleLower_sub_upperHodgeThetaSourceOccurrence cutoff)

/-- The symmetric source-channel energy is a genuine nonnegative norm on the
same positive occurrence carrier.  A later finite recurrence, not this
definition, must prove that it is hierarchy storage. -/
def fusedSymmetricSourceChannelEnergy
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  ‖fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence cutoff‖ ^ 2

theorem fusedSymmetricSourceChannelEnergy_nonnegative
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    0 ≤ fusedSymmetricSourceChannelEnergy cutoff := by
  exact sq_nonneg _

structure FusedHodgeSourceChannelDecompositionCertificate : Prop where
  coefficientSymmetric :
    ∀ state : ContinuousThetaCAPCoefficientFiber,
      lowerHodgeSourceInjection state + upperHodgeSourceInjection state =
        crossRoleSourceInjection state
  coefficientChiral :
    ∀ state : ContinuousThetaCAPCoefficientFiber,
      lowerHodgeSourceInjection state - upperHodgeSourceInjection state =
        chiralHodgeSourceInjection state
  physicalSymmetric :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      fusedPositiveBoundaryRoleLowerHodgeThetaSourceOccurrence cutoff +
          fusedPositiveBoundaryRoleUpperHodgeThetaSourceOccurrence cutoff =
        fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence cutoff
  physicalChiral :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      fusedPositiveBoundaryRoleLowerHodgeThetaSourceOccurrence cutoff -
          fusedPositiveBoundaryRoleUpperHodgeThetaSourceOccurrence cutoff =
        fusedPositiveBoundaryRoleChiralHodgeThetaSourceOccurrence cutoff

theorem fusedHodgeSourceChannelDecompositionCertificate :
    FusedHodgeSourceChannelDecompositionCertificate where
  coefficientSymmetric := lower_add_upperHodgeSourceInjection
  coefficientChiral := lower_sub_upperHodgeSourceInjection
  physicalSymmetric :=
    fusedPositiveBoundaryRoleLower_add_upperHodgeThetaSourceOccurrence
  physicalChiral :=
    fusedPositiveBoundaryRoleLower_sub_upperHodgeThetaSourceOccurrence

end

end NativeCanonicalEulerFusedHodgeSourceChannelDecomposition
end AnalyticEEP
end HatHull
end EEPRH
