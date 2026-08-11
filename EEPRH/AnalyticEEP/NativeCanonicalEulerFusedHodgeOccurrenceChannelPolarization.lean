import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeSymmetricSourceHierarchyTower

/-!
# Occurrence-level polarization of the fused Hodge source channels

The symmetric storage channel and the antisymmetric Xi channel were
constructed independently, but both live on the same positive,
role-labelled stationary-`H` occurrence carrier.  This file proves their
exact algebraic join before any completion or zero-location argument.

The lower and upper oriented source channels add to the symmetric source and
subtract to the chiral source.  Consequently their correlations with the
same Fold scale defect add to the symmetric correlation and subtract to the
chiral Green correlation.  At a native Xi zero the antisymmetric correlation
vanishes, so the two oriented correlations agree.  The symmetric channel is
simultaneously the one whose positive energy is discharged and telescoped by
the authenticated hierarchy source-memory node.

No admission, critical-line, desired sign, or RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeOccurrenceChannelPolarization

open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgePositiveChiralXiOccurrenceGreen
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeSourceChannelDecomposition
open NativeCanonicalEulerFusedHodgeSymmetricSourceHierarchyTower
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeHedenmalmThetaGaugeCandidate
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open MetaTile

noncomputable section

/-! ## The two oriented correlations -/

def fusedLowerHodgeThetaSourceNormalCorrelation
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) : ℝ :=
  4 * (inner ℂ
    (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
    (fusedPositiveBoundaryRoleLowerHodgeThetaSourceOccurrence cutoff)).re

def fusedUpperHodgeThetaSourceNormalCorrelation
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) : ℝ :=
  4 * (inner ℂ
    (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
    (fusedPositiveBoundaryRoleUpperHodgeThetaSourceOccurrence cutoff)).re

def fusedChiralHodgeThetaSourceNormalCorrelation
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) : ℝ :=
  4 * (inner ℂ
    (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
    (fusedPositiveBoundaryRoleChiralHodgeThetaSourceOccurrence cutoff)).re

/-! ## Exact same-carrier Hodge polarization -/

theorem fusedLower_add_upperHodgeThetaSourceNormalCorrelation
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    fusedLowerHodgeThetaSourceNormalCorrelation cutoff a scalar +
        fusedUpperHodgeThetaSourceNormalCorrelation cutoff a scalar =
      fusedPositiveCrossRoleThetaSourceNormalCorrelation cutoff a scalar := by
  unfold fusedLowerHodgeThetaSourceNormalCorrelation
    fusedUpperHodgeThetaSourceNormalCorrelation
    fusedPositiveCrossRoleThetaSourceNormalCorrelation
  calc
    4 * (inner ℂ
          (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
          (fusedPositiveBoundaryRoleLowerHodgeThetaSourceOccurrence cutoff)).re +
        4 * (inner ℂ
          (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
          (fusedPositiveBoundaryRoleUpperHodgeThetaSourceOccurrence cutoff)).re =
      4 * (inner ℂ
        (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
        (fusedPositiveBoundaryRoleLowerHodgeThetaSourceOccurrence cutoff +
          fusedPositiveBoundaryRoleUpperHodgeThetaSourceOccurrence cutoff)).re := by
        rw [inner_add_right, Complex.add_re]
        ring
    _ = _ := by
      rw [fusedPositiveBoundaryRoleLower_add_upperHodgeThetaSourceOccurrence]

theorem fusedLower_sub_upperHodgeThetaSourceNormalCorrelation
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    fusedLowerHodgeThetaSourceNormalCorrelation cutoff a scalar -
        fusedUpperHodgeThetaSourceNormalCorrelation cutoff a scalar =
      fusedChiralHodgeThetaSourceNormalCorrelation cutoff a scalar := by
  unfold fusedLowerHodgeThetaSourceNormalCorrelation
    fusedUpperHodgeThetaSourceNormalCorrelation
    fusedChiralHodgeThetaSourceNormalCorrelation
  calc
    4 * (inner ℂ
          (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
          (fusedPositiveBoundaryRoleLowerHodgeThetaSourceOccurrence cutoff)).re -
        4 * (inner ℂ
          (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
          (fusedPositiveBoundaryRoleUpperHodgeThetaSourceOccurrence cutoff)).re =
      4 * (inner ℂ
        (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
        (fusedPositiveBoundaryRoleLowerHodgeThetaSourceOccurrence cutoff -
          fusedPositiveBoundaryRoleUpperHodgeThetaSourceOccurrence cutoff)).re := by
        rw [inner_sub_right, Complex.sub_re]
        ring
    _ = _ := by
      rw [fusedPositiveBoundaryRoleLower_sub_upperHodgeThetaSourceOccurrence]

/-! ## Native Xi closure acts only on the antisymmetric boundary channel -/

theorem fusedChiralHodgeThetaSourceNormalCorrelation_eq_zero_of_nativeXi
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ)
    (hzero : centeredXiEEP
      (cutoffCenteredParameter cutoff.toThetaCutoff) = 0) :
    fusedChiralHodgeThetaSourceNormalCorrelation cutoff a scalar = 0 := by
  unfold fusedChiralHodgeThetaSourceNormalCorrelation
  rw [re_inner_fusedPositiveRoleTransportScaleDefect_chiralHodgeSourceOccurrence_eq_zero_of_nativeXi
    cutoff a scalar hzero]
  ring

theorem fusedLower_eq_upperHodgeThetaSourceNormalCorrelation_of_nativeXi
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ)
    (hzero : centeredXiEEP
      (cutoffCenteredParameter cutoff.toThetaCutoff) = 0) :
    fusedLowerHodgeThetaSourceNormalCorrelation cutoff a scalar =
      fusedUpperHodgeThetaSourceNormalCorrelation cutoff a scalar := by
  have hdiff := fusedLower_sub_upperHodgeThetaSourceNormalCorrelation
    cutoff a scalar
  rw [fusedChiralHodgeThetaSourceNormalCorrelation_eq_zero_of_nativeXi
    cutoff a scalar hzero] at hdiff
  linarith

theorem fusedSymmetricCorrelation_eq_two_mul_lower_of_nativeXi
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ)
    (hzero : centeredXiEEP
      (cutoffCenteredParameter cutoff.toThetaCutoff) = 0) :
    fusedPositiveCrossRoleThetaSourceNormalCorrelation cutoff a scalar =
      2 * fusedLowerHodgeThetaSourceNormalCorrelation cutoff a scalar := by
  have hsum := fusedLower_add_upperHodgeThetaSourceNormalCorrelation
    cutoff a scalar
  have heq := fusedLower_eq_upperHodgeThetaSourceNormalCorrelation_of_nativeXi
    cutoff a scalar hzero
  linarith

/-! ## One certificate joining the finite boundary and storage branches -/

structure FusedHodgeOccurrenceChannelPolarizationCertificate : Prop where
  symmetricPolarization :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      fusedLowerHodgeThetaSourceNormalCorrelation cutoff a scalar +
          fusedUpperHodgeThetaSourceNormalCorrelation cutoff a scalar =
        fusedPositiveCrossRoleThetaSourceNormalCorrelation cutoff a scalar
  chiralPolarization :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      fusedLowerHodgeThetaSourceNormalCorrelation cutoff a scalar -
          fusedUpperHodgeThetaSourceNormalCorrelation cutoff a scalar =
        fusedChiralHodgeThetaSourceNormalCorrelation cutoff a scalar
  xiClosesChiral :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      centeredXiEEP (cutoffCenteredParameter cutoff.toThetaCutoff) = 0 →
        fusedLowerHodgeThetaSourceNormalCorrelation cutoff a scalar =
          fusedUpperHodgeThetaSourceNormalCorrelation cutoff a scalar
  symmetricStorageTelescope :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (length : ℕ),
      ∑ stage ∈ Finset.range length.succ,
          5 * fusedSymmetricSourceHierarchyVisibleGain cutoff stage =
        (1 - slotProbability H
          NativeHilbertFoldObstruction.hSlotZero) *
          fusedSymmetricSourceChannelEnergy cutoff

theorem fusedHodgeOccurrenceChannelPolarizationCertificate :
    FusedHodgeOccurrenceChannelPolarizationCertificate where
  symmetricPolarization :=
    fusedLower_add_upperHodgeThetaSourceNormalCorrelation
  chiralPolarization :=
    fusedLower_sub_upperHodgeThetaSourceNormalCorrelation
  xiClosesChiral :=
    fusedLower_eq_upperHodgeThetaSourceNormalCorrelation_of_nativeXi
  symmetricStorageTelescope :=
    five_mul_fusedSymmetricSourceHierarchyVisibleGain_sum_succ_eq_positiveEnergy

end

end NativeCanonicalEulerFusedHodgeOccurrenceChannelPolarization
end AnalyticEEP
end HatHull
end EEPRH
