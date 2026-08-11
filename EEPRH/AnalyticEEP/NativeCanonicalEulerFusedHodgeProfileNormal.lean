import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeInteriorEquation

/-!
# Profile-valued physical normal on the fused Euler/Hat carrier

The first fused checkpoint retained the scalar Hat hierarchy normal and the
complete continuous two-channel theta energy profile in one record, but the two projections
still lived in different coefficient fibres.  This file performs the next
dependency inversion: the complete two-channel energy profile is inserted into the
authenticated Hat cylinder first, and the physical hierarchy differential is
then taken on that profile-valued tile state.

Thus no Mellin, Xi, or scalar coordinate is used to manufacture the normal.
The Fold multiplier acts on the full profile-valued Hat state, and the finite
Green--Stokes identity is inherited from the already proved physical hierarchy
calculus.  The resulting signed flux is not declared nonnegative; its sign is
the remaining H4 boundary theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeProfileNormal

open scoped RealInnerProductSpace
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerQECCPhysicalHierarchyGreenStokes
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-! ## The full analytic profile as the physical Hat value -/

/-- The complete finite two-channel theta energy profile inserted at the authenticated
Hat root.  This is profile-valued and applies no scalar readout. -/
def fusedThetaProfileHatState
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileHatHilbert 0 :=
  thetaProfileHatJ 0 (fusedThetaEnergyProfile cutoff)

/-- The fixed source-separated generator on the same profile-valued Hat
state. -/
def fusedThetaProfileHatGeneratorState
    {sigma tau : ℝ}
    (pairDerivative : ℝ)
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileHatHilbert 0 :=
  thetaProfileHatJ 0
    (fusedThetaGeneratorProfile pairDerivative cutoff)

/-- The H3 source-separated intertwining, now exposed as an equality between
the two complete energy-profile-valued physical Hat states.  The separately
retained affine source port is not discarded by this statement. -/
theorem fusedThetaProfileHatGeneratorState_eq
    {sigma tau : ℝ}
    (pairDerivative : ℝ)
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedThetaProfileHatGeneratorState pairDerivative cutoff =
      (-(NativeCanonicalEulerFullHodgeThetaProfileBridge.cutoffCenteredParameter
          cutoff.toThetaCutoff)) • fusedThetaProfileHatState cutoff := by
  exact fusedThetaHatIntertwining cutoff pairDerivative 0

/-! ## Profile-valued physical hierarchy and its normal trace -/

/-- The canonical full-profile potential on every physical hierarchy collar.
Only the carrier-owned Fold multiplier moves this energy component between
collars.  The affine source remains the transverse port of the fused cutoff. -/
def fusedThetaProfileHierarchyPotential
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    PhysicalHierarchyPotential (ThetaProfileHatHilbert 0) :=
  fun level =>
    (hierarchyMultiplier (sigma, tau) ^ level) •
      fusedThetaProfileHatState cutoff

@[simp]
theorem fusedThetaProfileHierarchyPotential_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedThetaProfileHierarchyPotential cutoff 0 =
      fusedThetaProfileHatState cutoff := by
  simp [fusedThetaProfileHierarchyPotential]

@[simp]
theorem fusedThetaProfileHierarchyPotential_one
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedThetaProfileHierarchyPotential cutoff 1 =
      hierarchyMultiplier (sigma, tau) •
        fusedThetaProfileHatState cutoff := by
  simp [fusedThetaProfileHierarchyPotential]

/-- The profile-valued inward normal is the genuine Fold finite difference
of the same complete theta/Hat state. -/
theorem fusedThetaProfileHierarchyInwardDifferential_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    physicalHierarchyInwardDifferential
        (fusedThetaProfileHierarchyPotential cutoff) 0 =
      (1 - hierarchyMultiplier (sigma, tau)) •
        fusedThetaProfileHatState cutoff := by
  rw [physicalHierarchyInwardDifferential,
    fusedThetaProfileHierarchyPotential_zero,
    fusedThetaProfileHierarchyPotential_one]
  module

/-- The value/normal pair of the first full-profile physical collar. -/
def fusedThetaProfileScalePort
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    SignedBoundaryPort (ThetaProfileHatHilbert 0) where
  value := fusedThetaProfileHierarchyPotential cutoff 1
  normalFlux := physicalHierarchyInwardDifferential
    (fusedThetaProfileHierarchyPotential cutoff) 0

theorem fusedThetaProfileScalePort_value
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    (fusedThetaProfileScalePort cutoff).value =
      hierarchyMultiplier (sigma, tau) •
        fusedThetaProfileHatState cutoff := by
  exact fusedThetaProfileHierarchyPotential_one cutoff

theorem fusedThetaProfileScalePort_normal
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    (fusedThetaProfileScalePort cutoff).normalFlux =
      (1 - hierarchyMultiplier (sigma, tau)) •
        fusedThetaProfileHatState cutoff := by
  exact fusedThetaProfileHierarchyInwardDifferential_zero cutoff

/-- Exact signed flux of the complete energy-profile-valued physical current. -/
theorem signedGreenFlux_fusedThetaProfileScalePort
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    signedGreenFlux (fusedThetaProfileScalePort cutoff) =
      2 * hierarchyMultiplier (sigma, tau) *
        (1 - hierarchyMultiplier (sigma, tau)) *
          ‖fusedThetaProfileHatState cutoff‖ ^ 2 := by
  rw [signedGreenFlux, fusedThetaProfileScalePort_value,
    fusedThetaProfileScalePort_normal]
  rw [inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hstar :
      (starRingEnd ℝ) (hierarchyMultiplier (sigma, tau)) =
        hierarchyMultiplier (sigma, tau) := by
    rw [starRingEnd_apply, star_trivial]
  rw [hstar]
  ring

/-! ## Same-profile finite Green--Stokes -/

/-- Positive one-collar bulk energy of the full profile-valued current. -/
def fusedThetaProfilePositiveBulk
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  2 * physicalHierarchyDirichletEnergy
    (fusedThetaProfileHierarchyPotential cutoff) 0

theorem fusedThetaProfilePositiveBulk_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    0 ≤ fusedThetaProfilePositiveBulk cutoff := by
  exact mul_nonneg (by norm_num)
    (physicalHierarchyDirichletEnergy_nonnegative _ _)

/-- Root/source trace retained by summation by parts on the same full
profile-valued hierarchy current. -/
def fusedThetaProfileRootTrace
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  2 * inner ℝ
    (fusedThetaProfileHierarchyPotential cutoff 0)
    (physicalHierarchyInwardDifferential
      (fusedThetaProfileHierarchyPotential cutoff) 0)

/-- Exact one-cell Hodge--Green identity for the full analytic tile state.
This is unconditional and precedes any Xi-zero evaluation. -/
theorem fusedThetaProfileGreenStokes
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    signedGreenFlux (fusedThetaProfileScalePort cutoff) +
        fusedThetaProfilePositiveBulk cutoff =
      fusedThetaProfileRootTrace cutoff := by
  have hgreen := physicalHierarchy_greenStokes
    (fusedThetaProfileHierarchyPotential cutoff)
    (fusedThetaProfileHierarchyPotential cutoff) 0
  rw [physicalHierarchyDirichletPairing_self] at hgreen
  unfold physicalHierarchyExteriorGreen
    physicalHierarchyInteriorGreen at hgreen
  simp only [Finset.sum_range_zero, zero_add] at hgreen
  have hflux :
      signedGreenFlux (fusedThetaProfileScalePort cutoff) =
        -2 * inner ℝ
          (fusedThetaProfileHierarchyPotential cutoff 1)
          (physicalHierarchyDifferential
            (fusedThetaProfileHierarchyPotential cutoff) 0) := by
    unfold fusedThetaProfileScalePort signedGreenFlux
    rw [physicalHierarchyInwardDifferential_eq_neg, inner_neg_right]
    ring
  rw [hflux]
  unfold fusedThetaProfilePositiveBulk fusedThetaProfileRootTrace
  rw [physicalHierarchyInwardDifferential_eq_neg, inner_neg_right]
  linarith

/-- Constructive profile-normal checkpoint.  It contains the complete
two-channel energy-profile insertion, its Fold normal, positive bulk, and
finite Green law.  The affine source remains a separate retained fused port;
no sign or terminal admission is stored. -/
structure FusedThetaProfileNormalCertificate : Prop where
  intertwining :
    ∀ {sigma tau : ℝ} (pairDerivative : ℝ)
      (cutoff : FusedHodgeThetaCutoff sigma tau),
      fusedThetaProfileHatGeneratorState pairDerivative cutoff =
        (-(NativeCanonicalEulerFullHodgeThetaProfileBridge.cutoffCenteredParameter
            cutoff.toThetaCutoff)) • fusedThetaProfileHatState cutoff
  normalFromFold :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      (fusedThetaProfileScalePort cutoff).normalFlux =
        (1 - hierarchyMultiplier (sigma, tau)) •
          fusedThetaProfileHatState cutoff
  bulkPositive :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      0 ≤ fusedThetaProfilePositiveBulk cutoff
  greenStokes :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      signedGreenFlux (fusedThetaProfileScalePort cutoff) +
          fusedThetaProfilePositiveBulk cutoff =
        fusedThetaProfileRootTrace cutoff

theorem fusedThetaProfileNormalCertificate :
    FusedThetaProfileNormalCertificate where
  intertwining := fusedThetaProfileHatGeneratorState_eq
  normalFromFold := fusedThetaProfileScalePort_normal
  bulkPositive := fusedThetaProfilePositiveBulk_nonnegative
  greenStokes := fusedThetaProfileGreenStokes

end

end NativeCanonicalEulerFusedHodgeProfileNormal
end AnalyticEEP
end HatHull
end EEPRH
