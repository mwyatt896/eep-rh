import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeProfileXiCompletion

/-!
# Completed profile-valued Fold boundary on the fused carrier

The finite Hat-valued theta profiles now have a proved Xi-zero completion.
This file transports the Fold value and normal to that completed state and
computes its exact Green flux.  The calculation is an acceptance firewall:
the completed profile is nonzero, so positivity of this physical flux is
equivalent to the forward critical-line inequality.  No positivity is
asserted here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeCompletedProfileBoundary

open Filter
open scoped RealInnerProductSpace
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeFullScaleEulerThetaPencil
open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-- The nonzero completed theta energy state carried by the authenticated
Hat root at one native Xi zero. -/
def completedFusedThetaProfileHatState
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    ThetaProfileHatHilbert 0 :=
  thetaProfileHatJ 0
    (canonicalThetaCoefficientProfile
      (centeredSpectralParameter sigma tau)
      (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero))

theorem completedFusedThetaProfileHatState_ne_zero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    completedFusedThetaProfileHatState hzero ≠ 0 := by
  simpa [completedFusedThetaProfileHatState,
    canonicalThetaProfileHatTower, thetaProfileHatTowerOf] using
      (canonicalThetaProfileHatTower_state_ne_zero
        (centeredSpectralParameter sigma tau)
        (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero) 0)

/-- The completed value/normal pair obtained from the same Fold hierarchy
as the finite profile ports. -/
def completedFusedThetaProfileScalePort
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    SignedBoundaryPort (ThetaProfileHatHilbert 0) where
  value := hierarchyMultiplier (sigma, tau) •
    completedFusedThetaProfileHatState hzero
  normalFlux := (1 - hierarchyMultiplier (sigma, tau)) •
    completedFusedThetaProfileHatState hzero

/-- The finite Fold values converge to the completed value on the same
profile-valued Hat carrier. -/
theorem fusedThetaProfileScalePort_value_nat_tendsto
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        (fusedThetaProfileScalePort
          (canonicalFusedHodgeThetaCutoffNat sigma tau n)).value)
      atTop
      (nhds (completedFusedThetaProfileScalePort hzero).value) := by
  have hlimit := fusedThetaProfileHatState_nat_tendsto hzero
  have hscaled := Tendsto.const_smul
    hlimit (hierarchyMultiplier (sigma, tau))
  simpa [fusedThetaProfileScalePort_value,
    completedFusedThetaProfileScalePort,
    completedFusedThetaProfileHatState] using hscaled

/-- The finite Fold normals converge to the completed normal on the same
profile-valued Hat carrier. -/
theorem fusedThetaProfileScalePort_normal_nat_tendsto
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        (fusedThetaProfileScalePort
          (canonicalFusedHodgeThetaCutoffNat sigma tau n)).normalFlux)
      atTop
      (nhds (completedFusedThetaProfileScalePort hzero).normalFlux) := by
  have hlimit := fusedThetaProfileHatState_nat_tendsto hzero
  have hscaled := Tendsto.const_smul hlimit
    (1 - hierarchyMultiplier (sigma, tau))
  simpa [fusedThetaProfileScalePort_normal,
    completedFusedThetaProfileScalePort,
    completedFusedThetaProfileHatState] using hscaled

/-- Exact completed signed Fold flux. -/
theorem signedGreenFlux_completedFusedThetaProfileScalePort
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    signedGreenFlux (completedFusedThetaProfileScalePort hzero) =
      2 * hierarchyMultiplier (sigma, tau) *
        (1 - hierarchyMultiplier (sigma, tau)) *
          ‖completedFusedThetaProfileHatState hzero‖ ^ 2 := by
  unfold signedGreenFlux completedFusedThetaProfileScalePort
  rw [inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hstar :
      (starRingEnd ℝ) (hierarchyMultiplier (sigma, tau)) =
        hierarchyMultiplier (sigma, tau) := by
    rw [starRingEnd_apply, star_trivial]
  rw [hstar]
  ring

/-- Because the completed theta state is nonzero and the hierarchy
multiplier is positive, flux positivity is exactly forward passivity. -/
theorem completedProfileFlux_nonnegative_iff_multiplier_le_one
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ signedGreenFlux
        (completedFusedThetaProfileScalePort hzero) ↔
      hierarchyMultiplier (sigma, tau) ≤ 1 := by
  rw [signedGreenFlux_completedFusedThetaProfileScalePort]
  have hmpos : 0 < hierarchyMultiplier (sigma, tau) :=
    hierarchyMultiplier_pos (sigma, tau)
  have hstate : completedFusedThetaProfileHatState hzero ≠ 0 :=
    completedFusedThetaProfileHatState_ne_zero hzero
  have hnorm : 0 < ‖completedFusedThetaProfileHatState hzero‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hstate)
  constructor
  · intro hnonnegative
    by_contra hnot
    have hmgt : 1 < hierarchyMultiplier (sigma, tau) := lt_of_not_ge hnot
    have hnegative :
        2 * hierarchyMultiplier (sigma, tau) *
            (1 - hierarchyMultiplier (sigma, tau)) *
              ‖completedFusedThetaProfileHatState hzero‖ ^ 2 < 0 := by
      have hleft :
          0 < 2 * hierarchyMultiplier (sigma, tau) *
            ‖completedFusedThetaProfileHatState hzero‖ ^ 2 := by
        positivity
      calc
        _ = (2 * hierarchyMultiplier (sigma, tau) *
              ‖completedFusedThetaProfileHatState hzero‖ ^ 2) *
              (1 - hierarchyMultiplier (sigma, tau)) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hleft (sub_neg.mpr hmgt)
    exact (not_lt_of_ge hnonnegative) hnegative
  · intro hmle
    positivity

/-- Coordinate form of the same exact boundary: the missing sign theorem is
precisely the forward half of critical-line centering. -/
theorem completedProfileFlux_nonnegative_iff_sigma_le_half
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ signedGreenFlux
        (completedFusedThetaProfileScalePort hzero) ↔
      sigma ≤ (1 / 2 : ℝ) := by
  rw [completedProfileFlux_nonnegative_iff_multiplier_le_one hzero]
  exact hierarchyMultiplier_le_one_iff (sigma, tau)

end

end NativeCanonicalEulerFusedHodgeCompletedProfileBoundary
end AnalyticEEP
end HatHull
end EEPRH
