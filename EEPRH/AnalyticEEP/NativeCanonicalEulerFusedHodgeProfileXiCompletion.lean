import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeProfileNormal
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaCutoffCompletion

/-!
# Xi-boundary completion of the fused profile-valued Hat current

This file transports the already proved bilateral theta cutoff completion
through the corrected fused carrier.  At a native Xi zero the complete
two-channel energy profile is the canonical closed theta cutoff, the
source-return seam closes pointwise, and the authenticated Hat-valued
cutoffs converge to the completed canonical theta current.

This is the analytic part of H5.  It does not assign a sign to the H4 Fold
flux and does not turn source-return closure into a Dirichlet-to-Neumann
theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeProfileXiCompletion

open Filter
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeContinuousThetaBilateralSourcePort
open NativeFullScaleEulerThetaPencil
open NativeProfileFaithfulHatThetaCutoffCompletion
open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-- The canonical fused cutoff on the symmetric logarithmic interval of
radius `n`. -/
def canonicalFusedHodgeThetaCutoffNat
    (sigma tau : ℝ) (n : ℕ) :
    FusedHodgeThetaCutoff sigma tau where
  carrier := canonicalFusedHodgeCarrier sigma tau
  radius := n

@[simp]
theorem canonicalFusedHodgeThetaCutoffNat_radius
    (sigma tau : ℝ) (n : ℕ) :
    (canonicalFusedHodgeThetaCutoffNat sigma tau n).radius = n :=
  rfl

@[simp]
theorem canonicalFusedHodgeThetaCutoffNat_parameter
    (sigma tau : ℝ) (n : ℕ) :
    cutoffCenteredParameter
        (canonicalFusedHodgeThetaCutoffNat sigma tau n).toThetaCutoff =
      centeredSpectralParameter sigma tau :=
  rfl

/-- At a native Xi zero, the fused finite energy profile is literally the
canonical closed theta cutoff in the same positive `L²` carrier. -/
theorem fusedThetaEnergyProfile_nat_eq_canonicalCutoff
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    fusedThetaEnergyProfile
        (canonicalFusedHodgeThetaCutoffNat sigma tau n) =
      canonicalClosedThetaCutoffProfile n
        (centeredSpectralParameter sigma tau)
        (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero) := by
  exact finiteThetaEnergyProfile_nat_eq_canonicalCutoff n
    (centeredSpectralParameter sigma tau)
    (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)

/-- The equality survives authenticated profile-faithful Hat insertion. -/
theorem fusedThetaProfileHatState_nat_eq_canonicalCutoff
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    fusedThetaProfileHatState
        (canonicalFusedHodgeThetaCutoffNat sigma tau n) =
      thetaProfileHatJ 0
        (canonicalClosedThetaCutoffProfile n
          (centeredSpectralParameter sigma tau)
          (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)) := by
  unfold fusedThetaProfileHatState
  rw [fusedThetaEnergyProfile_nat_eq_canonicalCutoff n hzero]

/-- The complete fused Hat-valued cutoffs converge to the canonical closed
theta state. -/
theorem fusedThetaProfileHatState_nat_tendsto
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ => fusedThetaProfileHatState
        (canonicalFusedHodgeThetaCutoffNat sigma tau n))
      atTop
      (nhds (thetaProfileHatJ 0
        (canonicalThetaCoefficientProfile
          (centeredSpectralParameter sigma tau)
          (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)))) := by
  have hlimit := thetaProfileHatJ_canonicalClosedThetaCutoff_tendsto
    0 (centeredSpectralParameter sigma tau)
      (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)
  exact hlimit.congr'
    (Filter.Eventually.of_forall fun n =>
      (fusedThetaProfileHatState_nat_eq_canonicalCutoff n hzero).symm)

/-- The complete bilateral source-return seam closes pointwise on the same
spectral index.  This closes the exterior Xi port but does not assert a sign
for the independent Fold normal. -/
theorem fusedThetaSourceReturnSeam_eq_zero_of_nativeXi_zero
    {sigma tau : ℝ} (pairDerivative x : ℝ)
    (hzero : nativeXiEEP sigma tau = 0) :
    bilateralThetaSourceReturnSeam pairDerivative
        (centeredSpectralParameter sigma tau) x = 0 := by
  exact bilateralThetaSourceReturnSeam_eq_zero_of_centeredXi
    pairDerivative (centeredSpectralParameter sigma tau) x
      (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)

/-- Constructive completion checkpoint.  The certificate contains the
closed exterior source seam and the actual profile limit, but no positivity
or critical-line field. -/
structure FusedThetaProfileXiCompletionCertificate : Prop where
  seamClosed :
    ∀ {sigma tau : ℝ} (pairDerivative x : ℝ),
      nativeXiEEP sigma tau = 0 →
        bilateralThetaSourceReturnSeam pairDerivative
          (centeredSpectralParameter sigma tau) x = 0
  profileCompletion :
    ∀ {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0),
      Tendsto
        (fun n : ℕ => fusedThetaProfileHatState
          (canonicalFusedHodgeThetaCutoffNat sigma tau n))
        atTop
        (nhds (thetaProfileHatJ 0
          (canonicalThetaCoefficientProfile
            (centeredSpectralParameter sigma tau)
            (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero))))

theorem fusedThetaProfileXiCompletionCertificate :
    FusedThetaProfileXiCompletionCertificate where
  seamClosed := fun _ _ hzero =>
    fusedThetaSourceReturnSeam_eq_zero_of_nativeXi_zero _ _ hzero
  profileCompletion := fusedThetaProfileHatState_nat_tendsto

end

end NativeCanonicalEulerFusedHodgeProfileXiCompletion
end AnalyticEEP
end HatHull
end EEPRH
