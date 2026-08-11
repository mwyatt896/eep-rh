import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeCompletedProfileBoundary

/-!
# Two-ended Dirichlet-to-Neumann firewall on the fused Hat collar

The authenticated physical hierarchy already carries a positive two-ended
Dirichlet energy.  The corrected Euler Green quantity, however, reads the
terminal value with the inward normal.  This file proves the exact relation
between those two statements on the complete profile-valued fused carrier.

The positive two-ended form is unconditional.  Positivity of the terminal
inward flux additionally requires the root/source trace to dominate the
interior energy.  A scalar counterexample shows that this extra implication
cannot be obtained from positivity of the collar alone.  Thus the remaining
H4 theorem is precisely a physical occurrence-level root/source closure law,
not another norm, completion, or scalar readout.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeTwoEndedDtNFirewall

open scoped RealInnerProductSpace
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeCompletedProfileBoundary
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeCanonicalEulerQECCPhysicalHierarchyGreenStokes
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-! ## The positive two-ended collar form -/

/-- Root-minus-terminal difference on the first fused physical collar. -/
def fusedThetaProfileCollarDifference
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileHatHilbert 0 :=
  fusedThetaProfileHierarchyPotential cutoff 0 -
    fusedThetaProfileHierarchyPotential cutoff 1

/-- The full two-ended Dirichlet-to-Neumann energy.  The factor two is the
project's two-oriented-boundary convention. -/
def fusedThetaProfileTwoEndedDtNEnergy
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  2 * ‖fusedThetaProfileCollarDifference cutoff‖ ^ 2

theorem fusedThetaProfileCollarDifference_eq_normal
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedThetaProfileCollarDifference cutoff =
      (fusedThetaProfileScalePort cutoff).normalFlux := by
  rfl

/-- The two-ended energy is exactly the already constructed positive bulk. -/
theorem fusedThetaProfileTwoEndedDtNEnergy_eq_positiveBulk
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedThetaProfileTwoEndedDtNEnergy cutoff =
      fusedThetaProfilePositiveBulk cutoff := by
  unfold fusedThetaProfileTwoEndedDtNEnergy
    fusedThetaProfilePositiveBulk physicalHierarchyDirichletEnergy
    fusedThetaProfileCollarDifference physicalHierarchyDifferential
  simp only [Finset.sum_range_one, zero_add]
  have hopposite :
      fusedThetaProfileHierarchyPotential cutoff 1 -
          fusedThetaProfileHierarchyPotential cutoff 0 =
        -(fusedThetaProfileHierarchyPotential cutoff 0 -
          fusedThetaProfileHierarchyPotential cutoff 1) := by
    abel
  rw [hopposite, norm_neg]

theorem fusedThetaProfileTwoEndedDtNEnergy_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    0 ≤ fusedThetaProfileTwoEndedDtNEnergy cutoff := by
  unfold fusedThetaProfileTwoEndedDtNEnergy
  positivity

/-! ## Why the one-ended RH flux needs the source end -/

/-- The terminal inward flux plus the positive two-ended energy is exactly
the retained root/source trace. -/
theorem fusedThetaProfile_terminalFlux_add_twoEndedEnergy_eq_rootTrace
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    signedGreenFlux (fusedThetaProfileScalePort cutoff) +
        fusedThetaProfileTwoEndedDtNEnergy cutoff =
      fusedThetaProfileRootTrace cutoff := by
  rw [fusedThetaProfileTwoEndedDtNEnergy_eq_positiveBulk]
  exact fusedThetaProfileGreenStokes cutoff

/-- Terminal inward-flux positivity is equivalent to root/source dominance.
This is a rewrite of Green--Stokes, not a proof of either side. -/
theorem fusedThetaProfile_terminalFlux_nonnegative_iff_rootDominance
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    0 ≤ signedGreenFlux (fusedThetaProfileScalePort cutoff) ↔
      fusedThetaProfileTwoEndedDtNEnergy cutoff ≤
        fusedThetaProfileRootTrace cutoff := by
  have hgreen :=
    fusedThetaProfile_terminalFlux_add_twoEndedEnergy_eq_rootTrace cutoff
  constructor <;> intro h <;> linarith

/-! ## A finite countermodel to the invalid implication -/

/-- Scalar model of the positive two-ended collar energy. -/
def scalarTwoEndedDtNEnergy (root terminal : ℝ) : ℝ :=
  2 * (root - terminal) ^ 2

/-- Scalar model of the terminal value paired with its inward normal. -/
def scalarTerminalInwardFlux (root terminal : ℝ) : ℝ :=
  2 * terminal * (root - terminal)

/-- The full collar can have strictly positive energy while its terminal
inward flux is strictly negative. -/
theorem twoEndedPositive_does_not_force_terminalPositive :
    0 < scalarTwoEndedDtNEnergy 1 2 ∧
      scalarTerminalInwardFlux 1 2 < 0 := by
  norm_num [scalarTwoEndedDtNEnergy, scalarTerminalInwardFlux]

/-! ## Completed fused boundary -/

/-- Completed root/source trace of the same profile-valued collar. -/
def completedFusedThetaProfileRootTrace
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) : ℝ :=
  2 * inner ℝ (completedFusedThetaProfileHatState hzero)
    ((1 - hierarchyMultiplier (sigma, tau)) •
      completedFusedThetaProfileHatState hzero)

/-- Completed two-ended positive energy. -/
def completedFusedThetaProfileTwoEndedDtNEnergy
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) : ℝ :=
  2 * ‖(1 - hierarchyMultiplier (sigma, tau)) •
      completedFusedThetaProfileHatState hzero‖ ^ 2

theorem completedFusedThetaProfileTwoEndedDtNEnergy_nonnegative
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ completedFusedThetaProfileTwoEndedDtNEnergy hzero := by
  unfold completedFusedThetaProfileTwoEndedDtNEnergy
  positivity

/-- The completed one-cell Green identity. -/
theorem completedFusedThetaProfileGreenStokes
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    signedGreenFlux (completedFusedThetaProfileScalePort hzero) +
        completedFusedThetaProfileTwoEndedDtNEnergy hzero =
      completedFusedThetaProfileRootTrace hzero := by
  rw [signedGreenFlux_completedFusedThetaProfileScalePort]
  unfold completedFusedThetaProfileTwoEndedDtNEnergy
    completedFusedThetaProfileRootTrace
  rw [norm_smul, Real.norm_eq_abs, inner_smul_right,
    real_inner_self_eq_norm_sq]
  have habs :
      |1 - hierarchyMultiplier (sigma, tau)| ^ 2 =
        (1 - hierarchyMultiplier (sigma, tau)) ^ 2 := by
    rw [sq_abs]
  rw [mul_pow, habs]
  ring

/-- Even after analytic completion, terminal positivity is exactly the
additional root/source dominance statement. -/
theorem completedFusedThetaProfileFlux_nonnegative_iff_rootDominance
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ signedGreenFlux
        (completedFusedThetaProfileScalePort hzero) ↔
      completedFusedThetaProfileTwoEndedDtNEnergy hzero ≤
        completedFusedThetaProfileRootTrace hzero := by
  have hgreen := completedFusedThetaProfileGreenStokes hzero
  constructor <;> intro h <;> linarith

end

end NativeCanonicalEulerFusedHodgeTwoEndedDtNFirewall
end AnalyticEEP
end HatHull
end EEPRH
