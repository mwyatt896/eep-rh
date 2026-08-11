import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeCompletedProfileBoundary
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceAwareBoundaryRelation

/-!
# Source/normal coupling audit on the fused Hodge carrier

The fused carrier retains both the full theta energy profile and the
authenticated affine theta-source detail.  This file checks the first H4
candidate: put the already proved conservative source boundary relation in
direct sum with the profile-valued Fold normal.

That direct sum is honest but insufficient.  Primitive Hat coarsening makes
the source detail orthogonal to every coherently refined visible parent, and
the source boundary relation has zero Green defect.  Consequently the direct
sum contributes no cross term and leaves the signed Fold flux unchanged.
At a completed native-Xi zero, nonnegativity of that flux is still exactly
the forward critical-line inequality.

This is a kill-gate theorem, not a new assumption: the remaining H4 operator
must contain a genuine, incidence-derived off-diagonal source/normal port.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeSourceNormalCouplingAudit

open scoped RealInnerProductSpace
open NativeCanonicalEulerFusedHodgeCompletedProfileBoundary
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceAwareBoundaryRelation
open NativeProfileFaithfulHatThetaSourceSystemNode

noncomputable section

/-! ## Orthogonality of the two existing channels -/

/-- The authenticated source detail is orthogonal to the coherently refined
full theta-energy parent.  Thus simply adjoining that detail cannot alter the
parent-channel normal trace. -/
theorem fusedThetaVisible_orthogonal_sourceDetail
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau) :
    inner ℂ
        (thetaProfileOccurrenceW 0 (fusedThetaProfileHatState cutoff))
        (thetaSourceOccurrenceDetail (fusedThetaSourceProfile cutoff)) = 0 := by
  have h := thetaProfileOccurrence_visible_orthogonal_detail_cross 0
    (thetaProfileOccurrenceW 0 (fusedThetaProfileHatState cutoff))
    (thetaSourceOccurrenceSeed (fusedThetaSourceProfile cutoff))
  simpa [thetaSourceOccurrenceDetail] using h

/-! ## The block-diagonal candidate -/

/-- Green readout of the block-diagonal combination of the Fold normal and
the fixed conservative theta-source relation. -/
def directSumSourceNormalGreen
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau) : ℝ :=
  NativeEulerCAPAugmentedSignedGreen.signedGreenFlux
      (fusedThetaProfileScalePort cutoff) +
    (thetaSourceAwareBoundaryGreenForm
      (canonicalThetaSourceBoundaryTrace (fusedThetaSourceProfile cutoff))
      (canonicalThetaSourceBoundaryTrace (fusedThetaSourceProfile cutoff))).re

/-- The conservative source summand has zero Green defect, so the direct sum
is exactly the original signed Fold flux. -/
theorem directSumSourceNormalGreen_eq_scaleFlux
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau) :
    directSumSourceNormalGreen cutoff =
      NativeEulerCAPAugmentedSignedGreen.signedGreenFlux
        (fusedThetaProfileScalePort cutoff) := by
  rw [directSumSourceNormalGreen,
    canonicalThetaSourceBoundaryTrace_green_zero]
  simp

/-! ## Completed acceptance firewall -/

/-- The completed block-diagonal candidate.  Its source summand is absent
from the formula because the preceding theorem proves that summand has
identically zero Green defect at every finite cutoff. -/
def completedDirectSumSourceNormalGreen
    {sigma tau : ℝ}
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) : ℝ :=
  NativeEulerCAPAugmentedSignedGreen.signedGreenFlux
    (completedFusedThetaProfileScalePort hzero)

/-- Direct-sum source routing does not independently produce positivity: at
one native-Xi zero its nonnegativity is exactly the forward critical-line
inequality. -/
theorem completedDirectSumSourceNormalGreen_nonnegative_iff_sigma_le_half
    {sigma tau : ℝ}
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    0 ≤ completedDirectSumSourceNormalGreen hzero ↔
      sigma ≤ (1 / 2 : ℝ) := by
  exact completedProfileFlux_nonnegative_iff_sigma_le_half hzero

end

end NativeCanonicalEulerFusedHodgeSourceNormalCouplingAudit
end AnalyticEEP
end HatHull
end EEPRH
