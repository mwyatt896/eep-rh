import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeSourceNormalCouplingAudit

/-!
# The existing source return versus the fused physical normal

The first H4 audit proved that a block-diagonal sum of the conservative
theta-source router and the Fold normal cannot change the signed boundary
flux.  This file tests the stronger-looking use of the router's *visible
return* itself.

Both the full profile Fold value/normal and the authenticated source detail
are placed in the same occurrence Hilbert space.  Primitive Hat refinement
puts the Fold pair in the visible range, whereas the source return lies in
the orthogonal detail range.  Consequently adding the existing return to the
normal still contributes no mixed Green term.  Adjoint coarsening also kills
that return exactly.

Thus the already constructed conditional-expectation router is not the
missing source-to-normal Hodge map.  H4 needs a new physical/AP cross-role
trace which does not factor through ordinary parent coarsening.  No Xi zero,
sign, admission, critical-line, or RH premise is used below.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeSourceNormalReturnAudit

open scoped RealInnerProductSpace
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceSystemNode

noncomputable section

/-! ## All traces in one profile-faithful occurrence carrier -/

/-- Refined physical terminal value of the complete theta profile. -/
def fusedRefinedProfileValue
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileOccurrenceW 0 (fusedThetaProfileScalePort cutoff).value

/-- Refined physical inward normal of that same complete theta profile. -/
def fusedRefinedProfileNormal
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileOccurrenceW 0 (fusedThetaProfileScalePort cutoff).normalFlux

/-- Visible return produced by the already authenticated source-memory node. -/
def fusedExistingSourceVisibleReturn
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileOccurrenceHilbert 0 :=
  (thetaSourceSystemNodeOutput
      (fusedThetaProfileHatState cutoff)
      (fusedThetaSourceProfile cutoff)).visible -
    (thetaSourceSystemNodeInput
      (fusedThetaProfileHatState cutoff)
      (fusedThetaSourceProfile cutoff)).visible

/-- The node's visible return is exactly its authenticated Hat detail. -/
theorem fusedExistingSourceVisibleReturn_eq_detail
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedExistingSourceVisibleReturn cutoff =
      thetaSourceOccurrenceDetail (fusedThetaSourceProfile cutoff) := by
  simp [fusedExistingSourceVisibleReturn,
    thetaSourceSystemNodeOutput, thetaSourceSystemNodeInput]

/-! ## Exact orthogonality obstruction -/

/-- The refined terminal value is orthogonal to the existing source return. -/
theorem fusedRefinedProfileValue_orthogonal_sourceReturn
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    inner ℂ (fusedRefinedProfileValue cutoff)
        (fusedExistingSourceVisibleReturn cutoff) = 0 := by
  rw [fusedExistingSourceVisibleReturn_eq_detail]
  have h := thetaProfileOccurrence_visible_orthogonal_detail_cross 0
    (fusedRefinedProfileValue cutoff)
    (thetaSourceOccurrenceSeed (fusedThetaSourceProfile cutoff))
  simpa [fusedRefinedProfileValue, thetaSourceOccurrenceDetail] using h

/-- The refined Fold normal is also orthogonal to the source return. -/
theorem fusedRefinedProfileNormal_orthogonal_sourceReturn
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    inner ℂ (fusedRefinedProfileNormal cutoff)
        (fusedExistingSourceVisibleReturn cutoff) = 0 := by
  rw [fusedExistingSourceVisibleReturn_eq_detail]
  have h := thetaProfileOccurrence_visible_orthogonal_detail_cross 0
    (fusedRefinedProfileNormal cutoff)
    (thetaSourceOccurrenceSeed (fusedThetaSourceProfile cutoff))
  simpa [fusedRefinedProfileNormal, thetaSourceOccurrenceDetail] using h

/-- Adjoint parent coarsening kills the existing source return. -/
theorem fusedExistingSourceVisibleReturn_coarsens_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    thetaProfileOccurrenceP 0
      (fusedExistingSourceVisibleReturn cutoff) = 0 := by
  rw [fusedExistingSourceVisibleReturn_eq_detail]
  exact thetaProfileOccurrenceP_detail 0
    (thetaSourceOccurrenceSeed (fusedThetaSourceProfile cutoff))

/-- Hence every proposed source-to-normal transfer which first forgets
detail by ordinary parent coarsening sends this genuine source return to
zero. -/
theorem coarseningFactoredTransfer_sourceReturn_eq_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (transfer : ThetaProfileParentHilbert 0 →ₗ[ℂ]
      ThetaProfileParentHilbert 0) :
    transfer (thetaProfileOccurrenceP 0
      (fusedExistingSourceVisibleReturn cutoff)) = 0 := by
  rw [fusedExistingSourceVisibleReturn_coarsens_zero]
  exact transfer.map_zero

/-! ## The exact next interface -/

/-- A candidate physical Hodge transfer must act directly on the
authenticated occurrence detail; it cannot be reconstructed after parent
coarsening.  The predicate records only the required typed comparison and
does not assert that such a transfer exists. -/
def RealizesFusedSourceNormal
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (transfer : ThetaProfileOccurrenceHilbert 0 →ₗ[ℂ]
      ThetaProfileParentHilbert 0) : Prop :=
  transfer (fusedExistingSourceVisibleReturn cutoff) =
    (fusedThetaProfileScalePort cutoff).normalFlux

/-- No transfer factoring through ordinary coarsening can realize a nonzero
Fold normal.  This is the precise reason the remaining H4 map must use the
physical role-labelled/AP collar, not merely the old visible/detail
projection. -/
theorem not_realizesFusedSourceNormal_of_factors_through_coarsening
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (post : ThetaProfileParentHilbert 0 →ₗ[ℂ]
      ThetaProfileParentHilbert 0)
    (hnormal : (fusedThetaProfileScalePort cutoff).normalFlux ≠ 0) :
    ¬ RealizesFusedSourceNormal cutoff
      (post.comp (thetaProfileOccurrenceP 0).toLinearMap) := by
  intro hrealizes
  unfold RealizesFusedSourceNormal at hrealizes
  have hzero :
      (post.comp (thetaProfileOccurrenceP 0).toLinearMap)
          (fusedExistingSourceVisibleReturn cutoff) = 0 := by
    change post (thetaProfileOccurrenceP 0
      (fusedExistingSourceVisibleReturn cutoff)) = 0
    rw [fusedExistingSourceVisibleReturn_coarsens_zero]
    exact post.map_zero
  exact hnormal (hrealizes ▸ hzero)

end

end NativeCanonicalEulerFusedHodgeSourceNormalReturnAudit
end AnalyticEEP
end HatHull
end EEPRH
