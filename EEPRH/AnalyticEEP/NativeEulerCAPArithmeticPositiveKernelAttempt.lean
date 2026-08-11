import EEPRH.AnalyticEEP.NativeEulerCAPMellinPositiveComparison

/-!
# The primitive arithmetic CAP positive-kernel attempt

The natural first differential proposed for the positive CAP kernel compares
the value transported by an authenticated theta source seam with the value
on the corresponding primitive Fold face.  This file evaluates that proposal
exactly on all sixty-six authenticated seams.

The result is structural: the existing router was defined to transport each
source seam exactly, so the source--target mismatch vanishes occurrence by
occurrence.  Consequently its positive sum-of-squares energy is identically
zero.  For a Mellin current with nonzero visible coefficient, identifying
this energy with the parameter-weighted scale flux is equivalent to the
critical-line equation.

Thus the existing seam graph authenticates arithmetic routing, but it cannot
also be the missing positive detail operator.  A successful kernel must use
additional centered scale/cross-role incidence; it cannot be the raw mismatch
of the already-commuting source and target traces.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPArithmeticPositiveKernelAttempt

open scoped BigOperators RealInnerProductSpace
open MeasureTheory
open NativeCriticalStripDependency
open NativeEulerCAPAuthenticatedThetaRouter
open NativeEulerCAPMellinPositiveComparison
open NativeEulerCAPThetaTailGluing
open NativeEulerMellinCrossCarrierFactorization
open NativePhaseHolomorphy
open NativeSpectralEulerHalfPlane
open NativeXiMellinProbabilityProjection
open NativeXiMellinWeightedReadout

noncomputable section

/-! ## The authenticated source--target seam differential -/

/-- The most direct local CAP differential: target Fold-face value minus the
authenticated source value on the same published CAP occurrence. -/
def authenticatedThetaCAPSeamMismatch
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus)
    (edge : AuthenticatedThetaCAPSeamEdge) : PhaseScalar :=
  thetaCAPFoldFaceState cutoff point annulus
      (seamTargetRole edge.kind, edge.occurrence) -
    authenticatedThetaCAPSeamCoefficient annulus edge

/-- Exact routing makes the primitive seam mismatch vanish on every
authenticated occurrence. -/
@[simp]
theorem authenticatedThetaCAPSeamMismatch_eq_zero
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus)
    (edge : AuthenticatedThetaCAPSeamEdge) :
    authenticatedThetaCAPSeamMismatch cutoff point annulus edge = 0 := by
  unfold authenticatedThetaCAPSeamMismatch
  rw [thetaCAPFoldFaceState_primitive]
  exact sub_self _

/-- Squared Euclidean phase energy of one primitive seam mismatch. -/
def authenticatedThetaCAPSeamMismatchEnergy
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus) : ℝ :=
  ∑ edge : AuthenticatedThetaCAPSeamEdge,
    ((phaseRe
        (authenticatedThetaCAPSeamMismatch cutoff point annulus edge)) ^ 2 +
      (phaseIm
        (authenticatedThetaCAPSeamMismatch cutoff point annulus edge)) ^ 2)

/-- The complete sixty-six-edge positive mismatch energy is zero. -/
@[simp]
theorem authenticatedThetaCAPSeamMismatchEnergy_eq_zero
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus) :
    authenticatedThetaCAPSeamMismatchEnergy cutoff point annulus = 0 := by
  simp [authenticatedThetaCAPSeamMismatchEnergy]

/-- In particular, the primitive seam mismatch energy is nonnegative, but
only vacuously: it contains no positive detail. -/
theorem authenticatedThetaCAPSeamMismatchEnergy_nonnegative
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus) :
    0 ≤ authenticatedThetaCAPSeamMismatchEnergy cutoff point annulus := by
  rw [authenticatedThetaCAPSeamMismatchEnergy_eq_zero]

/-! ## Exact comparison with the Mellin scale flux -/

/-- For a current with nonzero visible Mellin coefficient, the signed scale
flux vanishes exactly on the centered line. -/
theorem parameterWeightedVisibleScaleFlux_eq_zero_iff_centered
    (point : SpectralPoint)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure)
    (hread : weightedMellinReadout state ≠ 0) :
    parameterWeightedVisibleScaleFlux point state = 0 ↔
      point.1 = (1 / 2 : ℝ) := by
  constructor
  · intro hflux
    have hnorm : 0 < ‖weightedMellinReadout state‖ :=
      norm_pos_iff.mpr hread
    have hnormsq : 0 < ‖weightedMellinReadout state‖ ^ 2 :=
      sq_pos_of_pos hnorm
    unfold parameterWeightedVisibleScaleFlux at hflux
    have hsquare : hierarchyMultiplier point ^ 2 = 1 := by
      nlinarith
    have hmpos : 0 < hierarchyMultiplier point :=
      hierarchyMultiplier_pos point
    have hm : hierarchyMultiplier point = 1 := by
      nlinarith
    exact (hierarchyMultiplier_eq_one_iff_centered point).mp hm
  · intro hcenter
    have hm : hierarchyMultiplier point = 1 :=
      (hierarchyMultiplier_eq_one_iff_centered point).mpr hcenter
    simp [parameterWeightedVisibleScaleFlux, hm]

/-- The raw authenticated seam kernel realizes the parameter-weighted Mellin
scale flux precisely when the parameter is already centered. -/
theorem seamMismatchEnergy_eq_scaleFlux_iff_centered
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure)
    (hread : weightedMellinReadout state ≠ 0) :
    authenticatedThetaCAPSeamMismatchEnergy cutoff point annulus =
        parameterWeightedVisibleScaleFlux point state ↔
      point.1 = (1 / 2 : ℝ) := by
  rw [authenticatedThetaCAPSeamMismatchEnergy_eq_zero,
    eq_comm,
    parameterWeightedVisibleScaleFlux_eq_zero_iff_centered
      point state hread]

/-- Hence this natural primitive kernel cannot prove strict-right zero-mode
passivity: its energy is zero while the required signed flux is negative. -/
theorem seamMismatchEnergy_ne_scaleFlux_of_half_lt
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure)
    (hread : weightedMellinReadout state ≠ 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    authenticatedThetaCAPSeamMismatchEnergy cutoff point annulus ≠
      parameterWeightedVisibleScaleFlux point state := by
  intro hmatch
  have hcenter : point.1 = (1 / 2 : ℝ) :=
    (seamMismatchEnergy_eq_scaleFlux_iff_centered
      cutoff point annulus state hread).mp hmatch
  linarith

end

end NativeEulerCAPArithmeticPositiveKernelAttempt
end AnalyticEEP
end HatHull
end EEPRH
