import EEPRH.AnalyticEEP.NativeFiniteThetaMellinTranslationCovariance
import EEPRH.AnalyticEEP.NativeCenteredThetaGaugePencil

/-!
# Audit of the full-profile scale defect

The corrected carrier-first construction translates the complete continuous
theta/CAP profile and performs the Mellin readout only afterwards.  This file
tests the next proposed finite Green step against the authenticated Hat
refinement/coarsening maps.

The outcome is exact.  Translation commutes with legal refinement, so the
difference between translated refinement and Mellin-scaled refinement remains
entirely in the visible refinement range.  Its authenticated Hat detail is
zero, and coarsening returns the complete parent-scale defect.  Consequently
the existing occurrence-detail projector cannot supply the desired positive
Green remainder for this scale comparison.

The final theorems also record the spectral strength of replacing that missing
remainder by an exact eigenrelation: because logarithmic translation is
unitary, a nonzero centered Mellin eigenmode has unit-modulus multiplier, which
forces the centered parameter to be real.  No Xi zero or RH proposition is
used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeThetaProfileScaleGreenAudit

open NativeCenteredThetaGaugePencil
open NativeContinuousThetaCAPHilbertCarrier
open NativeFiniteThetaMellinTranslationCovariance
open NativeProfileFaithfulHatThetaFiniteIntertwining
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSynthesis
open NativeThetaProfileLogShift
open NativeThetaProfileOccurrenceScaleAction

noncomputable section

/-- Difference between translating a legally refined full profile and
multiplying that refinement by a scalar. -/
def thetaProfileOccurrenceScaleDefect
    (depth : ℕ) (a : ℝ) (scalar : ℂ)
    (parent : ThetaProfileParentHilbert depth) :
    ThetaProfileOccurrenceHilbert depth :=
  thetaProfileHatLogShiftEquiv depth.succ a
      (thetaProfileOccurrenceW depth parent) -
    scalar • thetaProfileOccurrenceW depth parent

/-- The entire occurrence-scale defect is itself a coherent legal refinement
of the parent-scale defect. -/
theorem thetaProfileOccurrenceScaleDefect_eq_refined
    (depth : ℕ) (a : ℝ) (scalar : ℂ)
    (parent : ThetaProfileParentHilbert depth) :
    thetaProfileOccurrenceScaleDefect depth a scalar parent =
      thetaProfileOccurrenceW depth
        (thetaProfileHatLogShiftEquiv depth a parent - scalar • parent) := by
  unfold thetaProfileOccurrenceScaleDefect
  rw [← thetaProfileOccurrenceW_logShift]
  rw [map_sub, map_smul]

/-- Therefore the existing authenticated Hat-detail projector sees no scale
defect at all. -/
theorem thetaProfileOccurrenceDetail_scaleDefect
    (depth : ℕ) (a : ℝ) (scalar : ℂ)
    (parent : ThetaProfileParentHilbert depth) :
    thetaProfileOccurrenceDetail depth
        (thetaProfileOccurrenceScaleDefect depth a scalar parent) = 0 := by
  rw [thetaProfileOccurrenceScaleDefect_eq_refined]
  exact thetaProfileOccurrenceDetail_refined depth _

/-- Coarsening retains the whole parent-scale defect.  Nothing is routed into
the orthogonal occurrence-detail channel by the fixed scale translation. -/
theorem thetaProfileOccurrenceP_scaleDefect
    (depth : ℕ) (a : ℝ) (scalar : ℂ)
    (parent : ThetaProfileParentHilbert depth) :
    thetaProfileOccurrenceP depth
        (thetaProfileOccurrenceScaleDefect depth a scalar parent) =
      thetaProfileHatLogShiftEquiv depth a parent - scalar • parent := by
  rw [thetaProfileOccurrenceScaleDefect_eq_refined]
  exact thetaProfileOccurrenceP_W depth _

/-- The proposed Green remainder obtained from authenticated occurrence detail
is identically zero for the scale defect. -/
theorem thetaProfileOccurrenceScaleDefect_detailEnergy
    (depth : ℕ) (a : ℝ) (scalar : ℂ)
    (parent : ThetaProfileParentHilbert depth) :
    ‖thetaProfileOccurrenceDetail depth
        (thetaProfileOccurrenceScaleDefect depth a scalar parent)‖ ^ 2 = 0 := by
  rw [thetaProfileOccurrenceDetail_scaleDefect]
  simp

/-- Canonical finite Euler--theta parent in the authenticated Hat tower. -/
def canonicalFiniteEulerThetaParent
    (depth : ℕ) (radius : ℝ) (alpha : ℂ) :
    ThetaProfileParentHilbert depth :=
  thetaProfileHatJ depth (finiteThetaEnergyProfile radius alpha)

/-- Specialization of the finite audit to the genuine canonical Euler--theta
current.  Even here the translated/Mellin-scaled discrepancy is visible
refinement, not orthogonal Hat detail. -/
theorem canonicalFiniteEulerTheta_scaleDefect_detail_eq_zero
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ) :
    thetaProfileOccurrenceDetail depth
        (thetaProfileOccurrenceScaleDefect depth a
          (centeredThetaLogMellinMultiplier alpha a)
          (canonicalFiniteEulerThetaParent depth radius alpha)) = 0 :=
  thetaProfileOccurrenceDetail_scaleDefect depth a _ _

/-- Coarsening the canonical discrepancy recovers exactly the unresolved
parent-scale discrepancy. -/
theorem canonicalFiniteEulerTheta_scaleDefect_coarsening
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ) :
    thetaProfileOccurrenceP depth
        (thetaProfileOccurrenceScaleDefect depth a
          (centeredThetaLogMellinMultiplier alpha a)
          (canonicalFiniteEulerThetaParent depth radius alpha)) =
      thetaProfileHatLogShiftEquiv depth a
          (canonicalFiniteEulerThetaParent depth radius alpha) -
        centeredThetaLogMellinMultiplier alpha a •
          canonicalFiniteEulerThetaParent depth radius alpha :=
  thetaProfileOccurrenceP_scaleDefect depth a _ _

/-! ## What an exact state-level Mellin eigenrelation would imply -/

/-- A nonzero eigenvector of the unitary log-scale translation can only have
a unit-modulus eigenvalue. -/
theorem norm_eq_one_of_thetaProfileLogShift_eq_smul
    (a : ℝ) (scalar : ℂ)
    {state : ContinuousThetaCAPCoefficientHilbert}
    (hstate : state ≠ 0)
    (heigen : thetaProfileLogShift a state = scalar • state) :
    ‖scalar‖ = 1 := by
  have hnorm := congrArg norm heigen
  rw [norm_thetaProfileLogShift, norm_smul] at hnorm
  have hpositive : 0 < ‖state‖ := norm_pos_iff.mpr hstate
  nlinarith [norm_nonneg scalar]

/-- Norm of the centered Mellin translation character. -/
theorem norm_centeredThetaLogMellinMultiplier
    (alpha : ℂ) (a : ℝ) :
    ‖centeredThetaLogMellinMultiplier alpha a‖ =
      Real.exp (-alpha.im * a) := by
  unfold centeredThetaLogMellinMultiplier thetaLogMellinMultiplier
  rw [Complex.norm_exp]
  congr 1
  simp

/-- If a nonzero complete profile were an exact centered Mellin eigenmode for
a nontrivial logarithmic shift, its centered parameter would have to be real.
This is already the center-line selection statement in native coordinates. -/
theorem centeredParameter_im_eq_zero_of_exactScaleEigenmode
    {a : ℝ} (ha : a ≠ 0) (alpha : ℂ)
    {state : ContinuousThetaCAPCoefficientHilbert}
    (hstate : state ≠ 0)
    (heigen : thetaProfileLogShift a state =
      centeredThetaLogMellinMultiplier alpha a • state) :
    alpha.im = 0 := by
  have hunit := norm_eq_one_of_thetaProfileLogShift_eq_smul
    a (centeredThetaLogMellinMultiplier alpha a) hstate heigen
  rw [norm_centeredThetaLogMellinMultiplier] at hunit
  have hexpZero :
      Real.exp (-alpha.im * a) = Real.exp 0 := by
    simpa using hunit
  have hexponent : -alpha.im * a = 0 :=
    Real.exp_injective hexpZero
  rcases mul_eq_zero.mp hexponent with him | haZero
  · linarith
  · exact (ha haZero).elim

/-- In the classical `(sigma,tau)` parametrization the exact nonzero scale
eigenrelation forces `sigma = 1/2`. -/
theorem sigma_eq_half_of_exactScaleEigenmode
    {a : ℝ} (ha : a ≠ 0) (sigma tau : ℝ)
    {state : ContinuousThetaCAPCoefficientHilbert}
    (hstate : state ≠ 0)
    (heigen : thetaProfileLogShift a state =
      centeredThetaLogMellinMultiplier
        (centeredSpectralParameter sigma tau) a • state) :
    sigma = (1 / 2 : ℝ) := by
  apply (centeredSpectralParameter_im_eq_zero_iff sigma tau).mp
  exact centeredParameter_im_eq_zero_of_exactScaleEigenmode
    ha (centeredSpectralParameter sigma tau) hstate heigen

end

end NativeThetaProfileScaleGreenAudit
end AnalyticEEP
end HatHull
end EEPRH
