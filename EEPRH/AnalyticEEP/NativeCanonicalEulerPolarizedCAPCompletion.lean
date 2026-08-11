import EEPRH.AnalyticEEP.NativeCanonicalEulerPolarizedCAPProjection
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaCutoffCompletion

/-!
# Completion of the polarized canonical Euler CAP boundary

The finite polarized occurrence identity is continuous under the already
proved symmetric theta cutoff exhaustion.  This file carries it to the
completed Xi-zero theta profile at every fixed authenticated Hat depth.

The completion is unconditional once the centered Xi seam supplies the
canonical `L²` state.  It does not assert that the completed polarized
boundary vanishes: that is the remaining Euler/Xi Green identification.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerPolarizedCAPCompletion

open Filter
open NativeCanonicalEulerPolarizedCAPProjection
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeFiniteThetaMellinTranslationCovariance
open NativeHedenmalmThetaGaugeCandidate
open NativeProfileFaithfulHatThetaCutoffCompletion
open NativeProfileFaithfulHatThetaFiniteIntertwining
open NativeProfileFaithfulHatThetaSynthesis
open NativeThetaProfileOccurrenceScaleAction
open NativeThetaProfileScaleGreenAudit

noncomputable section

/-- Completed canonical Euler--theta parent at one authenticated Hat depth. -/
def completedCanonicalEulerThetaParent
    (depth : ℕ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    ThetaProfileHatHilbert depth :=
  thetaProfileHatJ depth
    (canonicalThetaCoefficientProfile alpha hzero)

/-- Completed translated canonical current. -/
def completedCanonicalEulerTranslatedCurrent
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    ThetaProfileHatHilbert depth :=
  thetaProfileHatLogShiftEquiv depth a
    (completedCanonicalEulerThetaParent depth alpha hzero)

/-- Completed Mellin reference current. -/
def completedCanonicalEulerMellinReference
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    ThetaProfileHatHilbert depth :=
  centeredThetaLogMellinMultiplier alpha a •
    completedCanonicalEulerThetaParent depth alpha hzero

/-- Completed translated-minus-Mellin mismatch. -/
def completedCanonicalEulerScaleDefect
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    ThetaProfileHatHilbert depth :=
  completedCanonicalEulerTranslatedCurrent depth a alpha hzero -
    completedCanonicalEulerMellinReference depth a alpha hzero

/-- Completed phase-sensitive CAP boundary. -/
def completedCanonicalEulerPolarizedCAPBoundary
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) : ℝ :=
  RCLike.re (inner ℂ
    (completedCanonicalEulerScaleDefect depth a alpha hzero)
    (completedCanonicalEulerMellinReference depth a alpha hzero))

/-- Completed translation--Mellin correlation before subtracting the
reference energy. -/
def completedCanonicalEulerThetaScaleCorrelation
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) : ℝ :=
  RCLike.re (inner ℂ
    (completedCanonicalEulerTranslatedCurrent depth a alpha hzero)
    (completedCanonicalEulerMellinReference depth a alpha hzero))

/-- The completed canonical Hat-profile state is nonzero. -/
theorem completedCanonicalEulerThetaParent_ne_zero
    (depth : ℕ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    completedCanonicalEulerThetaParent depth alpha hzero ≠ 0 := by
  simpa [completedCanonicalEulerThetaParent,
    canonicalThetaProfileHatTower, thetaProfileHatTowerOf] using
      (canonicalThetaProfileHatTower_state_ne_zero alpha hzero depth)

/-- Exact completed expansion of the polarized boundary. -/
theorem completedCanonicalEulerPolarizedCAPBoundary_expansion
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    completedCanonicalEulerPolarizedCAPBoundary depth a alpha hzero =
      completedCanonicalEulerThetaScaleCorrelation depth a alpha hzero -
        ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2 *
          ‖completedCanonicalEulerThetaParent depth alpha hzero‖ ^ 2 := by
  unfold completedCanonicalEulerPolarizedCAPBoundary
    completedCanonicalEulerScaleDefect
    completedCanonicalEulerThetaScaleCorrelation
    completedCanonicalEulerMellinReference
  rw [inner_sub_left, map_sub]
  have hnorm :
      RCLike.re (inner ℂ
          (centeredThetaLogMellinMultiplier alpha a •
            completedCanonicalEulerThetaParent depth alpha hzero)
          (centeredThetaLogMellinMultiplier alpha a •
            completedCanonicalEulerThetaParent depth alpha hzero)) =
        ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2 *
          ‖completedCanonicalEulerThetaParent depth alpha hzero‖ ^ 2 := by
    rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), norm_smul]
    ring
  rw [hnorm]

/-- Vanishing of the completed polarized boundary is exactly the completed
Mellin correlation identity. -/
theorem completedCanonicalEulerPolarizedCAPBoundary_eq_zero_iff
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    completedCanonicalEulerPolarizedCAPBoundary depth a alpha hzero = 0 ↔
      completedCanonicalEulerThetaScaleCorrelation depth a alpha hzero =
        ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2 *
          ‖completedCanonicalEulerThetaParent depth alpha hzero‖ ^ 2 := by
  rw [completedCanonicalEulerPolarizedCAPBoundary_expansion]
  constructor <;> intro h
  · linarith
  · rw [h]
    ring

/-- A closed completed polarized boundary gives the signed scale-defect
identity in the full positive Hat-profile carrier. -/
theorem completedCanonicalEuler_signedDefect_of_boundary_zero
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0)
    (hboundary :
      completedCanonicalEulerPolarizedCAPBoundary
        depth a alpha hzero = 0) :
    ‖completedCanonicalEulerScaleDefect depth a alpha hzero‖ ^ 2 =
      (1 - ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2) *
        ‖completedCanonicalEulerThetaParent depth alpha hzero‖ ^ 2 := by
  have hcorrelation :=
    (completedCanonicalEulerPolarizedCAPBoundary_eq_zero_iff
      depth a alpha hzero).mp hboundary
  unfold completedCanonicalEulerScaleDefect
    completedCanonicalEulerTranslatedCurrent
    completedCanonicalEulerMellinReference
  rw [norm_sub_sq (𝕜 := ℂ), norm_thetaProfileHatLogShift, norm_smul]
  unfold completedCanonicalEulerThetaScaleCorrelation
    completedCanonicalEulerTranslatedCurrent
    completedCanonicalEulerMellinReference at hcorrelation
  rw [hcorrelation]
  ring

/-- Because the completed canonical state is nonzero, boundary closure in
one direction forces the associated Mellin character to be contractive. -/
theorem norm_centeredThetaLogMellinMultiplier_le_one_of_completedBoundary
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0)
    (hboundary :
      completedCanonicalEulerPolarizedCAPBoundary
        depth a alpha hzero = 0) :
    ‖centeredThetaLogMellinMultiplier alpha a‖ ≤ 1 := by
  have hsigned := completedCanonicalEuler_signedDefect_of_boundary_zero
    depth a alpha hzero hboundary
  have hdefectNonneg :
      0 ≤ ‖completedCanonicalEulerScaleDefect
        depth a alpha hzero‖ ^ 2 := sq_nonneg _
  have hparentPos :
      0 < ‖completedCanonicalEulerThetaParent depth alpha hzero‖ ^ 2 := by
    exact sq_pos_of_pos
      (norm_pos_iff.mpr
        (completedCanonicalEulerThetaParent_ne_zero depth alpha hzero))
  rw [hsigned] at hdefectNonneg
  by_contra hnot
  have hgt : 1 < ‖centeredThetaLogMellinMultiplier alpha a‖ :=
    lt_of_not_ge hnot
  have hsquareGt :
      1 < ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2 := by
    nlinarith [norm_nonneg
      (centeredThetaLogMellinMultiplier alpha a)]
  have hfactorNeg :
      1 - ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2 < 0 :=
    sub_neg.mpr hsquareGt
  linarith [mul_neg_of_neg_of_pos hfactorNeg hparentPos]

/-- Closing the completed full-carrier boundary in both logarithmic
directions is already the centered critical-line conclusion.  This theorem
is the exact non-circular audit of the proposed Xi-seam identification. -/
theorem centeredParameter_im_eq_zero_of_twoSided_completedBoundary
    (depth : ℕ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0)
    (hforward :
      completedCanonicalEulerPolarizedCAPBoundary
        depth 1 alpha hzero = 0)
    (hbackward :
      completedCanonicalEulerPolarizedCAPBoundary
        depth (-1) alpha hzero = 0) :
    alpha.im = 0 := by
  have hf :=
    norm_centeredThetaLogMellinMultiplier_le_one_of_completedBoundary
      depth 1 alpha hzero hforward
  have hb :=
    norm_centeredThetaLogMellinMultiplier_le_one_of_completedBoundary
      depth (-1) alpha hzero hbackward
  rw [norm_centeredThetaLogMellinMultiplier,
    Real.exp_le_one_iff] at hf hb
  norm_num at hf hb
  linarith

/-- The actual finite Euler parents converge to the completed canonical
parent at every fixed Hat depth. -/
theorem canonicalFiniteEulerThetaParent_nat_tendsto
    (depth : ℕ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n : ℕ => canonicalFiniteEulerThetaParent
        depth (n : ℝ) alpha)
      atTop
      (nhds (completedCanonicalEulerThetaParent depth alpha hzero)) := by
  unfold canonicalFiniteEulerThetaParent
    completedCanonicalEulerThetaParent
  exact
    ((thetaProfileHatJ depth).continuous.tendsto
      (canonicalThetaCoefficientProfile alpha hzero)).comp
        (finiteThetaEnergyProfile_nat_tendsto alpha hzero)

/-- Translation preserves the cutoff completion. -/
theorem canonicalFiniteEulerTranslatedCurrent_nat_tendsto
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n : ℕ => canonicalFiniteEulerTranslatedCurrent
        depth (n : ℝ) a alpha)
      atTop
      (nhds (completedCanonicalEulerTranslatedCurrent
        depth a alpha hzero)) := by
  exact
    ((thetaProfileHatLogShiftEquiv depth a).continuous.tendsto
      (completedCanonicalEulerThetaParent depth alpha hzero)).comp
        (canonicalFiniteEulerThetaParent_nat_tendsto
          depth alpha hzero)

/-- Scalar Mellin reference preserves the cutoff completion. -/
theorem canonicalFiniteEulerMellinReference_nat_tendsto
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n : ℕ => canonicalFiniteEulerMellinReference
        depth (n : ℝ) a alpha)
      atTop
      (nhds (completedCanonicalEulerMellinReference
        depth a alpha hzero)) := by
  exact Tendsto.const_smul
    (canonicalFiniteEulerThetaParent_nat_tendsto depth alpha hzero)
    (centeredThetaLogMellinMultiplier alpha a)

/-- The complete scale defect preserves the cutoff completion. -/
theorem canonicalFiniteEulerScaleDefect_nat_tendsto
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n : ℕ =>
        canonicalFiniteEulerTranslatedCurrent depth (n : ℝ) a alpha -
          canonicalFiniteEulerMellinReference depth (n : ℝ) a alpha)
      atTop
      (nhds (completedCanonicalEulerScaleDefect
        depth a alpha hzero)) := by
  exact
    (canonicalFiniteEulerTranslatedCurrent_nat_tendsto
      depth a alpha hzero).sub
    (canonicalFiniteEulerMellinReference_nat_tendsto
      depth a alpha hzero)

/-- The finite polarized CAP boundaries converge to the completed boundary.
This uses the full Hilbert inner product, not a scalar Xi readout. -/
theorem canonicalFiniteEulerPolarizedCAPBoundary_nat_tendsto
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n : ℕ => canonicalFiniteEulerPolarizedCAPBoundary
        depth role (n : ℝ) a alpha)
      atTop
      (nhds (completedCanonicalEulerPolarizedCAPBoundary
        depth a alpha hzero)) := by
  have hinner := Filter.Tendsto.inner (𝕜 := ℂ)
    (canonicalFiniteEulerScaleDefect_nat_tendsto
      depth a alpha hzero)
    (canonicalFiniteEulerMellinReference_nat_tendsto
      depth a alpha hzero)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hinner
  apply hre.congr'
  filter_upwards with n
  rw [canonicalFiniteEulerPolarizedCAPBoundary_eq_parent]
  rfl

/-- Completed correlation identification is exactly vanishing of the
completed full-carrier boundary. -/
def CompletedCanonicalEulerMellinCorrelationIdentified
    (depth : ℕ) (a : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) : Prop :=
  completedCanonicalEulerPolarizedCAPBoundary
    depth a alpha hzero = 0

end

end NativeCanonicalEulerPolarizedCAPCompletion
end AnalyticEEP
end HatHull
end EEPRH
