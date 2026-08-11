import EEPRH.AnalyticEEP.NativeArithmeticScaleProfileColligation
import EEPRH.AnalyticEEP.NativeThetaProfileScaleGreenAudit

/-!
# Canonical Euler current in the authenticated arithmetic--scale colligation

This file performs the promised specialization to the canonical finite
Euler--theta current.  The current is constructed first in the complete
continuous theta/CAP profile and only then inserted into the Hat hierarchy.
The role/orientation connection is fixed independently of the spectral
parameter.

The main finite result is an exact positive routing law for the complete
translation/Mellin mismatch.  The final expansion records exactly what that
law does and does not identify: its input is the *norm of the full mismatch*,
which contains a translation--Mellin correlation term.  Hence this new
reservoir is real and non-circular, but a signed Green law still requires an
independent identification of that correlation with the exterior Euler/Xi
seam.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerArithmeticScaleRouting

open scoped ComplexConjugate
open NativeArithmeticScaleProfileColligation
open NativeEEPRoleLabelledHyperseam
open NativeFiniteThetaMellinTranslationCovariance
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeThetaProfileOccurrenceScaleAction
open NativeThetaProfileScaleGreenAudit

noncomputable section

/-- Complete canonical finite Euler--theta defect before occurrence
coarsening. -/
def canonicalFiniteEulerArithmeticScaleParentDefect
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ) :
    ThetaProfileParentHilbert depth :=
  thetaProfileArithmeticScaleParentDefect depth a
    (centeredThetaLogMellinMultiplier alpha a)
    (canonicalFiniteEulerThetaParent depth radius alpha)

/-- Role-dependent authenticated occurrence routing of the canonical
Euler--theta defect. -/
def canonicalFiniteEulerArithmeticScaleOccurrenceDefect
    (depth : ℕ) (role : EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) :
    ThetaProfileOccurrenceHilbert depth :=
  thetaProfileArithmeticScaleOccurrenceDefect depth role a
    (centeredThetaLogMellinMultiplier alpha a)
    (canonicalFiniteEulerThetaParent depth radius alpha)

/-- The occurrence discrepancy is exactly the fixed role-dependent lift of
the canonical parent discrepancy. -/
theorem canonicalFiniteEulerArithmeticScaleOccurrenceDefect_eq
    (depth : ℕ) (role : EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) :
    canonicalFiniteEulerArithmeticScaleOccurrenceDefect
        depth role radius a alpha =
      thetaProfileHatLogShiftEquiv depth.succ a
          (thetaProfileArithmeticScaleOccurrenceLift depth role
            (canonicalFiniteEulerThetaParent depth radius alpha)) -
        centeredThetaLogMellinMultiplier alpha a •
          thetaProfileArithmeticScaleOccurrenceLift depth role
            (canonicalFiniteEulerThetaParent depth radius alpha) :=
  thetaProfileArithmeticScaleOccurrenceDefect_eq depth role a _ _

/-- The canonical mismatch is routed into a visible parent term and a
genuine positive arithmetic--scale reservoir. -/
theorem canonicalFiniteEulerArithmeticScale_energyLedger
    (depth : ℕ) (role : EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) :
    ‖canonicalFiniteEulerArithmeticScaleParentDefect
        depth radius a alpha‖ ^ 2 =
      ‖thetaProfileArithmeticScaleVisibleParent depth role
          (canonicalFiniteEulerArithmeticScaleParentDefect
            depth radius a alpha)‖ ^ 2 +
        ‖thetaProfileArithmeticScaleReservoir depth role
          (canonicalFiniteEulerArithmeticScaleParentDefect
            depth radius a alpha)‖ ^ 2 :=
  thetaProfileArithmeticScaleDefect_energyLedger depth role a _ _

/-- Exact translation--Mellin correlation retained by the canonical defect.
It is this signed quantity, rather than the positive reservoir by itself,
that a later Euler/Xi Green theorem must identify with the exterior seam. -/
def canonicalFiniteEulerThetaScaleCorrelation
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ) : ℝ :=
  RCLike.re (inner ℂ
    (thetaProfileHatLogShiftEquiv depth a
      (canonicalFiniteEulerThetaParent depth radius alpha))
    (centeredThetaLogMellinMultiplier alpha a •
      canonicalFiniteEulerThetaParent depth radius alpha))

/-- Exact norm expansion of the canonical routed mismatch.  The logarithmic
shift is unitary, but the signed cross-correlation remains. -/
theorem canonicalFiniteEulerArithmeticScale_parentDefect_expansion
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ) :
    ‖canonicalFiniteEulerArithmeticScaleParentDefect
        depth radius a alpha‖ ^ 2 =
      ‖canonicalFiniteEulerThetaParent depth radius alpha‖ ^ 2 -
        2 * canonicalFiniteEulerThetaScaleCorrelation
          depth radius a alpha +
        (‖centeredThetaLogMellinMultiplier alpha a‖ *
          ‖canonicalFiniteEulerThetaParent depth radius alpha‖) ^ 2 := by
  unfold canonicalFiniteEulerArithmeticScaleParentDefect
    thetaProfileArithmeticScaleParentDefect
    canonicalFiniteEulerThetaScaleCorrelation
  rw [norm_sub_sq (𝕜 := ℂ), norm_thetaProfileHatLogShift, norm_smul]

/-- The new incidence is genuinely Fold-graded: the three degree-one source
roles still have zero detail, so only collar/boundary routing can contribute
the new side reservoir. -/
theorem canonicalFiniteEulerArithmeticScale_sourceReservoir_zero
    (depth : ℕ) (role : EEPPortRole)
    (hrole :
      NativeArithmeticScaleIncidenceCell.eepRoleResidualScaleDegree role = 0)
    (radius a : ℝ) (alpha : ℂ) :
    thetaProfileArithmeticScaleReservoir depth role
        (canonicalFiniteEulerArithmeticScaleParentDefect
          depth radius a alpha) = 0 :=
  thetaProfileArithmeticScaleReservoir_sourceRole depth role hrole _

/-- At zero translation the fixed colligation remains a valid positive
ledger for every multiplier.  This finite fact makes explicit that the
colligation alone does not select a spectral parameter; the selection must
enter through a separately proved Euler/Xi boundary correlation law. -/
theorem arithmeticScale_zeroTranslation_ledger
    (depth : ℕ) (role : EEPPortRole) (scalar : ℂ)
    (state : ThetaProfileParentHilbert depth) :
    ‖thetaProfileArithmeticScaleParentDefect depth 0 scalar state‖ ^ 2 =
      ‖thetaProfileArithmeticScaleVisibleParent depth role
          (thetaProfileArithmeticScaleParentDefect depth 0 scalar state)‖ ^ 2 +
        ‖thetaProfileArithmeticScaleReservoir depth role
          (thetaProfileArithmeticScaleParentDefect depth 0 scalar state)‖ ^ 2 :=
  thetaProfileArithmeticScaleDefect_energyLedger depth role 0 scalar state

/-! ## Exact boundary between routing and spectral selection -/

/-- The additional arithmetic statement needed to turn the positive mismatch
ledger into a signed Mellin Green law.  It identifies the scale/Mellin
cross-correlation for the *canonical* Euler current.  This is intentionally a
named predicate rather than an assumption hidden in the colligation. -/
def CanonicalFiniteEulerMellinCorrelationIdentified
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ) : Prop :=
  canonicalFiniteEulerThetaScaleCorrelation depth radius a alpha =
    ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2 *
      ‖canonicalFiniteEulerThetaParent depth radius alpha‖ ^ 2

/-- Correlation identification is sufficient for the desired signed defect
law. -/
theorem signedMellinDefect_of_correlationIdentified
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ)
    (hcorrelation : CanonicalFiniteEulerMellinCorrelationIdentified
      depth radius a alpha) :
    ‖canonicalFiniteEulerArithmeticScaleParentDefect
        depth radius a alpha‖ ^ 2 =
      (1 - ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2) *
        ‖canonicalFiniteEulerThetaParent depth radius alpha‖ ^ 2 := by
  rw [canonicalFiniteEulerArithmeticScale_parentDefect_expansion]
  unfold CanonicalFiniteEulerMellinCorrelationIdentified at hcorrelation
  rw [hcorrelation]
  ring

/-- Conversely, the signed defect law already contains exactly the missing
correlation identification. -/
theorem correlationIdentified_of_signedMellinDefect
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ)
    (hsigned :
      ‖canonicalFiniteEulerArithmeticScaleParentDefect
          depth radius a alpha‖ ^ 2 =
        (1 - ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2) *
          ‖canonicalFiniteEulerThetaParent depth radius alpha‖ ^ 2) :
    CanonicalFiniteEulerMellinCorrelationIdentified
      depth radius a alpha := by
  have hexpansion :=
    canonicalFiniteEulerArithmeticScale_parentDefect_expansion
      depth radius a alpha
  unfold CanonicalFiniteEulerMellinCorrelationIdentified
  rw [hsigned] at hexpansion
  linarith

/-- Thus the new positive colligation plus the missing correlation law forces
the Mellin multiplier to be contractive on every nonzero canonical finite
Euler current. -/
theorem norm_centeredThetaLogMellinMultiplier_le_one_of_correlationIdentified
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ)
    (hparent : canonicalFiniteEulerThetaParent depth radius alpha ≠ 0)
    (hcorrelation : CanonicalFiniteEulerMellinCorrelationIdentified
      depth radius a alpha) :
    ‖centeredThetaLogMellinMultiplier alpha a‖ ≤ 1 := by
  have hsigned := signedMellinDefect_of_correlationIdentified
    depth radius a alpha hcorrelation
  have hdefectNonneg :
      0 ≤ ‖canonicalFiniteEulerArithmeticScaleParentDefect
        depth radius a alpha‖ ^ 2 := sq_nonneg _
  have hparentPos :
      0 < ‖canonicalFiniteEulerThetaParent depth radius alpha‖ ^ 2 := by
    exact sq_pos_of_pos (norm_pos_iff.mpr hparent)
  have hmultiplierNonneg :
      0 ≤ ‖centeredThetaLogMellinMultiplier alpha a‖ := norm_nonneg _
  rw [hsigned] at hdefectNonneg
  by_contra hnot
  have hgt : 1 < ‖centeredThetaLogMellinMultiplier alpha a‖ :=
    lt_of_not_ge hnot
  have hsquareGt :
      1 < ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2 := by
    nlinarith
  have hfactorNeg :
      1 - ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2 < 0 :=
    sub_neg.mpr hsquareGt
  have hproductNeg := mul_neg_of_neg_of_pos hfactorNeg hparentPos
  linarith

/-- If the visible exterior seam closes as well, the positive residual
reservoir is exactly the signed Mellin defect.  This is the finite Green
identity sought by the overall RH route, with both of its logically distinct
inputs displayed. -/
theorem canonicalFiniteEulerArithmeticScale_signedGreen
    (depth : ℕ) (role : EEPPortRole)
    (radius a : ℝ) (alpha : ℂ)
    (hvisible :
      thetaProfileArithmeticScaleVisibleParent depth role
          (canonicalFiniteEulerArithmeticScaleParentDefect
            depth radius a alpha) = 0)
    (hcorrelation : CanonicalFiniteEulerMellinCorrelationIdentified
      depth radius a alpha) :
    (1 - ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2) *
        ‖canonicalFiniteEulerThetaParent depth radius alpha‖ ^ 2 =
      ‖thetaProfileArithmeticScaleReservoir depth role
        (canonicalFiniteEulerArithmeticScaleParentDefect
          depth radius a alpha)‖ ^ 2 := by
  have hledger := canonicalFiniteEulerArithmeticScale_energyLedger
    depth role radius a alpha
  have hsigned := signedMellinDefect_of_correlationIdentified
    depth radius a alpha hcorrelation
  rw [hvisible] at hledger
  have hledger' :
      ‖canonicalFiniteEulerArithmeticScaleParentDefect
          depth radius a alpha‖ ^ 2 =
        ‖thetaProfileArithmeticScaleReservoir depth role
          (canonicalFiniteEulerArithmeticScaleParentDefect
            depth radius a alpha)‖ ^ 2 := by
    simpa using hledger
  calc
    (1 - ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2) *
        ‖canonicalFiniteEulerThetaParent depth radius alpha‖ ^ 2 =
      ‖canonicalFiniteEulerArithmeticScaleParentDefect
        depth radius a alpha‖ ^ 2 := hsigned.symm
    _ = _ := hledger'

end

end NativeCanonicalEulerArithmeticScaleRouting
end AnalyticEEP
end HatHull
end EEPRH
