import EEPRH.AnalyticEEP.NativeCanonicalEulerArithmeticScaleRouting

/-!
# Polarized CAP projection of the canonical Euler scale current

The positive arithmetic--scale colligation splits the norm of a complete
scale defect into visible and reservoir energies.  This file polarizes that
finite Pythagorean law.  It therefore retains the phase-sensitive cross term
which a norm-only ledger cannot see.

The resulting theorem is unconditional: the parent correlation is exactly
the sum of its visible and authenticated-reservoir correlations.  For the
canonical Euler current, the desired Mellin correlation is then equivalent
to vanishing of this complete polarized CAP boundary.  No Xi zero,
critical-line predicate, passivity statement, or RH proposition is used.

This is the finite full-carrier projection step.  It also records the exact
remaining interface: an exterior Euler/Xi Green theorem must identify this
polarized CAP boundary with the already constructed seam and endpoint terms.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerPolarizedCAPProjection

open NativeArithmeticScaleProfileColligation
open NativeCanonicalEulerArithmeticScaleRouting
open NativeEEPRoleLabelledHyperseam
open NativeFiniteThetaMellinTranslationCovariance
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeThetaProfileOccurrenceScaleAction
open NativeThetaProfileScaleGreenAudit

noncomputable section

/-! ## Polarization of the authenticated occurrence projection -/

/-- The full complex inner product splits across the visible occurrence
projection and its authenticated orthogonal detail. -/
theorem thetaProfileOccurrence_inner_decomposition
    (depth : ℕ)
    (left right : ThetaProfileOccurrenceHilbert depth) :
    inner ℂ left right =
      inner ℂ
        (thetaProfileOccurrenceVisible depth left)
        (thetaProfileOccurrenceVisible depth right) +
      inner ℂ
        (thetaProfileOccurrenceDetail depth left)
        (thetaProfileOccurrenceDetail depth right) := by
  symm
  calc
    inner ℂ
          (thetaProfileOccurrenceVisible depth left)
          (thetaProfileOccurrenceVisible depth right) +
        inner ℂ
          (thetaProfileOccurrenceDetail depth left)
          (thetaProfileOccurrenceDetail depth right) =
        inner ℂ
          (thetaProfileOccurrenceVisible depth left +
            thetaProfileOccurrenceDetail depth left)
          (thetaProfileOccurrenceVisible depth right +
            thetaProfileOccurrenceDetail depth right) := by
      rw [inner_add_left, inner_add_right, inner_add_right]
      rw [thetaProfileOccurrence_visible_orthogonal_detail_cross,
        thetaProfileOccurrence_detail_orthogonal_visible_cross]
      simp
    _ = inner ℂ left right := by
      rw [thetaProfileOccurrence_visible_add_detail,
        thetaProfileOccurrence_visible_add_detail]

/-- Polarized form of the parameter-independent arithmetic--scale
colligation.  Unlike the norm ledger, this identity retains all phase data. -/
theorem thetaProfileArithmeticScale_innerLedger
    (depth : ℕ) (role : EEPPortRole)
    (left right : ThetaProfileParentHilbert depth) :
    inner ℂ left right =
      inner ℂ
        (thetaProfileArithmeticScaleVisibleParent depth role left)
        (thetaProfileArithmeticScaleVisibleParent depth role right) +
      inner ℂ
        (thetaProfileArithmeticScaleReservoir depth role left)
        (thetaProfileArithmeticScaleReservoir depth role right) := by
  calc
    inner ℂ left right =
        inner ℂ
          (thetaProfileArithmeticScaleOccurrenceLift depth role left)
          (thetaProfileArithmeticScaleOccurrenceLift depth role right) :=
      ((thetaProfileArithmeticScaleOccurrenceLift depth role).inner_map_map
        left right).symm
    _ = _ := by
      rw [thetaProfileOccurrence_inner_decomposition]
      unfold thetaProfileArithmeticScaleVisibleParent
        thetaProfileArithmeticScaleReservoir
        thetaProfileOccurrenceVisible thetaProfileOccurrenceWCLM
      rw [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
      have hvisible :
          inner ℂ
              ((thetaProfileOccurrenceW depth).toContinuousLinearMap
                (thetaProfileOccurrenceP depth
                  (thetaProfileArithmeticScaleOccurrenceLift
                    depth role left)))
              ((thetaProfileOccurrenceW depth).toContinuousLinearMap
                (thetaProfileOccurrenceP depth
                  (thetaProfileArithmeticScaleOccurrenceLift
                    depth role right))) =
            inner ℂ
              (thetaProfileOccurrenceP depth
                (thetaProfileArithmeticScaleOccurrenceLift
                  depth role left))
              (thetaProfileOccurrenceP depth
                (thetaProfileArithmeticScaleOccurrenceLift
                  depth role right)) := by
        change inner ℂ
            (thetaProfileOccurrenceW depth
              (thetaProfileOccurrenceP depth
                (thetaProfileArithmeticScaleOccurrenceLift
                  depth role left)))
            (thetaProfileOccurrenceW depth
              (thetaProfileOccurrenceP depth
                (thetaProfileArithmeticScaleOccurrenceLift
                  depth role right))) = _
        exact (thetaProfileOccurrenceW depth).inner_map_map _ _
      rw [hvisible]

/-! ## Canonical translated and Mellin-reference currents -/

/-- Complete translated canonical finite Euler current. -/
def canonicalFiniteEulerTranslatedCurrent
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ) :
    ThetaProfileParentHilbert depth :=
  thetaProfileHatLogShiftEquiv depth a
    (canonicalFiniteEulerThetaParent depth radius alpha)

/-- Complete canonical finite Euler current multiplied by the character
produced by the centered Mellin readout. -/
def canonicalFiniteEulerMellinReference
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ) :
    ThetaProfileParentHilbert depth :=
  centeredThetaLogMellinMultiplier alpha a •
    canonicalFiniteEulerThetaParent depth radius alpha

/-- The parent defect is literally translated current minus Mellin
reference. -/
theorem canonicalFiniteEulerParentDefect_eq_translated_sub_reference
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ) :
    canonicalFiniteEulerArithmeticScaleParentDefect depth radius a alpha =
      canonicalFiniteEulerTranslatedCurrent depth radius a alpha -
        canonicalFiniteEulerMellinReference depth radius a alpha := by
  rfl

/-- The complete phase-sensitive CAP boundary: visible correlation plus
authenticated-reservoir correlation between the mismatch and its Mellin
reference.  Both terms are obtained from the fixed occurrence projection. -/
def canonicalFiniteEulerPolarizedCAPBoundary
    (depth : ℕ) (role : EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) : ℝ :=
  RCLike.re (inner ℂ
      (thetaProfileArithmeticScaleVisibleParent depth role
        (canonicalFiniteEulerArithmeticScaleParentDefect
          depth radius a alpha))
      (thetaProfileArithmeticScaleVisibleParent depth role
        (canonicalFiniteEulerMellinReference
          depth radius a alpha))) +
    RCLike.re (inner ℂ
      (thetaProfileArithmeticScaleReservoir depth role
        (canonicalFiniteEulerArithmeticScaleParentDefect
          depth radius a alpha))
      (thetaProfileArithmeticScaleReservoir depth role
        (canonicalFiniteEulerMellinReference
          depth radius a alpha)))

/-- The polarized CAP boundary is exactly the real parent correlation between
the complete mismatch and the Mellin reference.  The projection neither
discards nor invents a phase-sensitive term. -/
theorem canonicalFiniteEulerPolarizedCAPBoundary_eq_parent
    (depth : ℕ) (role : EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) :
    canonicalFiniteEulerPolarizedCAPBoundary depth role radius a alpha =
      RCLike.re (inner ℂ
        (canonicalFiniteEulerArithmeticScaleParentDefect
          depth radius a alpha)
        (canonicalFiniteEulerMellinReference
          depth radius a alpha)) := by
  unfold canonicalFiniteEulerPolarizedCAPBoundary
  have h := congrArg RCLike.re
    (thetaProfileArithmeticScale_innerLedger depth role
      (canonicalFiniteEulerArithmeticScaleParentDefect
        depth radius a alpha)
      (canonicalFiniteEulerMellinReference
        depth radius a alpha))
  simp only [map_add] at h
  exact h.symm

/-- The boundary value is independent of the chosen arithmetic role.  The
role-labelled occurrence prism resolves the identity but does not create a
new arithmetic constraint. -/
theorem canonicalFiniteEulerPolarizedCAPBoundary_role_independent
    (depth : ℕ) (leftRole rightRole : EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) :
    canonicalFiniteEulerPolarizedCAPBoundary
        depth leftRole radius a alpha =
      canonicalFiniteEulerPolarizedCAPBoundary
        depth rightRole radius a alpha := by
  rw [canonicalFiniteEulerPolarizedCAPBoundary_eq_parent,
    canonicalFiniteEulerPolarizedCAPBoundary_eq_parent]

/-- On a source role with zero residual scale degree, the authenticated side
reservoir vanishes, so the polarized boundary is carried entirely by the
visible coarsened parent. -/
theorem canonicalFiniteEulerPolarizedCAPBoundary_sourceRole
    (depth : ℕ) (role : EEPPortRole)
    (hrole :
      NativeArithmeticScaleIncidenceCell.eepRoleResidualScaleDegree role = 0)
    (radius a : ℝ) (alpha : ℂ) :
    canonicalFiniteEulerPolarizedCAPBoundary depth role radius a alpha =
      RCLike.re (inner ℂ
        (thetaProfileArithmeticScaleVisibleParent depth role
          (canonicalFiniteEulerArithmeticScaleParentDefect
            depth radius a alpha))
        (thetaProfileArithmeticScaleVisibleParent depth role
          (canonicalFiniteEulerMellinReference
            depth radius a alpha))) := by
  unfold canonicalFiniteEulerPolarizedCAPBoundary
  rw [thetaProfileArithmeticScaleReservoir_sourceRole
      depth role hrole,
    thetaProfileArithmeticScaleReservoir_sourceRole
      depth role hrole]
  simp

/-! ## Exact relation to the missing Mellin correlation -/

/-- Expanding the mismatch/reference pairing leaves exactly the canonical
translation--Mellin correlation minus the squared reference norm. -/
theorem canonicalFiniteEuler_parentDefect_reference_realInner
    (depth : ℕ) (radius a : ℝ) (alpha : ℂ) :
    RCLike.re (inner ℂ
        (canonicalFiniteEulerArithmeticScaleParentDefect
          depth radius a alpha)
        (canonicalFiniteEulerMellinReference
          depth radius a alpha)) =
      canonicalFiniteEulerThetaScaleCorrelation depth radius a alpha -
        ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2 *
          ‖canonicalFiniteEulerThetaParent depth radius alpha‖ ^ 2 := by
  unfold canonicalFiniteEulerArithmeticScaleParentDefect
    thetaProfileArithmeticScaleParentDefect
    canonicalFiniteEulerMellinReference
    canonicalFiniteEulerThetaScaleCorrelation
  rw [inner_sub_left, map_sub]
  have hnorm :
      RCLike.re (inner ℂ
          (centeredThetaLogMellinMultiplier alpha a •
            canonicalFiniteEulerThetaParent depth radius alpha)
          (centeredThetaLogMellinMultiplier alpha a •
            canonicalFiniteEulerThetaParent depth radius alpha)) =
        ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2 *
          ‖canonicalFiniteEulerThetaParent depth radius alpha‖ ^ 2 := by
    rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), norm_smul]
    ring
  rw [hnorm]

/-- The named correlation-identification predicate is precisely the
vanishing of the complete polarized CAP boundary. -/
theorem canonicalFiniteEulerMellinCorrelationIdentified_iff_boundary_zero
    (depth : ℕ) (role : EEPPortRole)
    (radius a : ℝ) (alpha : ℂ) :
    CanonicalFiniteEulerMellinCorrelationIdentified depth radius a alpha ↔
      canonicalFiniteEulerPolarizedCAPBoundary
        depth role radius a alpha = 0 := by
  rw [canonicalFiniteEulerPolarizedCAPBoundary_eq_parent,
    canonicalFiniteEuler_parentDefect_reference_realInner]
  unfold CanonicalFiniteEulerMellinCorrelationIdentified
  constructor <;> intro h
  · rw [h]
    ring
  · linarith

/-- If a later Euler/Xi Green theorem proves closure of the polarized CAP
boundary, the already constructed positive side reservoir yields the signed
Mellin defect without any additional assumption. -/
theorem signedMellinDefect_of_polarizedCAPBoundary_zero
    (depth : ℕ) (role : EEPPortRole)
    (radius a : ℝ) (alpha : ℂ)
    (hboundary : canonicalFiniteEulerPolarizedCAPBoundary
      depth role radius a alpha = 0) :
    ‖canonicalFiniteEulerArithmeticScaleParentDefect
        depth radius a alpha‖ ^ 2 =
      (1 - ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2) *
        ‖canonicalFiniteEulerThetaParent depth radius alpha‖ ^ 2 := by
  exact signedMellinDefect_of_correlationIdentified depth radius a alpha
    ((canonicalFiniteEulerMellinCorrelationIdentified_iff_boundary_zero
      depth role radius a alpha).mpr hboundary)

/-- Complete finite signed Green consequence once both logically distinct
boundaries close: the exterior visible seam and the polarized CAP boundary. -/
theorem canonicalFiniteEulerPolarizedCAP_signedGreen
    (depth : ℕ) (role : EEPPortRole)
    (radius a : ℝ) (alpha : ℂ)
    (hvisible :
      thetaProfileArithmeticScaleVisibleParent depth role
          (canonicalFiniteEulerArithmeticScaleParentDefect
            depth radius a alpha) = 0)
    (hboundary : canonicalFiniteEulerPolarizedCAPBoundary
      depth role radius a alpha = 0) :
    (1 - ‖centeredThetaLogMellinMultiplier alpha a‖ ^ 2) *
        ‖canonicalFiniteEulerThetaParent depth radius alpha‖ ^ 2 =
      ‖thetaProfileArithmeticScaleReservoir depth role
        (canonicalFiniteEulerArithmeticScaleParentDefect
          depth radius a alpha)‖ ^ 2 := by
  exact canonicalFiniteEulerArithmeticScale_signedGreen
    depth role radius a alpha hvisible
    ((canonicalFiniteEulerMellinCorrelationIdentified_iff_boundary_zero
      depth role radius a alpha).mpr hboundary)

end

end NativeCanonicalEulerPolarizedCAPProjection
end AnalyticEEP
end HatHull
end EEPRH
