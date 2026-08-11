import EEPRH.AnalyticEEP.NativeEEPGradedConditionalFold2Cell
import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedOccurrenceHilbert
import EEPRH.AnalyticEEP.NativeEulerCAPMellinIncidenceReadout

/-!
# The authenticated arithmetic--scale incidence cell

The public CAP orientation consumes one sixth-root phase when an occurrence
is returned to its parent frame.  The native EEP Fold grading consumes one
phase for each arithmetic degree.  Their difference is therefore an
authenticated *residual scale degree*.  It is zero on the three degree-one
source roles, one on the collar, and two on the exterior boundary.

This file constructs the corresponding mixed arithmetic--scale cell before
any spectral parameter, Xi zero, passivity condition, or RH predicate is
introduced.  The extra orientation phase in each nonlinear Fold is the new
side seam: it is forced jointly by the published occurrence orientation and
the already authenticated EEP role grading.

The second half embeds the residual cell into the existing positive
occurrence Hilbert carrier.  Orthogonal coarsening then gives a genuine
reservoir and an unconditional finite Pythagorean ledger.  This establishes
the finite geometry gate; it does not identify the resulting positive term
with a Mellin multiplier.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeArithmeticScaleIncidenceCell

open scoped BigOperators RealInnerProductSpace QuadraticAlgebra
open MetaTile
open CAPSourceDisplacementTable
open NativeEEPGradedConditionalFold2Cell
open NativeEEPRoleLabelledHyperseam
open NativeEulerCAPAuthenticatedOccurrenceEnergy
open NativeEulerCAPAuthenticatedOccurrenceHilbert
open NativeEulerCAPMellinIncidenceReadout
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPTileFirst
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The parameter-free role/scale incidence -/

/-- Recover the named EEP role from the existing five-coordinate carrier. -/
def eepPortRoleOfCellKind : EulerCAPCellKind → EEPPortRole :=
  ![.prime, .archimedean, .pole, .collar, .boundary]

@[simp] theorem eepPortRoleOfCellKind_prime :
    eepPortRoleOfCellKind primeCell = .prime := rfl

@[simp] theorem eepPortRoleOfCellKind_archimedean :
    eepPortRoleOfCellKind archimedeanCell = .archimedean := rfl

@[simp] theorem eepPortRoleOfCellKind_pole :
    eepPortRoleOfCellKind poleCell = .pole := rfl

@[simp] theorem eepPortRoleOfCellKind_collar :
    eepPortRoleOfCellKind collarCell = .collar := rfl

@[simp] theorem eepPortRoleOfCellKind_boundary :
    eepPortRoleOfCellKind boundaryCell = .boundary := rfl

/-- Degree remaining after the public occurrence orientation is removed. -/
def eepRoleResidualScaleDegree (role : EEPPortRole) : ℕ :=
  eepRoleDegree role - 1

@[simp] theorem residualScaleDegree_prime :
    eepRoleResidualScaleDegree .prime = 0 := rfl

@[simp] theorem residualScaleDegree_archimedean :
    eepRoleResidualScaleDegree .archimedean = 0 := rfl

@[simp] theorem residualScaleDegree_pole :
    eepRoleResidualScaleDegree .pole = 0 := rfl

@[simp] theorem residualScaleDegree_collar :
    eepRoleResidualScaleDegree .collar = 1 := rfl

@[simp] theorem residualScaleDegree_boundary :
    eepRoleResidualScaleDegree .boundary = 2 := rfl

/-- Residual sixth-root phase jointly determined by arithmetic role and one
authenticated CAP occurrence. -/
def arithmeticScaleResidualCharacter
    (role : EEPPortRole) (occurrence : CAPOccurrence) :
    AP.XiCoeff PhaseScalar :=
  (AP.xi : AP.XiCoeff PhaseScalar) ^
    (eepRoleResidualScaleDegree role * occurrence.orientation.1)

/-- The first Fold has one extra authenticated scale seam after the public
occurrence phase is removed. -/
theorem arithmeticScaleResidualCharacter_foldPA
    (occurrence : CAPOccurrence) :
    arithmeticScaleResidualCharacter .collar occurrence =
      (AP.xi : AP.XiCoeff PhaseScalar) ^ occurrence.orientation.1 *
        arithmeticScaleResidualCharacter .archimedean occurrence *
        arithmeticScaleResidualCharacter .prime occurrence := by
  simp [arithmeticScaleResidualCharacter]

/-- The second Fold has the same one-seam excess. -/
theorem arithmeticScaleResidualCharacter_foldOC
    (occurrence : CAPOccurrence) :
    arithmeticScaleResidualCharacter .boundary occurrence =
      (AP.xi : AP.XiCoeff PhaseScalar) ^ occurrence.orientation.1 *
        arithmeticScaleResidualCharacter .pole occurrence *
        arithmeticScaleResidualCharacter .collar occurrence := by
  unfold arithmeticScaleResidualCharacter
  simp only [residualScaleDegree_boundary, residualScaleDegree_pole,
    residualScaleDegree_collar, zero_mul, one_mul, pow_zero, mul_one]
  rw [show 2 * occurrence.orientation.1 =
      occurrence.orientation.1 + occurrence.orientation.1 by omega]
  rw [pow_add]

/-- Apply the residual role/scale phase to one parent coefficient. -/
def arithmeticScaleResidualValue
    (role : EEPPortRole) (occurrence : CAPOccurrence)
    (value : AP.XiCoeff PhaseScalar) : AP.XiCoeff PhaseScalar :=
  arithmeticScaleResidualCharacter role occurrence * value

/-- Mixed boundary defect of the prime--Archimedean Fold. -/
def arithmeticScalePABoundaryDefect
    (occurrence : CAPOccurrence)
    (prime archimedean : AP.XiCoeff PhaseScalar) :
    AP.XiCoeff PhaseScalar :=
  arithmeticScaleResidualValue .collar occurrence
      (archimedean * prime) -
    (AP.xi : AP.XiCoeff PhaseScalar) ^ occurrence.orientation.1 *
      arithmeticScaleResidualValue .archimedean occurrence archimedean *
      arithmeticScaleResidualValue .prime occurrence prime

/-- Mixed boundary defect of the pole--collar Fold. -/
def arithmeticScaleOCBoundaryDefect
    (occurrence : CAPOccurrence)
    (pole collar : AP.XiCoeff PhaseScalar) :
    AP.XiCoeff PhaseScalar :=
  arithmeticScaleResidualValue .boundary occurrence (pole * collar) -
    (AP.xi : AP.XiCoeff PhaseScalar) ^ occurrence.orientation.1 *
      arithmeticScaleResidualValue .pole occurrence pole *
      arithmeticScaleResidualValue .collar occurrence collar

/-- The first mixed arithmetic--scale cell has no boundary. -/
@[simp] theorem arithmeticScalePABoundaryDefect_zero
    (occurrence : CAPOccurrence)
    (prime archimedean : AP.XiCoeff PhaseScalar) :
    arithmeticScalePABoundaryDefect occurrence prime archimedean = 0 := by
  unfold arithmeticScalePABoundaryDefect arithmeticScaleResidualValue
  rw [arithmeticScaleResidualCharacter_foldPA]
  ring

/-- The second mixed arithmetic--scale cell has no boundary. -/
@[simp] theorem arithmeticScaleOCBoundaryDefect_zero
    (occurrence : CAPOccurrence)
    (pole collar : AP.XiCoeff PhaseScalar) :
    arithmeticScaleOCBoundaryDefect occurrence pole collar = 0 := by
  unfold arithmeticScaleOCBoundaryDefect arithmeticScaleResidualValue
  rw [arithmeticScaleResidualCharacter_foldOC]
  ring

/-- The complete finite mixed cell.  Its two equations are the concrete
`partial * partial = 0` gate for the native Fold signatures. -/
structure ArithmeticScaleIncidenceCell
    (occurrence : CAPOccurrence)
    (prime archimedean pole : AP.XiCoeff PhaseScalar) : Prop where
  foldPA :
    arithmeticScalePABoundaryDefect occurrence prime archimedean = 0
  foldOC :
    arithmeticScaleOCBoundaryDefect occurrence pole
      (archimedean * prime) = 0

/-- Every authenticated occurrence carries the mixed cell, independently of
all analytic and spectral data. -/
theorem nativeArithmeticScaleIncidenceCell
    (occurrence : CAPOccurrence)
    (prime archimedean pole : AP.XiCoeff PhaseScalar) :
    ArithmeticScaleIncidenceCell occurrence prime archimedean pole :=
  ⟨arithmeticScalePABoundaryDefect_zero occurrence prime archimedean,
    arithmeticScaleOCBoundaryDefect_zero occurrence pole
      (archimedean * prime)⟩

/-! ## Positive finite reservoir produced by the mixed cell -/

/-- Parameter-free parent coefficients in the five named arithmetic roles. -/
abbrev ArithmeticScaleParentCoefficients :=
  EEPPortRole → MetaTile → AP.XiCoeff PhaseScalar

/-- Serialize the parent coefficients in the existing positive Hilbert
carrier. -/
def arithmeticScaleParentHilbertState
    (source : ArithmeticScaleParentCoefficients) :
    AuthenticatedEulerParentHilbert :=
  WithLp.toLp 2 fun index =>
    xiPhasePositiveEmbedding
      (source (eepPortRoleOfCellKind index.1) index.2)

/-- Serialize the residual role/scale occurrence current.  This is not the
old constant refinement: the output roles retain their extra authenticated
orientation phase. -/
def arithmeticScaleOccurrenceHilbertState
    (source : ArithmeticScaleParentCoefficients) :
    AuthenticatedEulerOccurrenceHilbert :=
  WithLp.toLp 2 fun index =>
    authenticatedOccurrenceWeight index.2 •
      xiPhasePositiveEmbedding
        (arithmeticScaleResidualValue
          (eepPortRoleOfCellKind index.1) index.2
          (source (eepPortRoleOfCellKind index.1) index.2.1))

/-- Multiplying by a residual sixth-root character preserves the concrete
positive coefficient norm. -/
theorem norm_xiPhasePositiveEmbedding_residualValue_sq
    (role : EEPPortRole) (occurrence : CAPOccurrence)
    (value : AP.XiCoeff PhaseScalar) :
    ‖xiPhasePositiveEmbedding
        (arithmeticScaleResidualValue role occurrence value)‖ ^ 2 =
      ‖xiPhasePositiveEmbedding value‖ ^ 2 := by
  rw [norm_xiPhasePositiveEmbedding_sq,
    norm_xiPhasePositiveEmbedding_sq]
  unfold arithmeticScaleResidualValue arithmeticScaleResidualCharacter
  rw [xiPhaseEnergy_xi_pow_mul]

set_option maxHeartbeats 1000000 in
/-- The mixed residual occurrence lift is lossless before coarsening. -/
theorem norm_arithmeticScaleOccurrenceHilbertState
    (source : ArithmeticScaleParentCoefficients) :
    ‖arithmeticScaleOccurrenceHilbertState source‖ =
      ‖arithmeticScaleParentHilbertState source‖ := by
  have hsquare :
      ‖arithmeticScaleOccurrenceHilbertState source‖ ^ 2 =
        ‖arithmeticScaleParentHilbertState source‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro kind _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro parent _
    calc
      (∑ slot : ChildSlot parent,
          ‖arithmeticScaleOccurrenceHilbertState source
            (kind, ⟨parent, slot⟩)‖ ^ 2) =
        ∑ slot : ChildSlot parent,
          (Fintype.card (ChildSlot parent) : ℝ)⁻¹ *
            ‖xiPhasePositiveEmbedding
              (source (eepPortRoleOfCellKind kind) parent)‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro slot _
          change
            ‖authenticatedOccurrenceWeight ⟨parent, slot⟩ •
                xiPhasePositiveEmbedding
                  (arithmeticScaleResidualValue
                    (eepPortRoleOfCellKind kind) ⟨parent, slot⟩
                    (source (eepPortRoleOfCellKind kind) parent))‖ ^ 2 =
              (Fintype.card (ChildSlot parent) : ℝ)⁻¹ *
                ‖xiPhasePositiveEmbedding
                  (source (eepPortRoleOfCellKind kind) parent)‖ ^ 2
          have hweight :
              0 ≤ authenticatedOccurrenceWeight ⟨parent, slot⟩ :=
            Real.sqrt_nonneg _
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight,
            mul_pow, authenticatedOccurrenceWeight_sq,
            norm_xiPhasePositiveEmbedding_residualValue_sq]
      _ = ‖xiPhasePositiveEmbedding
              (source (eepPortRoleOfCellKind kind) parent)‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ]
        simp only [nsmul_eq_mul]
        have hcard :
            (Fintype.card (ChildSlot parent) : ℝ) ≠ 0 := by
          exact_mod_cast
            (Nat.ne_of_gt (childSlot_card_pos parent))
        field_simp
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · nlinarith [norm_nonneg (arithmeticScaleOccurrenceHilbertState source),
      norm_nonneg (arithmeticScaleParentHilbertState source)]

/-- Visible parent obtained by the fixed authenticated conditional
expectation. -/
def arithmeticScaleVisibleParent
    (source : ArithmeticScaleParentCoefficients) :
    AuthenticatedEulerParentHilbert :=
  authenticatedOccurrenceP (arithmeticScaleOccurrenceHilbertState source)

/-- Genuine orthogonal reservoir produced by the mixed role/scale lift. -/
def arithmeticScaleReservoir
    (source : ArithmeticScaleParentCoefficients) :
    AuthenticatedEulerOccurrenceHilbert :=
  authenticatedOccurrenceDetail (arithmeticScaleOccurrenceHilbertState source)

/-- Exact finite lossless colligation ledger.  The reservoir is the fixed
orthogonal complement of the incidence-derived lift; it is not defined from
a requested scalar deficit. -/
theorem arithmeticScaleIncidence_energyLedger
    (source : ArithmeticScaleParentCoefficients) :
    ‖arithmeticScaleParentHilbertState source‖ ^ 2 =
      ‖arithmeticScaleVisibleParent source‖ ^ 2 +
        ‖arithmeticScaleReservoir source‖ ^ 2 := by
  have henergy :=
    authenticatedOccurrence_energy
      (arithmeticScaleOccurrenceHilbertState source)
  have hvis :
      ‖authenticatedOccurrenceVisibleProjection
          (arithmeticScaleOccurrenceHilbertState source)‖ =
        ‖arithmeticScaleVisibleParent source‖ := by
    unfold authenticatedOccurrenceVisibleProjection
      arithmeticScaleVisibleParent authenticatedOccurrenceWCLM
    exact authenticatedOccurrenceW.norm_map _
  rw [norm_arithmeticScaleOccurrenceHilbertState source,
    hvis] at henergy
  exact henergy

/-- The reservoir is always positive. -/
theorem arithmeticScaleReservoir_energy_nonnegative
    (source : ArithmeticScaleParentCoefficients) :
    0 ≤ ‖arithmeticScaleReservoir source‖ ^ 2 :=
  sq_nonneg _

end

end NativeArithmeticScaleIncidenceCell
end AnalyticEEP
end HatHull
end EEPRH
