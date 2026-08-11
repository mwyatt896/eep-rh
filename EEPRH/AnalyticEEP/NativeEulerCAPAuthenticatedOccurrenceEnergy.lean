import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedRoleOccurrenceRouting

/-!
# Positive energy on authenticated Euler--CAP occurrence ports

The CAP occurrence coefficients live in the sixth-root ring
`PhaseScalar[ξ]/(ξ²-ξ+1)`.  A plain product norm is not available on that
nested algebra, so this file constructs its native positive quadratic energy
coordinatewise.  Multiplication by every authenticated orientation phase
`ξ^k` preserves the energy exactly.

Using the canonical reciprocal child-count weights, the genuine
twenty-two-occurrence lift is then proved lossless for each Euler role and for
the complete five-role nonlinear junction.  This is a positive theorem about
the published labelled occurrence carrier, not the provisional ten-child
dictionary and not an energy residual chosen from the desired Mellin bound.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPAuthenticatedOccurrenceEnergy

open scoped BigOperators
open MetaTile
open CAPSourceDisplacementTable
open NativeEulerCAPAuthenticatedRoleOccurrenceRouting
open NativeEulerCAPFiniteColligation
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPTileFirst
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The native positive quadratic form on one oriented coefficient -/

/-- Positive hexagonal energy on one CAP coefficient with phase-valued
coordinates.  It is the sum, in the real and imaginary phase coordinates, of
the `A₂` form `x² + xy + y²`. -/
def xiPhaseEnergy (coefficient : AP.XiCoeff PhaseScalar) : ℝ :=
  phaseRe coefficient.re ^ 2 +
    phaseRe coefficient.re * phaseRe coefficient.im +
    phaseRe coefficient.im ^ 2 +
  (phaseIm coefficient.re ^ 2 +
    phaseIm coefficient.re * phaseIm coefficient.im +
    phaseIm coefficient.im ^ 2)

/-- The coefficient energy is positive semidefinite. -/
theorem xiPhaseEnergy_nonnegative
    (coefficient : AP.XiCoeff PhaseScalar) :
    0 ≤ xiPhaseEnergy coefficient := by
  unfold xiPhaseEnergy
  nlinarith [
    sq_nonneg (2 * phaseRe coefficient.re + phaseRe coefficient.im),
    sq_nonneg (phaseRe coefficient.im),
    sq_nonneg (2 * phaseIm coefficient.re + phaseIm coefficient.im),
    sq_nonneg (phaseIm coefficient.im)]

/-- One sixth-root orientation step preserves the native energy. -/
theorem xiPhaseEnergy_xi_mul
    (coefficient : AP.XiCoeff PhaseScalar) :
    xiPhaseEnergy (AP.xi * coefficient) = xiPhaseEnergy coefficient := by
  have hreNeg (value : PhaseScalar) :
      phaseRe (-value) = -phaseRe value := by
    rw [eq_phaseMk_coordinates value, phaseMk_neg]
    simp
  have himNeg (value : PhaseScalar) :
      phaseIm (-value) = -phaseIm value := by
    rw [eq_phaseMk_coordinates value, phaseMk_neg]
    simp
  simp [xiPhaseEnergy, AP.xi,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    hreNeg, himNeg]
  ring

/-- Every authenticated orientation phase preserves the native energy. -/
theorem xiPhaseEnergy_xi_pow_mul
    (power : ℕ) (coefficient : AP.XiCoeff PhaseScalar) :
    xiPhaseEnergy (AP.xi ^ power * coefficient) =
      xiPhaseEnergy coefficient := by
  induction power with
  | zero => simp
  | succ power ih =>
      calc
        xiPhaseEnergy (AP.xi ^ (power + 1) * coefficient) =
            xiPhaseEnergy (AP.xi * (AP.xi ^ power * coefficient)) := by
              congr 1
              rw [pow_succ]
              ring
        _ = xiPhaseEnergy (AP.xi ^ power * coefficient) :=
          xiPhaseEnergy_xi_mul _
        _ = xiPhaseEnergy coefficient := ih

/-! ## Lossless energy of the labelled occurrence lift -/

/-- Positive parent-face energy before one authenticated substitution. -/
def authenticatedParentFaceEnergy
    (current : CAPFacePort PhaseScalar) : ℝ :=
  ∑ parent : MetaTile,
    xiPhaseEnergy
      (current (CAPAPFaceSubstitution.metaTileFace parent))

/-- Positive occurrence energy after retaining all parent and slot labels. -/
def authenticatedOccurrenceEnergy
    (ports : OccurrenceCAPPort (AP.XiCoeff PhaseScalar)) : ℝ :=
  ∑ occurrence : CAPOccurrence,
    (Fintype.card (ChildSlot occurrence.1) : ℝ)⁻¹ *
      xiPhaseEnergy (ports occurrence)

/-- Every parent contributes its energy exactly once after the normalized
replication to all of its genuine child slots. -/
theorem sum_authenticatedChildSlotEnergy
    (current : CAPFacePort PhaseScalar)
    (parent : MetaTile) :
    ∑ slot : ChildSlot parent,
        (Fintype.card (ChildSlot parent) : ℝ)⁻¹ *
          xiPhaseEnergy
            ((AP.xi : AP.XiCoeff PhaseScalar) ^
                (sourceChildOrientation parent slot).1 *
              current (CAPAPFaceSubstitution.metaTileFace parent)) =
      xiPhaseEnergy
        (current (CAPAPFaceSubstitution.metaTileFace parent)) := by
  simp_rw [xiPhaseEnergy_xi_pow_mul]
  rw [Finset.sum_const, Finset.card_univ]
  simp only [nsmul_eq_mul]
  have hcard :
      (Fintype.card (ChildSlot parent) : ℝ) ≠ 0 := by
    exact_mod_cast
      (Nat.ne_of_gt (NativeEulerCAPOccurrencePorts.childSlot_card_pos parent))
  field_simp

/-- The oriented, labelled CAP occurrence lift is exactly lossless in its
native positive energy. -/
theorem authenticatedOccurrenceEnergy_orientedOccurrenceLift
    (current : CAPFacePort PhaseScalar) :
    authenticatedOccurrenceEnergy (orientedOccurrenceLift current) =
      authenticatedParentFaceEnergy current := by
  unfold authenticatedOccurrenceEnergy authenticatedParentFaceEnergy
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro parent _
  exact sum_authenticatedChildSlotEnergy current parent

/-- Sum the positive parent energy over all five Euler roles. -/
def authenticatedEulerRoleParentEnergy
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) : ℝ :=
  ∑ kind, authenticatedParentFaceEnergy (cells kind)

/-- Sum the positive labelled-occurrence energy over all five roles. -/
def authenticatedEulerRoleOccurrenceEnergy
    (ports : AuthenticatedEulerRoleOccurrencePorts) : ℝ :=
  ∑ kind, authenticatedOccurrenceEnergy (ports kind)

/-- The complete five-role occurrence lift is lossless. -/
theorem authenticatedEulerRoleOccurrenceEnergy_lift
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    authenticatedEulerRoleOccurrenceEnergy
        (fun kind => orientedOccurrenceLift (cells kind)) =
      authenticatedEulerRoleParentEnergy cells := by
  unfold authenticatedEulerRoleOccurrenceEnergy
    authenticatedEulerRoleParentEnergy
  apply Finset.sum_congr rfl
  intro kind _
  exact authenticatedOccurrenceEnergy_orientedOccurrenceLift (cells kind)

/-- In particular, the actual nonlinear Fold source is transported
losslessly through its authenticated role occurrences at every depth. -/
theorem finiteEulerCAPJunctionOccurrenceEnergy
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    authenticatedEulerRoleOccurrenceEnergy
        (finiteEulerCAPJunctionOccurrencePortsAt cutoff s depth) =
      authenticatedEulerRoleParentEnergy
        (fun kind =>
          finiteEulerCAPJunctionFaceCellAt cutoff s depth kind) := by
  exact
    authenticatedEulerRoleOccurrenceEnergy_lift
      (fun kind =>
        finiteEulerCAPJunctionFaceCellAt cutoff s depth kind)

/-- Both sides of the authenticated five-role energy identity are
nonnegative. -/
theorem finiteEulerCAPJunctionOccurrenceEnergy_nonnegative
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    0 ≤ authenticatedEulerRoleOccurrenceEnergy
        (finiteEulerCAPJunctionOccurrencePortsAt cutoff s depth) ∧
      0 ≤ authenticatedEulerRoleParentEnergy
        (fun kind =>
          finiteEulerCAPJunctionFaceCellAt cutoff s depth kind) := by
  constructor
  · unfold authenticatedEulerRoleOccurrenceEnergy
      authenticatedOccurrenceEnergy
    apply Finset.sum_nonneg
    intro kind _
    apply Finset.sum_nonneg
    intro occurrence _
    exact mul_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg _))
      (xiPhaseEnergy_nonnegative _)
  · unfold authenticatedEulerRoleParentEnergy
      authenticatedParentFaceEnergy
    apply Finset.sum_nonneg
    intro kind _
    apply Finset.sum_nonneg
    intro parent _
    exact xiPhaseEnergy_nonnegative _

end

end NativeEulerCAPAuthenticatedOccurrenceEnergy
end AnalyticEEP
end HatHull
end EEPRH
