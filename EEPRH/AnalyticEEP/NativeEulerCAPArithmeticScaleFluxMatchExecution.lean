import EEPRH.AnalyticEEP.NativeEulerCAPPositiveCrossRoleTensorExecution
import EEPRH.AnalyticEEP.NativeEulerCAPPrimitiveReservoirIncidence

/-!
# Execution: the arithmetic--scale flux-match proof plan

The common typed event complex proposed in the proof plan is already the
authenticated Fold-by-scale prism.  Its vertical side is the difference
between Fold-graded and uniform hierarchy motion; its cellular boundary is
the forced collar/exterior trace.  It also already has a fixed positive
occurrence realization and a telescoping hierarchy boundary.

This file executes the next genuinely new gate.  It asks whether the positive
energy of that independently constructed common-event current equals the
independently constructed arithmetic--scale Green mismatch.

The answer is exact:

* at a centered closed boundary, the identity holds because both sides are
  zero;
* at a strict-right closed nonzero state, the mismatch is strictly negative
  while the incidence-derived event energy is nonnegative;
* at any closed nonzero state, the identity implies the forward half-plane
  inequality.

Thus the shared complex, boundary formula, positive metric, and telescoping
are real.  Their existing positive energy does not supply an all-plane finite
Green identity.  No zero, centeredness, or RH statement is inserted into a
constructor below.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPArithmeticScaleFluxMatchExecution

open NativeCriticalStripDependency
open NativeEulerCAPArithmeticScaleIncidence
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPGradedGreenColligation
open NativeEulerCAPGradedScaleConnection
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPPrimitiveReservoirIncidence
open NativeEulerCAPSourceFacingColligation
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Reuse of the common typed event complex -/

/-- Faces of the common cross-role event complex. -/
abbrev CommonArithmeticScaleEventFace := ArithmeticScaleFace

/-- Fold cells of the common cross-role event complex. -/
abbrev CommonArithmeticScaleEventCell := ArithmeticScaleFoldCell

/-- The incidence-derived common-event current. -/
def commonArithmeticScaleEventCurrent
    (cutoff : ℕ) (point : SpectralPoint) :
    CommonArithmeticScaleEventFace → PhaseScalar :=
  primitiveReservoirSideCurrent cutoff point

/-- Its boundary is the independently forced collar/exterior trace at every
authenticated Fold cell. -/
theorem commonArithmeticScaleEventCurrent_boundary
    (cutoff : ℕ) (point : SpectralPoint) :
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (commonArithmeticScaleEventCurrent cutoff point) =
      fun cell => primitiveReservoirBoundaryTrace cutoff point cell.1 := by
  exact primitiveReservoir_coboundary_eq_trace cutoff point

/-- The positive PF/occurrence energy of the common-event current. -/
def commonArithmeticScaleEventEnergy
    (cutoff : ℕ) (point : SpectralPoint) : ℝ :=
  primitiveReservoirPositiveEnergy cutoff point

/-- Positivity comes from the authenticated occurrence Hilbert metric. -/
theorem commonArithmeticScaleEventEnergy_nonnegative
    (cutoff : ℕ) (point : SpectralPoint) :
    0 ≤ commonArithmeticScaleEventEnergy cutoff point := by
  exact primitiveReservoirPositiveEnergy_nonnegative cutoff point

/-- The hierarchy interfaces of the common prism telescope exactly. -/
theorem commonArithmeticScaleEventMemory_telescope
    (memory : ℕ → ℝ) (length : ℕ) :
    ∑ depth ∈ Finset.range length,
        (reservoirEndpointContribution memory depth .lower +
          reservoirEndpointContribution memory depth .upper) =
      memory length - memory 0 := by
  exact finiteReservoirEndpoints_telescope memory length

/-! ## The finite Green gate -/

/-- The non-circular finite identity requested by the proof plan, evaluated
on the already-constructed common event energy. -/
def CommonEventFiniteGreen
    (cutoff : ℕ) (point : SpectralPoint)
    (state : DegreeTwoHatParentHilbert) : Prop :=
  arithmeticScaleFluxMismatch cutoff point state =
    commonArithmeticScaleEventEnergy cutoff point

/-- On the strict right half-plane the scale-facing signed flux is strictly
negative on every nonzero degree-two state. -/
theorem gradedScaleFlux_neg_of_strictUpperHalf
    (point : SpectralPoint)
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    signedGreenFlux
        (gradedGreenPort (hierarchyMultiplier point) state) < 0 := by
  rw [signedGreenFlux_gradedGreenPort]
  have hmpos : 0 < hierarchyMultiplier point :=
    hierarchyMultiplier_pos point
  have hmnotle : ¬ hierarchyMultiplier point ≤ 1 := by
    intro hmle
    have hhalf : point.1 ≤ (1 / 2 : ℝ) :=
      (hierarchyMultiplier_le_one_iff point).mp hmle
    linarith
  have hmgt : 1 < hierarchyMultiplier point := lt_of_not_ge hmnotle
  have hnorm : 0 < ‖state‖ := norm_pos_iff.mpr hstate
  have hnormsq : 0 < ‖state‖ ^ 2 := sq_pos_of_pos hnorm
  have hmsq : 1 < hierarchyMultiplier point ^ 2 := by
    nlinarith
  have hprefix :
      0 < 2 * hierarchyMultiplier point ^ 2 * ‖state‖ ^ 2 := by
    positivity
  have hfactor : 1 - hierarchyMultiplier point ^ 2 < 0 := by
    linarith
  calc
    2 * hierarchyMultiplier point ^ 2 *
          (1 - hierarchyMultiplier point ^ 2) * ‖state‖ ^ 2 =
        (2 * hierarchyMultiplier point ^ 2 * ‖state‖ ^ 2) *
          (1 - hierarchyMultiplier point ^ 2) := by ring
    _ < 0 := mul_neg_of_pos_of_neg hprefix hfactor

/-- Once the Euler exterior closes, the complete arithmetic--scale mismatch
is strictly negative on the strict right half-plane. -/
theorem arithmeticScaleFluxMismatch_neg_of_boundary_zero_of_strictUpperHalf
    {cutoff : ℕ} {point : SpectralPoint}
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    arithmeticScaleFluxMismatch cutoff point state < 0 := by
  unfold arithmeticScaleFluxMismatch
  rw [canonicalEulerSourceFlux_eq_zero_of_boundary_zero hzero, sub_zero]
  exact gradedScaleFlux_neg_of_strictUpperHalf point hstate hpoint

/-- Decisive finite obstruction: the current primitive common-event metric
cannot realize the desired Green identity at a strict-right closed nonzero
state, because its energy is nonnegative and the required signed mismatch is
negative. -/
theorem not_commonEventFiniteGreen_of_boundary_zero_of_strictUpperHalf
    {cutoff : ℕ} {point : SpectralPoint}
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    ¬ CommonEventFiniteGreen cutoff point state := by
  intro hgreen
  have hmismatch :
      arithmeticScaleFluxMismatch cutoff point state < 0 :=
    arithmeticScaleFluxMismatch_neg_of_boundary_zero_of_strictUpperHalf
      hstate hzero hpoint
  have henergy :
      0 ≤ commonArithmeticScaleEventEnergy cutoff point :=
    commonArithmeticScaleEventEnergy_nonnegative cutoff point
  unfold CommonEventFiniteGreen at hgreen
  linarith

/-- The independently constructed common-event Green identity does hold at a
centered closed boundary: both its signed mismatch and its vertical-prism
energy vanish. -/
theorem commonEventFiniteGreen_of_centered_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint}
    (state : DegreeTwoHatParentHilbert)
    (hcenter : point.1 = (1 / 2 : ℝ))
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    CommonEventFiniteGreen cutoff point state := by
  have hone : hierarchyMultiplier point = 1 :=
    (NativeEulerMellinCrossCarrierFactorization.hierarchyMultiplier_eq_one_iff_centered
      point).mpr hcenter
  have hsource :
      signedGreenFlux (canonicalEulerSourcePort cutoff point) = 0 :=
    canonicalEulerSourceFlux_eq_zero_of_boundary_zero hzero
  have henergy : commonArithmeticScaleEventEnergy cutoff point = 0 := by
    exact primitiveReservoirPositiveEnergy_eq_zero_of_centered cutoff hcenter
  unfold CommonEventFiniteGreen arithmeticScaleFluxMismatch
  rw [hsource, sub_zero, signedGreenFlux_gradedGreenPort, hone, henergy]
  norm_num

/-- Any proof of the common-event finite Green identity at a nonzero closed
state already gives the forward critical half-plane inequality.  Reflection
would be needed for equality. -/
theorem upperHalf_of_commonEventFiniteGreen_of_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint}
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hgreen : CommonEventFiniteGreen cutoff point state) :
    point.1 ≤ (1 / 2 : ℝ) := by
  by_contra hnot
  have hpoint : (1 / 2 : ℝ) < point.1 := lt_of_not_ge hnot
  exact
    (not_commonEventFiniteGreen_of_boundary_zero_of_strictUpperHalf
      hstate hzero hpoint) hgreen

/-- Bundled execution boundary: the shared event complex, its authenticated
boundary, positive metric, and telescoping are complete; its present positive
energy does not establish an all-plane Green law. -/
theorem commonArithmeticScaleEventExecution_boundary
    {cutoff : ℕ} {point : SpectralPoint}
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    commonArithmeticScaleEventEnergy cutoff point ≥ 0 ∧
      arithmeticScaleFluxMismatch cutoff point state < 0 ∧
      ¬ CommonEventFiniteGreen cutoff point state :=
  ⟨commonArithmeticScaleEventEnergy_nonnegative cutoff point,
    arithmeticScaleFluxMismatch_neg_of_boundary_zero_of_strictUpperHalf
      hstate hzero hpoint,
    not_commonEventFiniteGreen_of_boundary_zero_of_strictUpperHalf
      hstate hzero hpoint⟩

end

end NativeEulerCAPArithmeticScaleFluxMatchExecution
end AnalyticEEP
end HatHull
end EEPRH
