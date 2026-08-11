import EEPRH.AnalyticEEP.NativeHatThetaWeightedOrbitTower
import EEPRH.AnalyticEEP.NativeHatThetaChannelHilbert

/-!
# The concrete damped Hat-PF theta state in channel Hilbert space

The previous two modules separately construct:

* a summable neutral-subtracted scalar orbit tower; and
* an abstract one-sided `ℓ²` channel carrier with isometric inflation,
  coisometric deflation, and an exact base/tail energy ledger.

This file joins those constructions.  For `0 < q < 1` and positive heat
time, the actual damped centered orbit sequence is square-summable and hence
defines one concrete vector in the channel Hilbert space.  The abstract
Pythagorean ledger then specializes to that vector.

This is still only a Hat-PF orbit-state theorem.  It neither identifies the
channel indices with the collared Hat hull's dynamical spectrum nor proves
that the Xi/Mellin arithmetic state is selected by this channel system.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatThetaChannelState

open scoped ENNReal lp
open NativeRenormalizedEulerThetaBridge
open NativeHatThetaWeightedOrbitTower
open NativeHatThetaChannelHilbert

noncomputable section

/--
The squared damped detail at depth `n` is bounded by the square of its
geometric base-channel majorant.
-/
theorem dampedCenteredOrbitTheta_sq_le
    {q time : ℝ}
    (hq : 0 ≤ q)
    (htime : 0 < time)
    (depth : ℕ) :
    ‖dampedCenteredOrbitTheta q time depth‖ ^ 2 ≤
      (renormalizedArithmeticTheta time * q ^ depth) ^ 2 := by
  have hnonneg :
      0 ≤ dampedCenteredOrbitTheta q time depth :=
    dampedCenteredOrbitTheta_nonneg hq htime depth
  have hpower : 0 ≤ q ^ depth :=
    pow_nonneg hq depth
  have hbound :
      dampedCenteredOrbitTheta q time depth ≤
        renormalizedArithmeticTheta time * q ^ depth := by
    unfold dampedCenteredOrbitTheta
    have hchannel :=
      centeredDiagonalOrbitTheta_le_base depth htime
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  nlinarith [sq_nonneg
    (renormalizedArithmeticTheta time * q ^ depth -
      dampedCenteredOrbitTheta q time depth)]

/-- The geometric square majorant is summable whenever `0 < q < 1`. -/
theorem summable_dampedCenteredOrbitTheta_sq_majorant
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1) :
    Summable
      (fun depth : ℕ =>
        (renormalizedArithmeticTheta time * q ^ depth) ^ 2) := by
  have hqSqNonneg : 0 ≤ q ^ 2 := sq_nonneg q
  have hqSqOne : q ^ 2 < 1 := by
    nlinarith
  have hgeometric :
      Summable (fun depth : ℕ => (q ^ 2) ^ depth) :=
    summable_geometric_of_lt_one hqSqNonneg hqSqOne
  refine
    (hgeometric.mul_left
      (renormalizedArithmeticTheta time ^ 2)).congr ?_
  intro depth
  ring

/-- The concrete damped centered orbit tower is square-summable. -/
theorem dampedCenteredOrbitTheta_memℓp
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    Memℓp (dampedCenteredOrbitTheta q time) 2 := by
  apply memℓp_gen
  have hmajorant :=
    summable_dampedCenteredOrbitTheta_sq_majorant
      (time := time) hq hqOne
  refine Summable.of_nonneg_of_le
    (fun depth => by positivity) ?_ hmajorant
  intro depth
  simpa using
    dampedCenteredOrbitTheta_sq_le
      (le_of_lt hq) htime depth

/-- The actual damped centered theta orbit as one fixed `ℓ²` state. -/
def dampedCenteredOrbitThetaState
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    HatThetaChannelHilbert :=
  ⟨dampedCenteredOrbitTheta q time,
    dampedCenteredOrbitTheta_memℓp hq hqOne htime⟩

@[simp]
theorem dampedCenteredOrbitThetaState_apply
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time)
    (depth : ℕ) :
    dampedCenteredOrbitThetaState hq hqOne htime depth =
      dampedCenteredOrbitTheta q time depth := by
  rfl

/--
The generic channel Pythagorean ledger now holds for the concrete damped
theta orbit.
-/
theorem dampedCenteredOrbitThetaState_energyLedger
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    ‖dampedCenteredOrbitThetaState hq hqOne htime‖ ^ 2 =
      ‖dampedCenteredOrbitTheta q time 0‖ ^ 2 +
        ‖leftShift
          (dampedCenteredOrbitThetaState
            hq hqOne htime)‖ ^ 2 := by
  simpa using
    norm_sq_eq_base_add_tail
      (dampedCenteredOrbitThetaState hq hqOne htime)

/--
Deflation of the inflated concrete theta state returns that state exactly.
This is the carrier coisometry, not an arithmetic Xi-selection statement.
-/
theorem concreteTheta_deflation_after_inflation
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    hatDeflationShift
        (hatInflationShift
          (dampedCenteredOrbitThetaState
            hq hqOne htime)) =
      dampedCenteredOrbitThetaState hq hqOne htime := by
  exact
    hatDeflation_comp_hatInflation
      (dampedCenteredOrbitThetaState hq hqOne htime)

end

end NativeHatThetaChannelState
end AnalyticEEP
end HatHull
end EEPRH
