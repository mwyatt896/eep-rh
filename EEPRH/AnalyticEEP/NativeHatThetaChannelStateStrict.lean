import EEPRH.AnalyticEEP.NativeHatThetaChannelState

/-!
# Strict energy facts for the concrete Hat theta channel state

The concrete damped centered orbit state is not merely square-summable.  At
every channel depth its coefficient is strictly positive whenever
`0 < q < 1` and `0 < time`.  In particular:

* the base channel is positive;
* the full state is nonzero;
* its deflated tail is nonzero; and
* the deflation compression ratio lies strictly between zero and one.

The strict upper bound follows from the exact Pythagorean ledger: the
positive base channel carries strictly positive energy, so the nonzero tail
cannot retain the entire norm of the state.

These are assumption-free facts about the constructed damped Hat-PF theta
state.  They do not identify that state with an Euler/Xi arithmetic state or
prove an arithmetic selection law.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatThetaChannelStateStrict

open scoped ENNReal lp
open NativeRenormalizedEulerThetaBridge
open NativeHatThetaOrbitChannels
open NativeHatThetaWeightedOrbitTower
open NativeHatThetaChannelHilbert
open NativeHatThetaChannelState

noncomputable section

/-! ## Strict positivity of every concrete channel -/

/-- Every damped centered orbit coefficient is strictly positive. -/
theorem dampedCenteredOrbitTheta_pos
    {q time : ℝ}
    (hq : 0 < q)
    (htime : 0 < time)
    (depth : ℕ) :
    0 < dampedCenteredOrbitTheta q time depth := by
  unfold dampedCenteredOrbitTheta
  exact
    mul_pos
      (pow_pos hq depth)
      (centeredDiagonalOrbitTheta_pos depth htime)

/--
The base coefficient is exactly the renormalized arithmetic theta at twice
the input heat time.
-/
theorem dampedCenteredOrbitTheta_zero
    {q time : ℝ}
    (htime : 0 < time) :
    dampedCenteredOrbitTheta q time 0 =
      renormalizedArithmeticTheta (2 * time) := by
  unfold dampedCenteredOrbitTheta
  rw [pow_zero, one_mul,
    centeredDiagonalOrbitTheta_eq_renormalized 0 htime,
    orbitChannelWeight_zero]
  congr 1
  ring

/-- The base coefficient is strictly positive. -/
theorem dampedCenteredOrbitTheta_zero_pos
    {q time : ℝ}
    (hq : 0 < q)
    (htime : 0 < time) :
    0 < dampedCenteredOrbitTheta q time 0 :=
  dampedCenteredOrbitTheta_pos hq htime 0

/-- The concrete Hilbert state has a strictly positive base coefficient. -/
theorem dampedCenteredOrbitThetaState_zero_pos
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    0 <
      dampedCenteredOrbitThetaState
        hq hqOne htime 0 := by
  rw [dampedCenteredOrbitThetaState_apply]
  exact dampedCenteredOrbitTheta_zero_pos hq htime

/-! ## Nontriviality of the state and tail -/

/-- The concrete damped centered theta state is nonzero. -/
theorem dampedCenteredOrbitThetaState_ne_zero
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    dampedCenteredOrbitThetaState
        hq hqOne htime ≠
      0 := by
  intro hzero
  have hcoordinate :=
    congrArg
      (fun state : HatThetaChannelHilbert => state 0)
      hzero
  simp at hcoordinate
  exact
    (ne_of_gt
      (dampedCenteredOrbitTheta_zero_pos hq htime))
      hcoordinate

/-- The first coefficient of the deflated tail is strictly positive. -/
theorem leftShift_dampedCenteredOrbitThetaState_zero_pos
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    0 <
      leftShift
        (dampedCenteredOrbitThetaState
          hq hqOne htime) 0 := by
  rw [leftShift_apply,
    dampedCenteredOrbitThetaState_apply]
  exact dampedCenteredOrbitTheta_pos hq htime 1

/-- The deflated theta tail remains nonzero. -/
theorem leftShift_dampedCenteredOrbitThetaState_ne_zero
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    leftShift
        (dampedCenteredOrbitThetaState
          hq hqOne htime) ≠
      0 := by
  intro hzero
  have hcoordinate :=
    congrArg
      (fun state : HatThetaChannelHilbert => state 0)
      hzero
  simp at hcoordinate
  exact
    (ne_of_gt
      (dampedCenteredOrbitTheta_pos hq htime 1))
      hcoordinate

/-! ## Strict norm compression -/

/-- The concrete state has strictly positive Hilbert norm. -/
theorem norm_dampedCenteredOrbitThetaState_pos
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    0 <
      ‖dampedCenteredOrbitThetaState
        hq hqOne htime‖ :=
  norm_pos_iff.mpr
    (dampedCenteredOrbitThetaState_ne_zero
      hq hqOne htime)

/-- The concrete deflated tail has strictly positive Hilbert norm. -/
theorem norm_leftShift_dampedCenteredOrbitThetaState_pos
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    0 <
      ‖leftShift
        (dampedCenteredOrbitThetaState
          hq hqOne htime)‖ :=
  norm_pos_iff.mpr
    (leftShift_dampedCenteredOrbitThetaState_ne_zero
      hq hqOne htime)

/--
Deflation strictly decreases the norm of this concrete state.  Strictness is
paid for exactly by the positive base-channel energy.
-/
theorem norm_leftShift_dampedCenteredOrbitThetaState_lt
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    ‖leftShift
        (dampedCenteredOrbitThetaState
          hq hqOne htime)‖ <
      ‖dampedCenteredOrbitThetaState
        hq hqOne htime‖ := by
  have hledger :=
    dampedCenteredOrbitThetaState_energyLedger
      hq hqOne htime
  have hbase :=
    dampedCenteredOrbitTheta_zero_pos hq htime
  have hstate :=
    norm_dampedCenteredOrbitThetaState_pos
      hq hqOne htime
  have htail :
      0 ≤
        ‖leftShift
          (dampedCenteredOrbitThetaState
            hq hqOne htime)‖ :=
    norm_nonneg _
  rw [Real.norm_eq_abs,
    abs_of_pos hbase] at hledger
  nlinarith [sq_pos_of_pos hbase]

/-! ## The exact strict compression ratio -/

/-- Norm ratio retained by one theta-channel deflation. -/
def thetaCompressionRatio
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    ℝ :=
  ‖leftShift
      (dampedCenteredOrbitThetaState
        hq hqOne htime)‖ /
    ‖dampedCenteredOrbitThetaState
      hq hqOne htime‖

/-- The concrete compression ratio is strictly positive. -/
theorem thetaCompressionRatio_pos
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    0 < thetaCompressionRatio hq hqOne htime := by
  unfold thetaCompressionRatio
  exact
    div_pos
      (norm_leftShift_dampedCenteredOrbitThetaState_pos
        hq hqOne htime)
      (norm_dampedCenteredOrbitThetaState_pos
        hq hqOne htime)

/-- The concrete compression ratio is strictly below one. -/
theorem thetaCompressionRatio_lt_one
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    thetaCompressionRatio hq hqOne htime < 1 := by
  unfold thetaCompressionRatio
  exact
    (div_lt_one
      (norm_dampedCenteredOrbitThetaState_pos
        hq hqOne htime)).mpr
      (norm_leftShift_dampedCenteredOrbitThetaState_lt
        hq hqOne htime)

/-- Combined sharp interval for one-step theta compression. -/
theorem thetaCompressionRatio_mem_Ioo
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    thetaCompressionRatio hq hqOne htime ∈
      Set.Ioo 0 1 :=
  ⟨thetaCompressionRatio_pos hq hqOne htime,
    thetaCompressionRatio_lt_one hq hqOne htime⟩

end

end NativeHatThetaChannelStateStrict
end AnalyticEEP
end HatHull
end EEPRH
