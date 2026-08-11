import EEPRH.AnalyticEEP.NativeHatThetaOrbitChannels
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A geometrically damped infinite Hat-orbit theta tower

`NativeHatThetaOrbitChannels` constructs the exact forward Hat-inflation
orbit of the ordinary square-frequency line.  Its depth-`n` theta channel is
an ordinary integral theta at effective heat time

`t wₙ`, where

`wₙ = η₊^(2n) + η₋^(2n)`.

The full theta has a permanent neutral mode and therefore tends to `1`.
The analytic carrier in this file removes that neutral mode and weights
channel `n` by `q^n`, for `0 < q < 1`.

Two convergence statements are proved.

* The damped, neutral-subtracted channel tower is summable for every
  `0 < q < 1`.
* Its clock-weighted mass, obtained by multiplying channel `n` by `wₙ`,
  is summable under the stronger sufficient condition

  `q η₊² < 1`.

The second condition exactly offsets growth of the bare geometric envelope;
the faster decay of the centered theta may permit weaker hypotheses.  One
convenient explicit choice

`q_Hat = 1 / (2 η₊²)`

is supplied and proved to satisfy `q_Hat η₊² = 1/2`.

Finally, the weighted tower obeys an exact pointwise channel-shift covariance:
advancing from depth `n` to `n+1` is Hat inflation of every frequency,
together with one factor of `q`.  The clock-weighted mass
obeys the corresponding cross-multiplied covariance with `wₙ` and `wₙ₊₁`.

This constructs a convergent scalar orbit-tower sum and a finite
clock-weighted mass.  It does not yet package the channels into a fixed Hilbert
carrier, identify them with the Hat hull's actual dynamical spectrum, or
construct an arithmetic selector, coisometric aggregation, Xi passivity, or
an RH implication.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatThetaWeightedOrbitTower

open scoped BigOperators
open NativeRenormalizedEulerThetaBridge
open NativeArithmeticThetaReciprocity
open NativeHatFrequencyModule
open NativeHatFrequencyTheta
open NativeHatThetaOrbitChannels

noncomputable section

/-! ## Growth of the Hat channel clock -/

/-- The expanding Hat root is strictly larger than one. -/
theorem one_lt_etaReal :
    1 < etaReal := by
  rw [etaReal]
  have hsqrt : 0 ≤ Real.sqrt 5 :=
    Real.sqrt_nonneg 5
  nlinarith

/-- The contracting Hat root lies below the expanding root. -/
theorem etaConjReal_lt_etaReal :
    etaConjReal < etaReal := by
  rw [etaConjReal, etaReal]
  have hsqrt : 0 < Real.sqrt 5 :=
    Real.sqrt_pos.2 (by norm_num)
  nlinarith

/-- Every orbit-channel heat multiplier is at least one. -/
theorem one_le_orbitChannelWeight
    (depth : ℕ) :
    1 ≤ orbitChannelWeight depth := by
  have hetaPower :
      1 ≤ etaReal ^ depth :=
    one_le_pow₀ (le_of_lt one_lt_etaReal)
  have hetaSquare :
      1 ≤ (etaReal ^ depth) ^ 2 :=
    one_le_pow₀ hetaPower
  unfold orbitChannelWeight
  nlinarith [
    sq_nonneg (etaConjReal ^ depth)]

/-- Geometric envelope which pays for one power of the channel clock. -/
def geometricOrbitEnvelope
    (q : ℝ)
    (depth : ℕ) : ℝ :=
  q ^ depth * orbitChannelWeight depth

/--
The geometric envelope splits exactly into the two conjugate geometric
series.
-/
theorem geometricOrbitEnvelope_eq
    (q : ℝ)
    (depth : ℕ) :
    geometricOrbitEnvelope q depth =
      (q * etaReal ^ 2) ^ depth +
        (q * etaConjReal ^ 2) ^ depth := by
  unfold geometricOrbitEnvelope orbitChannelWeight
  rw [mul_add, mul_pow, mul_pow]
  ring

/--
If damping beats the expanding Hat embedding, then it also beats the
contracting embedding.
-/
theorem damping_beats_contracting
    {q : ℝ}
    (hq : 0 < q)
    (hexpanding : q * etaReal ^ 2 < 1) :
    q * etaConjReal ^ 2 < 1 := by
  have hroot :
      etaConjReal ≤ etaReal :=
    le_of_lt etaConjReal_lt_etaReal
  have hsquare :
      etaConjReal ^ 2 ≤ etaReal ^ 2 :=
    pow_le_pow_left₀
      (le_of_lt etaConjReal_pos)
      hroot 2
  exact
    (mul_le_mul_of_nonneg_left hsquare
      (le_of_lt hq)).trans_lt hexpanding

/--
The geometric envelope is summable when `q η₊² < 1`.  This is a sufficient
condition which offsets the largest Hat-orbit growth rate.
-/
theorem summable_geometricOrbitEnvelope
    {q : ℝ}
    (hq : 0 < q)
    (hexpanding : q * etaReal ^ 2 < 1) :
    Summable (geometricOrbitEnvelope q) := by
  have hExpandingNonneg :
      0 ≤ q * etaReal ^ 2 := by
    positivity
  have hContractingNonneg :
      0 ≤ q * etaConjReal ^ 2 := by
    positivity
  have hExpanding :
      Summable
        (fun depth : ℕ =>
          (q * etaReal ^ 2) ^ depth) :=
    summable_geometric_of_lt_one
      hExpandingNonneg hexpanding
  have hContracting :
      Summable
        (fun depth : ℕ =>
          (q * etaConjReal ^ 2) ^ depth) :=
    summable_geometric_of_lt_one
      hContractingNonneg
      (damping_beats_contracting hq hexpanding)
  refine (hExpanding.add hContracting).congr ?_
  intro depth
  exact (geometricOrbitEnvelope_eq q depth).symm

/-! ## An explicit half-ratio damping -/

/-- A convenient explicit damping with expanding ratio exactly `1/2`. -/
def canonicalOrbitDamping : ℝ :=
  1 / (2 * etaReal ^ 2)

theorem canonicalOrbitDamping_pos :
    0 < canonicalOrbitDamping := by
  unfold canonicalOrbitDamping
  exact one_div_pos.mpr
    (mul_pos (by norm_num)
      (sq_pos_of_pos etaReal_pos))

theorem canonicalOrbitDamping_lt_one :
    canonicalOrbitDamping < 1 := by
  unfold canonicalOrbitDamping
  rw [div_lt_one
    (mul_pos (by norm_num)
      (sq_pos_of_pos etaReal_pos))]
  nlinarith [
    one_lt_etaReal,
    sq_nonneg (etaReal - 1)]

theorem canonicalOrbitDamping_mul_etaReal_sq :
    canonicalOrbitDamping * etaReal ^ 2 = 1 / 2 := by
  unfold canonicalOrbitDamping
  field_simp [ne_of_gt etaReal_pos]

theorem canonicalOrbitDamping_beats_growth :
    canonicalOrbitDamping * etaReal ^ 2 < 1 := by
  rw [canonicalOrbitDamping_mul_etaReal_sq]
  norm_num

theorem summable_canonical_geometricOrbitEnvelope :
    Summable
      (geometricOrbitEnvelope canonicalOrbitDamping) :=
  summable_geometricOrbitEnvelope
    canonicalOrbitDamping_pos
    canonicalOrbitDamping_beats_growth

/-! ## The neutral-subtracted channel tower -/

/-- Remove the permanent zero-frequency mode from one orbit channel. -/
def centeredDiagonalOrbitTheta
    (depth : ℕ)
    (time : ℝ) : ℝ :=
  diagonalOrbitTheta depth time - 1

/--
The centered channel is exactly the already constructed renormalized
arithmetic theta at its effective Hat heat time.
-/
theorem centeredDiagonalOrbitTheta_eq_renormalized
    (depth : ℕ)
    {time : ℝ}
    (htime : 0 < time) :
    centeredDiagonalOrbitTheta depth time =
      renormalizedArithmeticTheta
        (time * orbitChannelWeight depth) := by
  exact diagonalOrbitTheta_sub_one depth htime

theorem centeredDiagonalOrbitTheta_pos
    (depth : ℕ)
    {time : ℝ}
    (htime : 0 < time) :
    0 < centeredDiagonalOrbitTheta depth time := by
  rw [centeredDiagonalOrbitTheta_eq_renormalized
    depth htime]
  exact
    renormalizedArithmeticTheta_pos
      (mul_pos htime (orbitChannelWeight_pos depth))

/-- One arithmetic heat mode decreases as heat time increases. -/
theorem orbitArithmeticThetaMode_antitone
    {earlier later : ℝ}
    (h : earlier ≤ later)
    (mode : ℕ) :
    arithmeticThetaMode later mode ≤
      arithmeticThetaMode earlier mode := by
  unfold arithmeticThetaMode heatDamping
  apply Real.exp_le_exp.mpr
  have hrate := arithmeticModeRate_pos mode
  nlinarith

/-- The renormalized nonconstant theta decreases with positive heat time. -/
theorem orbitRenormalizedArithmeticTheta_antitone
    {earlier later : ℝ}
    (hearlier : 0 < earlier)
    (h : earlier ≤ later) :
    renormalizedArithmeticTheta later ≤
      renormalizedArithmeticTheta earlier := by
  have hlater : 0 < later :=
    lt_of_lt_of_le hearlier h
  unfold renormalizedArithmeticTheta
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact
    Summable.tsum_le_tsum
      (orbitArithmeticThetaMode_antitone h)
      (summable_arithmeticThetaMode hlater)
      (summable_arithmeticThetaMode hearlier)

/-- Every centered orbit channel is bounded by the base heat remainder. -/
theorem centeredDiagonalOrbitTheta_le_base
    (depth : ℕ)
    {time : ℝ}
    (htime : 0 < time) :
    centeredDiagonalOrbitTheta depth time ≤
      renormalizedArithmeticTheta time := by
  rw [centeredDiagonalOrbitTheta_eq_renormalized
    depth htime]
  apply orbitRenormalizedArithmeticTheta_antitone htime
  have hweight := one_le_orbitChannelWeight depth
  nlinarith

/-- Geometrically damped, neutral-subtracted Hat theta channel. -/
def dampedCenteredOrbitTheta
    (q time : ℝ)
    (depth : ℕ) : ℝ :=
  q ^ depth * centeredDiagonalOrbitTheta depth time

theorem dampedCenteredOrbitTheta_nonneg
    {q time : ℝ}
    (hq : 0 ≤ q)
    (htime : 0 < time)
    (depth : ℕ) :
    0 ≤ dampedCenteredOrbitTheta q time depth := by
  unfold dampedCenteredOrbitTheta
  exact mul_nonneg
    (pow_nonneg hq depth)
    (le_of_lt
      (centeredDiagonalOrbitTheta_pos depth htime))

/--
The neutral-subtracted channel tower is summable for every geometric damping
`0 < q < 1`.
-/
theorem summable_dampedCenteredOrbitTheta
    {q time : ℝ}
    (hq : 0 < q)
    (hqOne : q < 1)
    (htime : 0 < time) :
    Summable (dampedCenteredOrbitTheta q time) := by
  have hgeometric :
      Summable (fun depth : ℕ => q ^ depth) :=
    summable_geometric_of_lt_one
      (le_of_lt hq) hqOne
  have hmajorant :
      Summable
        (fun depth : ℕ =>
          renormalizedArithmeticTheta time *
            q ^ depth) :=
    hgeometric.mul_left
      (renormalizedArithmeticTheta time)
  refine Summable.of_nonneg_of_le
    (dampedCenteredOrbitTheta_nonneg
      (le_of_lt hq) htime) ?_ hmajorant
  intro depth
  unfold dampedCenteredOrbitTheta
  have hpower : 0 ≤ q ^ depth :=
    pow_nonneg (le_of_lt hq) depth
  have hbound :=
    mul_le_mul_of_nonneg_left
      (centeredDiagonalOrbitTheta_le_base
        depth htime)
      hpower
  nlinarith

/-!
## Finite clock-weighted mass

The following tower charges channel `n` its actual clock `wₙ`.  Its
summability is stronger than mere summability of the damped channels and is
the precise statement that damping offsets Hat-frequency growth.
-/

/-- Clock-weighted mass of the damped centered channel tower. -/
def energyWeightedCenteredOrbitTheta
    (q time : ℝ)
    (depth : ℕ) : ℝ :=
  geometricOrbitEnvelope q depth *
    centeredDiagonalOrbitTheta depth time

theorem energyWeightedCenteredOrbitTheta_nonneg
    {q time : ℝ}
    (hq : 0 ≤ q)
    (htime : 0 < time)
    (depth : ℕ) :
    0 ≤ energyWeightedCenteredOrbitTheta q time depth := by
  unfold energyWeightedCenteredOrbitTheta
    geometricOrbitEnvelope
  exact mul_nonneg
    (mul_nonneg
      (pow_nonneg hq depth)
      (le_of_lt (orbitChannelWeight_pos depth)))
    (le_of_lt
      (centeredDiagonalOrbitTheta_pos depth htime))

/--
If `q η₊² < 1`, the tower has finite clock-weighted mass.
-/
theorem summable_energyWeightedCenteredOrbitTheta
    {q time : ℝ}
    (hq : 0 < q)
    (hexpanding : q * etaReal ^ 2 < 1)
    (htime : 0 < time) :
    Summable
      (energyWeightedCenteredOrbitTheta q time) := by
  have henvelope :
      Summable (geometricOrbitEnvelope q) :=
    summable_geometricOrbitEnvelope hq hexpanding
  have hmajorant :
      Summable
        (fun depth : ℕ =>
          renormalizedArithmeticTheta time *
            geometricOrbitEnvelope q depth) :=
    henvelope.mul_left
      (renormalizedArithmeticTheta time)
  refine Summable.of_nonneg_of_le
    (energyWeightedCenteredOrbitTheta_nonneg
      (le_of_lt hq) htime) ?_ hmajorant
  intro depth
  unfold energyWeightedCenteredOrbitTheta
  have henvelopeNonneg :
      0 ≤ geometricOrbitEnvelope q depth := by
    unfold geometricOrbitEnvelope
    exact mul_nonneg
      (pow_nonneg (le_of_lt hq) depth)
      (le_of_lt (orbitChannelWeight_pos depth))
  have hbound :=
    mul_le_mul_of_nonneg_left
      (centeredDiagonalOrbitTheta_le_base
        depth htime)
      henvelopeNonneg
  nlinarith

theorem summable_canonical_energyWeightedCenteredOrbitTheta
    {time : ℝ}
    (htime : 0 < time) :
    Summable
      (energyWeightedCenteredOrbitTheta
        canonicalOrbitDamping time) :=
  summable_energyWeightedCenteredOrbitTheta
    canonicalOrbitDamping_pos
    canonicalOrbitDamping_beats_growth
    htime

/-! ## Exact Hat channel-shift covariance -/

/--
The centered theta obtained by inflating every frequency of channel `depth`.
-/
def inflatedCenteredOrbitTheta
    (depth : ℕ)
    (time : ℝ) : ℝ :=
  (∑' mode : ℤ,
    hatFrequencyGaussian time 1 1
      (inflateFrequency
        (diagonalOrbitFrequency depth mode))) - 1

/-- Frequency inflation realizes exactly the next centered channel. -/
theorem inflatedCenteredOrbitTheta_eq_succ
    (depth : ℕ)
    (time : ℝ) :
    inflatedCenteredOrbitTheta depth time =
      centeredDiagonalOrbitTheta (depth + 1) time := by
  unfold inflatedCenteredOrbitTheta
    centeredDiagonalOrbitTheta diagonalOrbitTheta
    diagonalOrbitGaussian
  congr 1
  apply tsum_congr
  intro mode
  rw [diagonalOrbitFrequency_channelShift]

/--
Exact covariance of the damped tower: one Hat-frequency inflation and one
factor of `q` advance the tower by one channel.
-/
theorem dampedCenteredOrbitTheta_shift
    (q time : ℝ)
    (depth : ℕ) :
    dampedCenteredOrbitTheta q time (depth + 1) =
      q *
        (q ^ depth *
          inflatedCenteredOrbitTheta depth time) := by
  rw [inflatedCenteredOrbitTheta_eq_succ]
  unfold dampedCenteredOrbitTheta
  rw [pow_succ]
  ring

/--
Exact pointwise covariance of the clock-weighted mass, written without division:
the old and new channel clocks cross-multiply around the Hat-inflated
channel.
-/
theorem energyWeightedCenteredOrbitTheta_shift
    (q time : ℝ)
    (depth : ℕ) :
    orbitChannelWeight depth *
        energyWeightedCenteredOrbitTheta
          q time (depth + 1) =
      q * orbitChannelWeight (depth + 1) *
        (geometricOrbitEnvelope q depth *
          inflatedCenteredOrbitTheta depth time) := by
  rw [inflatedCenteredOrbitTheta_eq_succ]
  unfold energyWeightedCenteredOrbitTheta
    geometricOrbitEnvelope
  rw [pow_succ]
  ring

/-- The convergent scalar obtained by summing the damped centered tower. -/
def dampedCenteredOrbitTowerSum
    (q time : ℝ) : ℝ :=
  ∑' depth : ℕ,
    dampedCenteredOrbitTheta q time depth

/-- The convergent clock-weighted mass of the tower. -/
def energyWeightedCenteredOrbitTowerSum
    (q time : ℝ) : ℝ :=
  ∑' depth : ℕ,
    energyWeightedCenteredOrbitTheta q time depth

end

end NativeHatThetaWeightedOrbitTower
end AnalyticEEP
end HatHull
end EEPRH
