import EEPRH.AnalyticEEP.NativeEulerCAPGradedGreenColligation

/-!
# The oriented adjacent-degree CAP carrier

The positive-prism obstruction came from asking a nonnegative square to equal
the sign-changing hierarchy flux.  This file performs the first approved
repair without changing any arithmetic or geometric source: retain two
adjacent hierarchy degrees and measure them with a fixed oriented form.

For `m = eta^(sigma - 1/2)` and an authenticated degree-two Hat state `x`,
the oriented carrier is

`(sqrt 2 * m * W x, sqrt 2 * m^2 * W x)`.

Its `J = diag(+1,-1)` energy is exactly

`2 m^2 (1-m^2) ||x||^2`,

which is the already-derived graded CAP collar flux.  No zero, critical-line,
or RH premise occurs in the construction or proof.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPOrientedDegreePair

open NativeEulerCAPGradedGreenColligation
open NativeEulerCAPGradedScaleConnection

noncomputable section

/-- Two adjacent degree-two occurrence channels.  The first is the visible
degree and the second is the next hierarchy degree. -/
abbrev OrientedDegreePair :=
  DegreeTwoHatOccurrenceHilbert × DegreeTwoHatOccurrenceHilbert

/-- The fixed Krein signature on the adjacent-degree carrier. -/
def orientedDegreeJEnergy (pair : OrientedDegreePair) : ℝ :=
  ‖pair.1‖ ^ 2 - ‖pair.2‖ ^ 2

/-- The authenticated adjacent-degree lift.  Both entries use the same
occurrence isometry; only their hierarchy degrees differ. -/
def orientedDegreePair
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    OrientedDegreePair :=
  ((Real.sqrt 2 * multiplier) • degreeTwoOccurrenceW state,
    (Real.sqrt 2 * multiplier ^ 2) • degreeTwoOccurrenceW state)

/-- Exact oriented energy of the adjacent-degree lift. -/
theorem orientedDegreeJEnergy_orientedDegreePair
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    orientedDegreeJEnergy (orientedDegreePair multiplier state) =
      2 * multiplier ^ 2 * (1 - multiplier ^ 2) * ‖state‖ ^ 2 := by
  unfold orientedDegreeJEnergy orientedDegreePair
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    degreeTwoOccurrenceW_norm]
  simp only [mul_pow, sq_abs]
  have hsqrt : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
    norm_num
  rw [hsqrt]
  ring

/-- The oriented energy is not an invented replacement for the CAP flux: it
is definitionally connected to the already authenticated graded collar and
proved equal to its signed Green flux. -/
theorem orientedDegreeJEnergy_eq_signedGreenFlux
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    orientedDegreeJEnergy (orientedDegreePair multiplier state) =
      NativeEulerCAPAugmentedSignedGreen.signedGreenFlux
        (gradedGreenPort multiplier state) := by
  rw [orientedDegreeJEnergy_orientedDegreePair,
    signedGreenFlux_gradedGreenPort]

/-- At the centered hierarchy the two adjacent-degree channels balance. -/
theorem orientedDegreeJEnergy_eq_zero_at_center
    (state : DegreeTwoHatParentHilbert) :
    orientedDegreeJEnergy (orientedDegreePair 1 state) = 0 := by
  rw [orientedDegreeJEnergy_orientedDegreePair]
  norm_num

/-- On the strict-right hierarchy the oriented energy is genuinely negative,
which is precisely what the discarded positive-prism carrier could not
represent. -/
theorem orientedDegreeJEnergy_neg_of_one_lt
    {multiplier : ℝ} {state : DegreeTwoHatParentHilbert}
    (hmultiplier : 1 < multiplier) (hstate : state ≠ 0) :
    orientedDegreeJEnergy (orientedDegreePair multiplier state) < 0 := by
  rw [orientedDegreeJEnergy_orientedDegreePair]
  have hmpos : 0 < multiplier := lt_trans (by norm_num) hmultiplier
  have hnorm : 0 < ‖state‖ := norm_pos_iff.mpr hstate
  have hprefix : 0 < 2 * multiplier ^ 2 * ‖state‖ ^ 2 := by positivity
  have hfactor : 1 - multiplier ^ 2 < 0 := by nlinarith
  calc
    2 * multiplier ^ 2 * (1 - multiplier ^ 2) * ‖state‖ ^ 2 =
        (2 * multiplier ^ 2 * ‖state‖ ^ 2) *
          (1 - multiplier ^ 2) := by ring
    _ < 0 := mul_neg_of_pos_of_neg hprefix hfactor

end

end NativeEulerCAPOrientedDegreePair
end AnalyticEEP
end HatHull
end EEPRH
