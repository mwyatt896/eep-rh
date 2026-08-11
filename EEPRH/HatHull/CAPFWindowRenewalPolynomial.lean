import EEPRH.HatHull.CAPFWindowFirstReturn

/-!
# The exact renewal polynomial at the Hat contraction

The genuine first-return language of the oriented `F⁰` CAP component is
countably infinite.  Its finite-state transfer recurrence has denominator

`1 - 8t + 11t² - 8t³ + t⁴`

and numerator

`t - 6t² + 9t³ - 8t⁴ + t⁵`.

This file isolates the algebraic part of the renewal calculation.  At the
area contraction `t = η₋²`, the Hat relation implies `t² - 7t + 1 = 0`.
The numerator and denominator therefore agree exactly, and the common value
is strictly positive.

The combinatorial transfer recurrence and convergence of the corresponding
nonnegative series are separate statements.  No infinite sum is silently
evaluated here.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowRenewalPolynomial

open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-- Numerator of the exact `F⁰` first-return generating function. -/
def renewalNumerator (t : ℝ) : ℝ :=
  t - 6 * t ^ 2 + 9 * t ^ 3 - 8 * t ^ 4 + t ^ 5

/-- Denominator of the exact `F⁰` first-return generating function. -/
def renewalDenominator (t : ℝ) : ℝ :=
  1 - 8 * t + 11 * t ^ 2 - 8 * t ^ 3 + t ^ 4

/-- The area contraction of one internal Hat substitution step. -/
def renewalAreaContraction : ℝ :=
  etaConjReal ^ 2

/-- The squared contracting Hat root has trace seven. -/
theorem renewalAreaContraction_relation :
    renewalAreaContraction ^ 2 -
        7 * renewalAreaContraction + 1 = 0 := by
  unfold renewalAreaContraction
  calc
    (etaConjReal ^ 2) ^ 2 -
          7 * etaConjReal ^ 2 + 1 =
        (etaConjReal ^ 2 - 3 * etaConjReal + 1) *
          (etaConjReal ^ 2 + 3 * etaConjReal + 1) := by
            ring
    _ = 0 := by
      rw [etaConjReal_relation]
      ring

/--
The renewal numerator minus denominator factors through the trace-seven
minimal polynomial.
-/
theorem renewalNumerator_sub_denominator_factor
    (t : ℝ) :
    renewalNumerator t - renewalDenominator t =
      (t ^ 2 - 7 * t + 1) *
        (-1 + 2 * t - 2 * t ^ 2 + t ^ 3) := by
  unfold renewalNumerator renewalDenominator
  ring

/-- At the Hat area contraction, the renewal numerator and denominator agree. -/
theorem renewalNumerator_eq_denominator :
    renewalNumerator renewalAreaContraction =
      renewalDenominator renewalAreaContraction := by
  have hfactor :=
    renewalNumerator_sub_denominator_factor
      renewalAreaContraction
  rw [renewalAreaContraction_relation] at hfactor
  have hzero :
      renewalNumerator renewalAreaContraction -
          renewalDenominator renewalAreaContraction = 0 := by
    simpa using hfactor
  exact sub_eq_zero.mp hzero

/-- Exact reduced value of the common numerator and denominator. -/
theorem renewalDenominator_eq_etaConjLinear :
    renewalDenominator renewalAreaContraction =
      -16 + 42 * etaConjReal := by
  have hrelation := etaConjReal_relation
  unfold renewalDenominator renewalAreaContraction
  have hzero :
      1 - 8 * etaConjReal ^ 2 +
            11 * (etaConjReal ^ 2) ^ 2 -
            8 * (etaConjReal ^ 2) ^ 3 +
            (etaConjReal ^ 2) ^ 4 -
            (-16 + 42 * etaConjReal) = 0 := by
    calc
      1 - 8 * etaConjReal ^ 2 +
            11 * (etaConjReal ^ 2) ^ 2 -
            8 * (etaConjReal ^ 2) ^ 3 +
            (etaConjReal ^ 2) ^ 4 -
            (-16 + 42 * etaConjReal) =
          (etaConjReal ^ 2 - 3 * etaConjReal + 1) *
            (17 + 9 * etaConjReal +
              2 * etaConjReal ^ 2 -
              3 * etaConjReal ^ 3 +
              3 * etaConjReal ^ 5 +
              etaConjReal ^ 6) := by
                ring
      _ = 0 := by rw [hrelation]; ring
  exact sub_eq_zero.mp hzero

/-- The common renewal value is nonzero (indeed strictly positive). -/
theorem renewalDenominator_pos :
    0 < renewalDenominator renewalAreaContraction := by
  rw [renewalDenominator_eq_etaConjLinear]
  have hsqrtSquare :
      (Real.sqrt 5) ^ 2 = 5 := by
    norm_num
  have hsqrtNonnegative :
      0 ≤ Real.sqrt 5 :=
    Real.sqrt_nonneg 5
  unfold etaConjReal
  nlinarith

theorem renewalDenominator_ne_zero :
    renewalDenominator renewalAreaContraction ≠ 0 :=
  ne_of_gt renewalDenominator_pos

/--
The rational renewal expression evaluates to one at the Hat area
contraction.  This is the exact algebraic endpoint needed after the
combinatorial recurrence and convergence have been proved.
-/
theorem renewalQuotient_eq_one :
    renewalNumerator renewalAreaContraction /
        renewalDenominator renewalAreaContraction = 1 := by
  rw [renewalNumerator_eq_denominator]
  exact div_self renewalDenominator_ne_zero

end

end CAPFWindowRenewalPolynomial
end HatHull
end EEPRH
