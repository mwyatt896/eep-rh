import EEPRH.HatHull.CAPFWindowRenewalCounts

/-!
# Exact finite generating identity for the `F⁰` renewal language

The graph-defined first-return counts satisfy the denominator recurrence

`1 - 8t + 11t² - 8t³ + t⁴`.

This file proves the corresponding generating-function statement without
assuming convergence.  Every finite partial sum has an exact four-term tail.
Only after that algebraic identity is established do we state the analytic
consequence: if the partial sums converge and the explicit tail vanishes,
then their value at the Hat area contraction is exactly one.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowRenewalGeneratingFunction

open scoped BigOperators Topology
open Filter
open CAPFWindowRenewalPolynomial
open CAPFWindowRenewalCounts

/-- Finite one-based renewal generating sum through `cutoff`. -/
def renewalPartialSum
    (cutoff : ℕ)
    (t : ℝ) : ℝ :=
  Finset.sum (Finset.range cutoff)
    (fun index =>
      (firstReturnCountAtDepth (index + 1) : ℝ) *
        t ^ (index + 1))

/--
The exact boundary tail after truncating through depth `offset+5`.
-/
def renewalTail
    (offset : ℕ)
    (t : ℝ) : ℝ :=
  -(firstReturnCountAtDepth (offset + 6) : ℝ) *
      t ^ (offset + 6) +
    (11 * (firstReturnCountAtDepth (offset + 5) : ℝ) -
        8 * (firstReturnCountAtDepth (offset + 4) : ℝ) +
        (firstReturnCountAtDepth (offset + 3) : ℝ)) *
      t ^ (offset + 7) +
    (-8 * (firstReturnCountAtDepth (offset + 5) : ℝ) +
        (firstReturnCountAtDepth (offset + 4) : ℝ)) *
      t ^ (offset + 8) +
    (firstReturnCountAtDepth (offset + 5) : ℝ) *
      t ^ (offset + 9)

/-- Adding one more count adds exactly its next monomial. -/
theorem renewalPartialSum_succ
    (cutoff : ℕ)
    (t : ℝ) :
    renewalPartialSum (cutoff + 1) t =
      renewalPartialSum cutoff t +
        (firstReturnCountAtDepth (cutoff + 1) : ℝ) *
          t ^ (cutoff + 1) := by
  simp [renewalPartialSum, Finset.sum_range_succ]

/--
The tail update is exactly multiplication of the new monomial by the
renewal denominator.
-/
theorem renewalTail_succ
    (offset : ℕ)
    (t : ℝ) :
    renewalTail (offset + 1) t =
      renewalTail offset t +
        renewalDenominator t *
          (firstReturnCountAtDepth (offset + 6) : ℝ) *
          t ^ (offset + 6) := by
  have recurrenceInt :=
    firstReturnCountAtDepth_recurrence
      (offset + 1)
  have recurrenceReal :
      (firstReturnCountAtDepth (offset + 7) : ℝ) =
        8 * (firstReturnCountAtDepth (offset + 6) : ℝ) -
          11 * (firstReturnCountAtDepth (offset + 5) : ℝ) +
          8 * (firstReturnCountAtDepth (offset + 4) : ℝ) -
          (firstReturnCountAtDepth (offset + 3) : ℝ) := by
    exact_mod_cast recurrenceInt
  unfold renewalTail renewalDenominator
  rw [recurrenceReal]
  simp only [pow_succ]
  ring

/--
Exact finite rational identity.  No convergence, separation, measure, or
infinite-series premise occurs in this theorem.
-/
theorem renewalDenominator_mul_partialSum
    (offset : ℕ)
    (t : ℝ) :
    renewalDenominator t *
        renewalPartialSum (offset + 5) t =
      renewalNumerator t + renewalTail offset t := by
  induction offset with
  | zero =>
      have countSix :
          firstReturnCountAtDepth 6 = 3776 := by
        have recurrence :=
          firstReturnCountAtDepth_recurrence 0
        rw [firstReturnCountAtDepth_five,
          firstReturnCountAtDepth_four,
          firstReturnCountAtDepth_three,
          firstReturnCountAtDepth_two] at recurrence
        norm_num at recurrence ⊢
        exact recurrence
      rw [show 0 + 5 = 5 by decide]
      norm_num [renewalPartialSum,
        Finset.sum_range_succ, renewalTail,
        renewalNumerator, renewalDenominator,
        firstReturnCountAtDepth_one,
        firstReturnCountAtDepth_two,
        firstReturnCountAtDepth_three,
        firstReturnCountAtDepth_four,
        firstReturnCountAtDepth_five,
        countSix]
      ring
  | succ offset inductionHypothesis =>
      rw [show offset + 1 + 5 =
          (offset + 5) + 1 by omega,
        renewalPartialSum_succ,
        mul_add,
        inductionHypothesis,
        renewalTail_succ]
      ring

/--
At the Hat area contraction, every finite partial sum differs from one by
exactly its explicit tail divided by the nonzero renewal denominator.
-/
theorem renewalPartialSum_sub_one
    (offset : ℕ) :
    renewalPartialSum (offset + 5)
          renewalAreaContraction - 1 =
      renewalTail offset renewalAreaContraction /
        renewalDenominator renewalAreaContraction := by
  have finiteIdentity :=
    renewalDenominator_mul_partialSum
      offset renewalAreaContraction
  rw [renewalNumerator_eq_denominator] at finiteIdentity
  field_simp [renewalDenominator_ne_zero]
  linarith

/--
The exact infinite evaluation, conditional only on convergence of the
graph-defined partial sums and vanishing of the explicit boundary tail.
-/
theorem renewalLimit_eq_one
    (limit : ℝ)
    (partialConverges :
      Tendsto
        (fun offset : ℕ =>
          renewalPartialSum (offset + 5)
            renewalAreaContraction)
        atTop
        (𝓝 limit))
    (tailVanishes :
      Tendsto
        (fun offset : ℕ =>
          renewalTail offset renewalAreaContraction)
        atTop
        (𝓝 0)) :
    limit = 1 := by
  have differenceConverges :
      Tendsto
        (fun offset : ℕ =>
          renewalPartialSum (offset + 5)
              renewalAreaContraction - 1)
        atTop
        (𝓝 (limit - 1)) :=
    partialConverges.sub_const 1
  have quotientConverges :
      Tendsto
        (fun offset : ℕ =>
          renewalTail offset renewalAreaContraction /
            renewalDenominator renewalAreaContraction)
        atTop
        (𝓝 0) := by
    simpa using
      tailVanishes.div_const
        (renewalDenominator renewalAreaContraction)
  have differenceConvergesZero :
      Tendsto
        (fun offset : ℕ =>
          renewalPartialSum (offset + 5)
              renewalAreaContraction - 1)
        atTop
        (𝓝 0) := by
    apply quotientConverges.congr'
    filter_upwards [] with offset
    symm
    exact renewalPartialSum_sub_one offset
  have : limit - 1 = 0 :=
    tendsto_nhds_unique
      differenceConverges differenceConvergesZero
  linarith

end CAPFWindowRenewalGeneratingFunction
end HatHull
end EEPRH
