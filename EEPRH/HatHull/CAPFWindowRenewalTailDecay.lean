import EEPRH.HatHull.CAPFWindowRenewalGeneratingFunction

/-!
# Exact decay of the `F⁰` renewal tail

The first-return generating identity leaves one analytic obligation: its
explicit four-term boundary tail must vanish at the Hat area contraction.

This file discharges that obligation directly from the authenticated
twenty-four-state transition.  The finite transition admits an explicit
strict super-eigenvector at the rational rate `13 / 2`.  Since

`(13 / 2) * η₋² < 1`,

all first-return coefficients, after multiplication by the corresponding
Hat area power, decay geometrically.  No numerical approximation, infinite
series evaluation, or desired renewal conclusion is used in the proof.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowRenewalTailDecay

open scoped BigOperators Topology
open Filter
open MetaTile
open CAPInternalWindowIFS
open CAPFWindowFirstReturn
open CAPFWindowRenewalPolynomial
open CAPFWindowRenewalCounts
open CAPFWindowRenewalGeneratingFunction

noncomputable section

/-! ## A strict rational super-eigenvector -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/--
An integral positive weight on the twenty-four deleted-return states.

The entries are an exact rational resolvent certificate for the rate
`13 / 2`; their size is immaterial, while integrality makes the finite
transition check completely kernel-reducible.
-/
def renewalDecayWeight : RenewalCountVector
  | (H, orientation) =>
      ![323700377, 417806675, 438027863,
        438027863, 417806675, 323700377] orientation
  | (T, orientation) =>
      ![64732525, 67843477, 67843477,
        64732525, 50254633, 50254633] orientation
  | (P, orientation) =>
      ![273839709, 206461827, 286090233,
        306311421, 320789313, 303679077] orientation
  | (F, orientation) =>
      ![407847825, 470635035, 408116865,
        482001975, 470635035, 408116865] orientation

theorem renewalDecayWeight_pos
    (state : CAPWindowClass) :
    0 < renewalDecayWeight state := by
  rcases state with ⟨kind, orientation⟩
  cases kind <;> fin_cases orientation <;> decide

/--
The terminal first-passage vector lies below the strict super-eigenvector.
-/
theorem renewalTerminalVector_le_decayWeight
    (state : CAPWindowClass) :
    renewalTerminalVector state ≤ renewalDecayWeight state := by
  rcases state with ⟨kind, orientation⟩
  cases kind <;> fin_cases orientation <;> decide

/--
Exact strict super-eigenvector certificate:

`2 T w ≤ 13 w`.
-/
theorem renewalDecayWeight_superharmonic
    (state : CAPWindowClass) :
    2 * renewalTransition renewalDecayWeight state ≤
      13 * renewalDecayWeight state := by
  rcases state with ⟨kind, orientation⟩
  cases kind <;> fin_cases orientation <;> decide

theorem renewalTransition_mono
    (left right : RenewalCountVector)
    (h : ∀ state, left state ≤ right state)
    (target : CAPWindowClass) :
    renewalTransition left target ≤
      renewalTransition right target := by
  unfold renewalTransition
  apply Finset.sum_le_sum
  intro edge edge_mem
  split_ifs
  · exact le_rfl
  · exact h (edgeSource edge)
  · exact le_rfl

theorem renewalTransition_smul
    (scalar : ℤ)
    (vector : RenewalCountVector)
    (target : CAPWindowClass) :
    renewalTransition (scalar • vector) target =
      scalar * renewalTransition vector target := by
  change
    renewalTransitionHom (scalar • vector) target =
      scalar * renewalTransitionHom vector target
  rw [map_smul]
  rfl

theorem renewalPassageVector_succ
    (depth : ℕ) :
    renewalPassageVector (depth + 1) =
      renewalTransitionHom (renewalPassageVector depth) := by
  unfold renewalPassageVector
  rw [pow_succ']
  rfl

theorem renewalTerminalVector_nonneg
    (state : CAPWindowClass) :
    0 ≤ renewalTerminalVector state := by
  unfold renewalTerminalVector
  positivity

theorem renewalTransition_nonneg
    (vector : RenewalCountVector)
    (h : ∀ state, 0 ≤ vector state)
    (target : CAPWindowClass) :
    0 ≤ renewalTransition vector target := by
  unfold renewalTransition
  apply Finset.sum_nonneg
  intro edge edge_mem
  split_ifs
  · exact le_rfl
  · exact h (edgeSource edge)
  · exact le_rfl

theorem renewalPassageVector_nonneg
    (depth : ℕ)
    (state : CAPWindowClass) :
    0 ≤ renewalPassageVector depth state := by
  induction depth generalizing state with
  | zero =>
      simpa [renewalPassageVector] using
        renewalTerminalVector_nonneg state
  | succ depth inductionHypothesis =>
      rw [renewalPassageVector_succ]
      exact renewalTransition_nonneg _
        (fun source => inductionHypothesis source) state

/--
Every passage coordinate grows at most at the strict rational rate `13/2`.
The denominator is kept integral:

`2ⁿ vₙ(s) ≤ 13ⁿ w(s)`.
-/
theorem renewalPassageVector_decay_bound
    (depth : ℕ)
    (state : CAPWindowClass) :
    (2 : ℤ) ^ depth * renewalPassageVector depth state ≤
      (13 : ℤ) ^ depth * renewalDecayWeight state := by
  induction depth generalizing state with
  | zero =>
      simpa [renewalPassageVector] using
        renewalTerminalVector_le_decayWeight state
  | succ depth inductionHypothesis =>
      have htransition :
          renewalTransition
              ((2 : ℤ) ^ depth • renewalPassageVector depth)
              state ≤
            renewalTransition
              ((13 : ℤ) ^ depth • renewalDecayWeight)
              state :=
        renewalTransition_mono _ _
          (fun source => inductionHypothesis source) state
      rw [renewalTransition_smul,
        renewalTransition_smul] at htransition
      have hscaled :
          2 * ((2 : ℤ) ^ depth *
              renewalTransition (renewalPassageVector depth) state) ≤
            2 * ((13 : ℤ) ^ depth *
              renewalTransition renewalDecayWeight state) :=
        mul_le_mul_of_nonneg_left htransition (by norm_num)
      have hsuper :
          (13 : ℤ) ^ depth *
              (2 * renewalTransition renewalDecayWeight state) ≤
            (13 : ℤ) ^ depth *
              (13 * renewalDecayWeight state) :=
        mul_le_mul_of_nonneg_left
          (renewalDecayWeight_superharmonic state)
          (pow_nonneg (by norm_num) depth)
      rw [renewalPassageVector_succ]
      simp only [renewalTransitionHom_apply]
      rw [pow_succ', pow_succ']
      nlinarith

/-! ## Real exponential envelope -/

/-- The strict rational growth rate used by the certificate. -/
def renewalDecayRate : ℝ := 13 / 2

theorem renewalDecayRate_pos :
    0 < renewalDecayRate := by
  norm_num [renewalDecayRate]

theorem renewalDecayRate_mul_area_nonneg :
    0 ≤ renewalDecayRate * renewalAreaContraction := by
  exact mul_nonneg renewalDecayRate_pos.le
    (sq_nonneg _)

/-- The certified growth rate is strictly below the inverse Hat area scale. -/
theorem renewalDecayRate_mul_area_lt_one :
    renewalDecayRate * renewalAreaContraction < 1 := by
  have hsqrtSquare :
      (Real.sqrt 5) ^ 2 = 5 := by
    norm_num
  have hsqrtNonnegative :
      0 ≤ Real.sqrt 5 :=
    Real.sqrt_nonneg 5
  unfold renewalDecayRate renewalAreaContraction
    AnalyticEEP.NativeHatFrequencyModule.etaConjReal
  nlinarith

theorem tendsto_decayRatio_pow_zero :
    Tendsto
      (fun depth : ℕ =>
        (renewalDecayRate *
          renewalAreaContraction) ^ depth)
      atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one
    renewalDecayRate_mul_area_nonneg
    renewalDecayRate_mul_area_lt_one

/--
Real form of the finite-state envelope.
-/
theorem renewalPassageVector_real_decay_bound
    (depth : ℕ)
    (state : CAPWindowClass) :
    (renewalPassageVector depth state : ℝ) ≤
      (renewalDecayWeight state : ℝ) *
        renewalDecayRate ^ depth := by
  have hinteger :=
    renewalPassageVector_decay_bound depth state
  have hreal :
      (2 : ℝ) ^ depth *
          (renewalPassageVector depth state : ℝ) ≤
        (13 : ℝ) ^ depth *
          (renewalDecayWeight state : ℝ) := by
    exact_mod_cast hinteger
  unfold renewalDecayRate
  rw [div_pow]
  have hpow :
      0 < (2 : ℝ) ^ depth :=
    pow_pos (by norm_num) depth
  calc
    (renewalPassageVector depth state : ℝ) ≤
        ((13 : ℝ) ^ depth *
            (renewalDecayWeight state : ℝ)) /
          (2 : ℝ) ^ depth :=
      (le_div_iff₀ hpow).2 (by
        simpa [mul_comm] using hreal)
    _ = (renewalDecayWeight state : ℝ) *
          ((13 : ℝ) ^ depth / (2 : ℝ) ^ depth) := by
      field_simp

theorem firstReturnCountAtDepth_nonneg
    (depth : ℕ) :
    0 ≤ firstReturnCountAtDepth depth := by
  cases depth with
  | zero =>
      simp [firstReturnCountAtDepth]
  | succ depth =>
      exact renewalPassageVector_nonneg depth f0WindowClass

/--
One uniformly shifted first-return monomial tends to zero at the Hat area
contraction.
-/
theorem tendsto_firstReturnMonomial_zero
    (shift : ℕ) :
    Tendsto
      (fun offset : ℕ =>
        (firstReturnCountAtDepth
            (offset + shift + 1) : ℝ) *
          renewalAreaContraction ^
            (offset + shift + 1))
      atTop (𝓝 0) := by
  let weight : ℝ :=
    renewalDecayWeight f0WindowClass
  let ratio : ℝ :=
    renewalDecayRate * renewalAreaContraction
  have hupperTendsto :
      Tendsto
        (fun offset : ℕ =>
          (weight * renewalAreaContraction *
              ratio ^ shift) *
            ratio ^ offset)
        atTop (𝓝 0) := by
    simpa [ratio] using
      tendsto_decayRatio_pow_zero.const_mul
        (weight * renewalAreaContraction *
          ratio ^ shift)
  apply squeeze_zero
    (fun offset => by
      have hcount :
          (0 : ℝ) ≤
            (firstReturnCountAtDepth
              (offset + shift + 1) : ℝ) := by
        exact_mod_cast
          (firstReturnCountAtDepth_nonneg
            (offset + shift + 1))
      exact mul_nonneg hcount
        (pow_nonneg (sq_nonneg _) _))
    (fun offset => by
    have hcount :=
      renewalPassageVector_real_decay_bound
        (offset + shift) f0WindowClass
    have hcount' :
        (firstReturnCountAtDepth
            (offset + shift + 1) : ℝ) ≤
          (renewalDecayWeight f0WindowClass : ℝ) *
            renewalDecayRate ^ (offset + shift) := by
      simpa [firstReturnCountAtDepth, firstReturnCount,
        Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hcount
    change
      (firstReturnCountAtDepth
          (offset + shift + 1) : ℝ) *
          renewalAreaContraction ^
            (offset + shift + 1) ≤
        (weight * renewalAreaContraction *
            ratio ^ shift) *
          ratio ^ offset
    have harea :
        0 ≤ renewalAreaContraction ^
          (offset + shift + 1) :=
      pow_nonneg (sq_nonneg _) _
    have hmul :=
      mul_le_mul_of_nonneg_right hcount' harea
    dsimp [weight, ratio]
    rw [pow_add, pow_succ']
    ring_nf at hmul ⊢
    exact hmul)
  exact hupperTendsto

/--
Adding any fixed number of further Hat-area powers preserves decay.
-/
theorem tendsto_firstReturnMonomial_extra_zero
    (shift extra : ℕ) :
    Tendsto
      (fun offset : ℕ =>
        (firstReturnCountAtDepth
            (offset + shift + 1) : ℝ) *
          renewalAreaContraction ^
            (offset + shift + 1 + extra))
      atTop (𝓝 0) := by
  have h :=
    (tendsto_firstReturnMonomial_zero shift).mul_const
      (renewalAreaContraction ^ extra)
  simpa only [pow_add, mul_assoc, mul_zero, zero_mul] using h

/--
The explicit four-term boundary tail in the finite generating identity
vanishes unconditionally.
-/
theorem tendsto_renewalTail_zero :
    Tendsto
      (fun offset : ℕ =>
        renewalTail offset renewalAreaContraction)
      atTop (𝓝 0) := by
  have h6 :
      Tendsto
        (fun offset : ℕ =>
          (firstReturnCountAtDepth
              (offset + 6) : ℝ) *
            renewalAreaContraction ^ (offset + 6))
        atTop (𝓝 0) := by
    simpa [Nat.add_assoc] using
      tendsto_firstReturnMonomial_extra_zero 5 0
  have h5e7 :
      Tendsto
        (fun offset : ℕ =>
          (firstReturnCountAtDepth
              (offset + 5) : ℝ) *
            renewalAreaContraction ^ (offset + 7))
        atTop (𝓝 0) := by
    simpa [Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using
      tendsto_firstReturnMonomial_extra_zero 4 2
  have h4e7 :
      Tendsto
        (fun offset : ℕ =>
          (firstReturnCountAtDepth
              (offset + 4) : ℝ) *
            renewalAreaContraction ^ (offset + 7))
        atTop (𝓝 0) := by
    simpa [Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using
      tendsto_firstReturnMonomial_extra_zero 3 3
  have h3e7 :
      Tendsto
        (fun offset : ℕ =>
          (firstReturnCountAtDepth
              (offset + 3) : ℝ) *
            renewalAreaContraction ^ (offset + 7))
        atTop (𝓝 0) := by
    simpa [Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using
      tendsto_firstReturnMonomial_extra_zero 2 4
  have h5e8 :
      Tendsto
        (fun offset : ℕ =>
          (firstReturnCountAtDepth
              (offset + 5) : ℝ) *
            renewalAreaContraction ^ (offset + 8))
        atTop (𝓝 0) := by
    simpa [Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using
      tendsto_firstReturnMonomial_extra_zero 4 3
  have h4e8 :
      Tendsto
        (fun offset : ℕ =>
          (firstReturnCountAtDepth
              (offset + 4) : ℝ) *
            renewalAreaContraction ^ (offset + 8))
        atTop (𝓝 0) := by
    simpa [Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using
      tendsto_firstReturnMonomial_extra_zero 3 4
  have h5e9 :
      Tendsto
        (fun offset : ℕ =>
          (firstReturnCountAtDepth
              (offset + 5) : ℝ) *
            renewalAreaContraction ^ (offset + 9))
        atTop (𝓝 0) := by
    simpa [Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using
      tendsto_firstReturnMonomial_extra_zero 4 4
  have hsecond :
      Tendsto
        (fun offset : ℕ =>
          (11 *
              (firstReturnCountAtDepth
                (offset + 5) : ℝ) -
            8 *
              (firstReturnCountAtDepth
                (offset + 4) : ℝ) +
              (firstReturnCountAtDepth
                (offset + 3) : ℝ)) *
            renewalAreaContraction ^ (offset + 7))
        atTop (𝓝 0) := by
    convert
      ((h5e7.const_mul 11).sub
        (h4e7.const_mul 8)).add h3e7 using 1 <;>
      simp only [sub_mul, add_mul, mul_assoc,
        mul_zero, sub_zero, add_zero]
  have hthird :
      Tendsto
        (fun offset : ℕ =>
          (-8 *
              (firstReturnCountAtDepth
                (offset + 5) : ℝ) +
              (firstReturnCountAtDepth
                (offset + 4) : ℝ)) *
            renewalAreaContraction ^ (offset + 8))
        atTop (𝓝 0) := by
    convert
      (h5e8.const_mul (-8)).add h4e8 using 1 <;>
      simp only [add_mul, mul_assoc, mul_zero,
        add_zero]
  unfold renewalTail
  convert
    (((h6.neg.add hsecond).add hthird).add h5e9) using 1 <;>
    simp only [neg_mul, add_mul, mul_assoc,
      neg_zero, add_zero]

/--
The graph-defined renewal partial sums converge to one at the Hat area
contraction.  This is the unconditional analytic half of the renewal
identity.
-/
theorem tendsto_renewalPartialSum_shifted_one :
    Tendsto
      (fun offset : ℕ =>
        renewalPartialSum (offset + 5)
          renewalAreaContraction)
      atTop (𝓝 1) := by
  have hquotient :
      Tendsto
        (fun offset : ℕ =>
          renewalTail offset renewalAreaContraction /
            renewalDenominator renewalAreaContraction)
        atTop (𝓝 0) := by
    simpa using
      tendsto_renewalTail_zero.div_const
        (renewalDenominator renewalAreaContraction)
  have hdifference :
      Tendsto
        (fun offset : ℕ =>
          renewalPartialSum (offset + 5)
              renewalAreaContraction - 1)
        atTop (𝓝 0) := by
    apply hquotient.congr'
    filter_upwards [] with offset
    exact (renewalPartialSum_sub_one offset).symm
  have hadd := hdifference.add_const 1
  simpa only [sub_add_cancel, zero_add] using hadd

/-- The same convergence statement with the natural, unshifted cutoff. -/
theorem tendsto_renewalPartialSum_one :
    Tendsto
      (fun cutoff : ℕ =>
        renewalPartialSum cutoff
          renewalAreaContraction)
      atTop (𝓝 1) := by
  exact
    (tendsto_add_atTop_iff_nat 5).1
      tendsto_renewalPartialSum_shifted_one

/--
The complete first-return area series has sum exactly one.
-/
theorem hasSum_firstReturn_area_eq_one :
    HasSum
      (fun index : ℕ =>
        (firstReturnCountAtDepth (index + 1) : ℝ) *
          renewalAreaContraction ^ (index + 1))
      1 := by
  apply
    (hasSum_iff_tendsto_nat_of_nonneg
      (fun index => by
        exact mul_nonneg
          (by
            exact_mod_cast
              (firstReturnCountAtDepth_nonneg
                (index + 1)))
          (pow_nonneg (sq_nonneg _) _))
      1).2
  simpa only [renewalPartialSum] using
    tendsto_renewalPartialSum_one

/-- Exact infinite renewal identity in `tsum` form. -/
theorem tsum_firstReturn_area_eq_one :
    (∑' index : ℕ,
      (firstReturnCountAtDepth (index + 1) : ℝ) *
        renewalAreaContraction ^ (index + 1)) = 1 :=
  hasSum_firstReturn_area_eq_one.tsum_eq

end

end CAPFWindowRenewalTailDecay
end HatHull
end EEPRH
