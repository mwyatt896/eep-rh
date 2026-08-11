import EEPRH.HatHull.CAPFWindowFirstPassageCodeInjectivity
import EEPRH.HatHull.CAPFWindowFirstReturnSeparationExact

/-!
# Uniform Minkowski bounds for a first-passage code collision

This file supplies the analytic half of the finite carry argument.  The
published CAP occurrence digits are small in the two real embeddings:

* both expanding channels have absolute value strictly below `21`; and
* both contracting channels have absolute value strictly below `2`.

Consequently, along a pair of equal-depth first-passage words whose final
integral codes agree, every intermediate difference has expanding coordinate
at most `28` and contracting coordinate at most `7`.  Its integral
Minkowski energy is therefore at most `833`.

The complementary module `CAPFWindowCollisionCarryCertificate` checks the
finite transition graph cut out by that integral energy bound.  Neither file
uses a sampled Euclidean window or a depth cutoff.
-/

namespace EEPRH.HatHull.CAPFWindowCollisionCarryBounds

open CAPReturnFourierModule
open CAPSourceDisplacementTable
open CAPMinkowskiTorus
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPWindowFiniteCoding
open CAPWindowFiniteCoefficientCoding
open CAPFWindowFirstReturn
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Exact finite digit bounds -/

/-- Integer endpoint certificate for the sharp contracting-digit bound. -/
def ContractingEndpointBound (frequency : HatFrequency) : Prop :=
  -16 < 8 * frequency.1 + 3 * frequency.2 ∧
    8 * frequency.1 + 3 * frequency.2 < 16 ∧
    -10 < 5 * frequency.1 + 2 * frequency.2 ∧
    5 * frequency.1 + 2 * frequency.2 < 10

/-- All integer-only facts required from the finite oriented occurrence
table, bundled so the table is normalized once. -/
def EdgeDigitIntegerFacts (edge : CAPWindowEdge) : Prop :=
  integralMinkowskiForm
      (capRealFrequency
        (edgeCoefficientTranslation edge)) ≤ 423 ∧
    integralMinkowskiForm
      (capXiFrequency
        (edgeCoefficientTranslation edge)) ≤ 423 ∧
    ContractingEndpointBound
      (capRealFrequency
        (edgeCoefficientTranslation edge)) ∧
    ContractingEndpointBound
      (capXiFrequency
        (edgeCoefficientTranslation edge))

/-- Exact finite certificate over all 132 oriented occurrence digits.  Once
the dependent edge is split into its finite coordinates, each goal is a
closed integer proposition and kernel reduction closes it directly. -/
theorem edge_digit_integer_facts
    (edge : CAPWindowEdge) :
    EdgeDigitIntegerFacts edge := by
  rcases edge with ⟨⟨parent, orientation⟩, slot⟩
  cases parent <;>
    fin_cases orientation <;>
    fin_cases slot <;>
    simp only [EdgeDigitIntegerFacts,
      ContractingEndpointBound] <;>
    native_decide

/-- Every occurrence digit has integral Minkowski energy at most `423` in
its real-frequency channel. -/
theorem edge_realFrequency_integralMinkowskiForm_le
    (edge : CAPWindowEdge) :
    integralMinkowskiForm
        (capRealFrequency
          (edgeCoefficientTranslation edge)) ≤ 423 :=
  (edge_digit_integer_facts edge).1

/-- The same finite energy bound holds in the `xi`-frequency channel. -/
theorem edge_xiFrequency_integralMinkowskiForm_le
    (edge : CAPWindowEdge) :
    integralMinkowskiForm
        (capXiFrequency
          (edgeCoefficientTranslation edge)) ≤ 423 :=
  (edge_digit_integer_facts edge).2.1

/-- Expanding coordinate of either channel of one digit is below `21`. -/
theorem abs_expandingCoordinate_edge_channel_lt
    (edge : CAPWindowEdge)
    (channel :
      CAPCoeff → HatFrequency) :
    (channel =
        (fun coefficient => capRealFrequency coefficient) ∨
      channel =
        (fun coefficient => capXiFrequency coefficient)) →
    |expandingCoordinate
        (channel (edgeCoefficientTranslation edge))| < 21 := by
  intro channel_cases
  rcases channel_cases with rfl | rfl
  · have henergy :
        minkowskiEnergy
            (capRealFrequency
              (edgeCoefficientTranslation edge)) ≤ 423 := by
      rw [minkowskiEnergy_eq_integralMinkowskiForm]
      exact_mod_cast
        edge_realFrequency_integralMinkowskiForm_le edge
    have hsquare :
        expandingCoordinate
              (capRealFrequency
                (edgeCoefficientTranslation edge)) ^ 2 ≤ 423 := by
      exact
        (le_add_of_nonneg_right
          (sq_nonneg
            (contractingCoordinate
              (capRealFrequency
                (edgeCoefficientTranslation edge))))).trans
          henergy
    rw [abs_lt]
    constructor <;> nlinarith
  · have henergy :
        minkowskiEnergy
            (capXiFrequency
              (edgeCoefficientTranslation edge)) ≤ 423 := by
      rw [minkowskiEnergy_eq_integralMinkowskiForm]
      exact_mod_cast
        edge_xiFrequency_integralMinkowskiForm_le edge
    have hsquare :
        expandingCoordinate
              (capXiFrequency
                (edgeCoefficientTranslation edge)) ^ 2 ≤ 423 := by
      exact
        (le_add_of_nonneg_right
          (sq_nonneg
            (contractingCoordinate
              (capXiFrequency
                (edgeCoefficientTranslation edge))))).trans
          henergy
    rw [abs_lt]
    constructor <;> nlinarith

theorem abs_expandingCoordinate_edge_real_lt
    (edge : CAPWindowEdge) :
    |expandingCoordinate
        (capRealFrequency
          (edgeCoefficientTranslation edge))| < 21 :=
  abs_expandingCoordinate_edge_channel_lt edge
    (fun coefficient => capRealFrequency coefficient)
    (Or.inl rfl)

theorem abs_expandingCoordinate_edge_xi_lt
    (edge : CAPWindowEdge) :
    |expandingCoordinate
        (capXiFrequency
          (edgeCoefficientTranslation edge))| < 21 :=
  abs_expandingCoordinate_edge_channel_lt edge
    (fun coefficient => capXiFrequency coefficient)
    (Or.inr rfl)

/-!
The contracting bound is much sharper than what follows from the symmetric
energy estimate.  To avoid asking the real-arithmetic tactic to solve the
same irrational inequality 264 times, the finite table checks the two
rational endpoints `3/8` and `2/5`.  One generic convexity argument then
transfers that exact integer certificate to `etaConjReal`.
-/

theorem edge_realFrequency_contractingEndpointBound
    (edge : CAPWindowEdge) :
    ContractingEndpointBound
      (capRealFrequency
        (edgeCoefficientTranslation edge)) :=
  (edge_digit_integer_facts edge).2.2.1

theorem edge_xiFrequency_contractingEndpointBound
    (edge : CAPWindowEdge) :
    ContractingEndpointBound
      (capXiFrequency
        (edgeCoefficientTranslation edge)) :=
  (edge_digit_integer_facts edge).2.2.2

/-- Rational lower endpoint used to enclose the contracting Hat root. -/
theorem three_eighths_lt_etaConjReal :
    (3 : ℝ) / 8 < etaConjReal := by
  have hsqrtSq : (Real.sqrt 5) ^ 2 = (5 : ℝ) := by
    norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 5 :=
    Real.sqrt_nonneg 5
  rw [etaConjReal]
  nlinarith

/-- Rational upper endpoint used to enclose the contracting Hat root. -/
theorem etaConjReal_lt_two_fifths :
    etaConjReal < (2 : ℝ) / 5 := by
  have hsqrtSq : (Real.sqrt 5) ^ 2 = (5 : ℝ) := by
    norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 5 :=
    Real.sqrt_nonneg 5
  rw [etaConjReal]
  nlinarith

theorem abs_contractingCoordinate_lt_two_of_endpointBound
    (frequency : HatFrequency)
    (endpoint : ContractingEndpointBound frequency) :
    |contractingCoordinate frequency| < 2 := by
  rcases frequency with ⟨a, b⟩
  simp only [ContractingEndpointBound] at endpoint
  rcases endpoint with
    ⟨lowerThreeEighths, upperThreeEighths,
      lowerTwoFifths, upperTwoFifths⟩
  have lowerThreeEighthsReal :
      (-2 : ℝ) <
        (a : ℝ) + (b : ℝ) * ((3 : ℝ) / 8) := by
    have castBound :
        (-16 : ℝ) < 8 * (a : ℝ) + 3 * (b : ℝ) := by
      exact_mod_cast lowerThreeEighths
    nlinarith
  have upperThreeEighthsReal :
      (a : ℝ) + (b : ℝ) * ((3 : ℝ) / 8) <
        (2 : ℝ) := by
    have castBound :
        8 * (a : ℝ) + 3 * (b : ℝ) < 16 := by
      exact_mod_cast upperThreeEighths
    nlinarith
  have lowerTwoFifthsReal :
      (-2 : ℝ) <
        (a : ℝ) + (b : ℝ) * ((2 : ℝ) / 5) := by
    have castBound :
        (-10 : ℝ) < 5 * (a : ℝ) + 2 * (b : ℝ) := by
      exact_mod_cast lowerTwoFifths
    nlinarith
  have upperTwoFifthsReal :
      (a : ℝ) + (b : ℝ) * ((2 : ℝ) / 5) <
        (2 : ℝ) := by
    have castBound :
        5 * (a : ℝ) + 2 * (b : ℝ) < 10 := by
      exact_mod_cast upperTwoFifths
    nlinarith
  rw [abs_lt]
  constructor
  · by_cases b_nonnegative : 0 ≤ b
    · have b_nonnegative_real : (0 : ℝ) ≤ (b : ℝ) := by
        exact_mod_cast b_nonnegative
      unfold contractingCoordinate
      nlinarith [three_eighths_lt_etaConjReal]
    · have b_nonpositive_real : (b : ℝ) ≤ 0 := by
        exact_mod_cast (le_of_not_ge b_nonnegative)
      unfold contractingCoordinate
      nlinarith [etaConjReal_lt_two_fifths]
  · by_cases b_nonnegative : 0 ≤ b
    · have b_nonnegative_real : (0 : ℝ) ≤ (b : ℝ) := by
        exact_mod_cast b_nonnegative
      unfold contractingCoordinate
      nlinarith [etaConjReal_lt_two_fifths]
    · have b_nonpositive_real : (b : ℝ) ≤ 0 := by
        exact_mod_cast (le_of_not_ge b_nonnegative)
      unfold contractingCoordinate
      nlinarith [three_eighths_lt_etaConjReal]

theorem abs_contractingCoordinate_edge_real_lt
    (edge : CAPWindowEdge) :
    |contractingCoordinate
        (capRealFrequency
          (edgeCoefficientTranslation edge))| < 2 :=
  abs_contractingCoordinate_lt_two_of_endpointBound _
    (edge_realFrequency_contractingEndpointBound edge)

theorem abs_contractingCoordinate_edge_xi_lt
    (edge : CAPWindowEdge) :
    |contractingCoordinate
        (capXiFrequency
          (edgeCoefficientTranslation edge))| < 2 :=
  abs_contractingCoordinate_lt_two_of_endpointBound _
    (edge_xiFrequency_contractingEndpointBound edge)

end

end EEPRH.HatHull.CAPFWindowCollisionCarryBounds
