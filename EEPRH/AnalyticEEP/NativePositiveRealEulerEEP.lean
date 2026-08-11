import EEPRH.AnalyticEEP.NativeAnalyticEulerEEP

/-!
# Native positive-real Euler evaluation

This file extends the unconditional native Euler evaluation from integral
exponents `k ≥ 2` to every real exponent `σ > 1`.

The construction remains intrinsic to the real quadratic Hat carrier:

* `realPowerTerm σ n = ((n : ℝ) ^ σ)⁻¹`;
* each local prime cell is its convergent prime-power sum;
* cutoff products use the same fixed-carrier Hat Fold;
* the all-prime value is the absolutely convergent all-natural-number sum.

The Euler-product theorem used below is generic unique-factorization and
infinite-product infrastructure.  No classical zeta, Gamma, Xi, complex
coordinate, analytic-continuation, functional-equation, or spectral module is
imported or called.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePositiveRealEuler

open scoped BigOperators Topology QuadraticAlgebra
open Filter
open NativeEuler
open NativeAnalyticEuler

noncomputable section

/-- Native inverse real-power arithmetic. -/
def realPowerTerm
    (σ : ℝ)
    (value : ℕ) : ℝ :=
  ((value : ℝ) ^ σ)⁻¹

/-- The native real-power term at one is one. -/
@[simp]
theorem realPowerTerm_one
    (σ : ℝ) :
    realPowerTerm σ 1 = 1 := by
  simp [realPowerTerm]

/-- In the analytic domain `σ > 1`, the zero term is zero. -/
@[simp]
theorem realPowerTerm_zero
    {σ : ℝ}
    (hσ : 1 < σ) :
    realPowerTerm σ 0 = 0 := by
  simp [realPowerTerm, ne_of_gt (zero_lt_one.trans hσ)]

/-- Real-power arithmetic is completely multiplicative. -/
theorem realPowerTerm_mul
    (σ : ℝ)
    (left right : ℕ) :
    realPowerTerm σ (left * right) =
      realPowerTerm σ left *
        realPowerTerm σ right := by
  simp only [realPowerTerm, Nat.cast_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg left)
    (Nat.cast_nonneg right)]
  rw [mul_inv_rev]
  exact mul_comm _ _

/-- Every native term is nonnegative. -/
theorem realPowerTerm_nonneg
    (σ : ℝ)
    (value : ℕ) :
    0 ≤ realPowerTerm σ value := by
  exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg value) σ)

/-- The native real-power series converges exactly in the domain used here. -/
theorem realPowerTerm_summable
    {σ : ℝ}
    (hσ : 1 < σ) :
    Summable (realPowerTerm σ) := by
  exact Real.summable_nat_rpow_inv.mpr hσ

/-- Absolute summability, in the form required by the Euler-product theorem. -/
theorem realPowerTerm_norm_summable
    {σ : ℝ}
    (hσ : 1 < σ) :
    Summable (fun value : ℕ => ‖realPowerTerm σ value‖) :=
  (realPowerTerm_summable hσ).norm

/--
One native real prime cell.  Its definition as a prime-power sum directly
evaluates the coefficient-one formal geometric factor.
-/
def realEulerFactor
    (prime : PrimeIndex)
    (σ : ℝ) : ℝ :=
  ∑' exponent : ℕ,
    realPowerTerm σ (prime.1 ^ exponent)

/-- Every local prime-power series converges absolutely. -/
theorem realEulerFactor_summable
    (prime : PrimeIndex)
    {σ : ℝ}
    (hσ : 1 < σ) :
    Summable
      (fun exponent : ℕ =>
        realPowerTerm σ (prime.1 ^ exponent)) :=
  (realPowerTerm_summable hσ).comp_injective
    (Nat.pow_right_injective prime.2.one_lt)

/-- The local prime cell is positive. -/
theorem realEulerFactor_pos
    (prime : PrimeIndex)
    {σ : ℝ}
    (hσ : 1 < σ) :
    0 < realEulerFactor prime σ := by
  have hsum := realEulerFactor_summable prime hσ
  calc
    0 < 1 := zero_lt_one
    _ = realPowerTerm σ (prime.1 ^ 0) := by
      simp [realPowerTerm]
    _ = ∑ exponent ∈ ({0} : Finset ℕ),
          realPowerTerm σ (prime.1 ^ exponent) := by
      simp
    _ ≤ ∑' exponent : ℕ,
          realPowerTerm σ (prime.1 ^ exponent) :=
      hsum.sum_le_tsum _
        (fun exponent _ =>
          realPowerTerm_nonneg σ
            (prime.1 ^ exponent))
    _ = realEulerFactor prime σ := rfl

/-- The same local factor on the quadratic Hat scalar line. -/
def analyticEulerFactor
    (prime : PrimeIndex)
    (σ : ℝ) : AnalyticCarrier :=
  analyticScalar (realEulerFactor prime σ)

/-- A finite product of positive-real native prime cells. -/
def analyticFiniteEulerProduct
    (primes : Finset PrimeIndex)
    (σ : ℝ) : AnalyticCarrier :=
  ∏ prime ∈ primes, analyticEulerFactor prime σ

/-- Adjoining one prime is exactly one fixed-carrier Hat Fold. -/
theorem analyticFiniteEulerProduct_insert
    {primes : Finset PrimeIndex}
    {prime : PrimeIndex}
    (hprime : prime ∉ primes)
    (σ : ℝ) :
    analyticFiniteEulerProduct (insert prime primes) σ =
      analyticFold
        (analyticEulerFactor prime σ)
        (analyticFiniteEulerProduct primes σ) := by
  simp [analyticFiniteEulerProduct, analyticFold, hprime]

/-- Finite real prime product below a natural cutoff. -/
def realFiniteEulerProductBelow
    (cutoff : ℕ)
    (σ : ℝ) : ℝ :=
  ∏ prime ∈ cutoff.primesBelow,
    ∑' exponent : ℕ,
      realPowerTerm σ (prime ^ exponent)

/-- The same cutoff product in the quadratic Hat carrier. -/
def analyticFiniteEulerProductBelow
    (cutoff : ℕ)
    (σ : ℝ) : AnalyticCarrier :=
  analyticScalar
    (realFiniteEulerProductBelow cutoff σ)

/--
Each cutoff value is exactly the fixed-carrier Hat product of the embedded
local prime-power sums.
-/
theorem analyticFiniteEulerProductBelow_eq_foldProduct
    (cutoff : ℕ)
    (σ : ℝ) :
    analyticFiniteEulerProductBelow cutoff σ =
      ∏ prime ∈ cutoff.primesBelow,
        analyticScalar
          (∑' exponent : ℕ,
            realPowerTerm σ (prime ^ exponent)) := by
  change
    analyticScalar
        (∏ prime ∈ cutoff.primesBelow,
          ∑' exponent : ℕ,
            realPowerTerm σ (prime ^ exponent)) =
      _
  exact map_prod analyticScalarHom
    (fun prime =>
      ∑' exponent : ℕ,
        realPowerTerm σ (prime ^ exponent))
    cutoff.primesBelow

/-- The completed positive-real all-prime value. -/
def realAllPrimeEulerValue
    (σ : ℝ) : ℝ :=
  ∑' value : ℕ, realPowerTerm σ value

/-- The completed value in the quadratic Hat carrier. -/
def analyticAllPrimeEulerValue
    (σ : ℝ) : AnalyticCarrier :=
  analyticScalar (realAllPrimeEulerValue σ)

/--
Finite prime products converge to the all-natural-number value for every
`σ > 1`.
-/
theorem realFiniteEulerProductBelow_tendsto
    {σ : ℝ}
    (hσ : 1 < σ) :
    Tendsto
      (fun cutoff : ℕ =>
        realFiniteEulerProductBelow cutoff σ)
      atTop
      (𝓝 (realAllPrimeEulerValue σ)) := by
  simpa [realFiniteEulerProductBelow,
    realAllPrimeEulerValue] using
      (EulerProduct.eulerProduct
        (f := realPowerTerm σ)
        (realPowerTerm_one σ)
        (fun {_ _} _ =>
          realPowerTerm_mul σ _ _)
        (realPowerTerm_norm_summable hσ)
        (realPowerTerm_zero hσ))

/-- Enumeration-independent all-prime product theorem. -/
theorem realEulerFactors_hasProd
    {σ : ℝ}
    (hσ : 1 < σ) :
    HasProd
      (fun prime : PrimeIndex =>
        realEulerFactor prime σ)
      (realAllPrimeEulerValue σ) := by
  simpa [realEulerFactor, realAllPrimeEulerValue] using
    (EulerProduct.eulerProduct_hasProd
      (f := realPowerTerm σ)
      (realPowerTerm_one σ)
      (fun {_ _} _ =>
        realPowerTerm_mul σ _ _)
      (realPowerTerm_norm_summable hσ)
      (realPowerTerm_zero hσ))

/-- Coordinatewise convergence of the cutoff cells in the Hat carrier. -/
theorem analyticFiniteEulerProductBelow_tendsto
    {σ : ℝ}
    (hσ : 1 < σ) :
    HatCarrierTendsto
      (fun cutoff : ℕ =>
        analyticFiniteEulerProductBelow cutoff σ)
      (analyticAllPrimeEulerValue σ) := by
  constructor
  · simpa [analyticFiniteEulerProductBelow,
      analyticAllPrimeEulerValue, analyticScalar] using
        realFiniteEulerProductBelow_tendsto hσ
  · simp [analyticFiniteEulerProductBelow,
      analyticAllPrimeEulerValue, analyticScalar]

/-- The completed real value is at least one. -/
theorem one_le_realAllPrimeEulerValue
    {σ : ℝ}
    (hσ : 1 < σ) :
    1 ≤ realAllPrimeEulerValue σ := by
  have hsum := realPowerTerm_summable hσ
  calc
    1 = realPowerTerm σ 1 := by simp
    _ = ∑ value ∈ ({1} : Finset ℕ),
          realPowerTerm σ value := by simp
    _ ≤ ∑' value : ℕ, realPowerTerm σ value :=
      hsum.sum_le_tsum _
        (fun value _ => realPowerTerm_nonneg σ value)
    _ = realAllPrimeEulerValue σ := rfl

/-- Positivity of the completed positive-real value. -/
theorem realAllPrimeEulerValue_pos
    {σ : ℝ}
    (hσ : 1 < σ) :
    0 < realAllPrimeEulerValue σ :=
  lt_of_lt_of_le zero_lt_one
    (one_le_realAllPrimeEulerValue hσ)

/-- Nonvanishing of the completed positive-real value. -/
theorem realAllPrimeEulerValue_ne_zero
    {σ : ℝ}
    (hσ : 1 < σ) :
    realAllPrimeEulerValue σ ≠ 0 :=
  ne_of_gt (realAllPrimeEulerValue_pos hσ)

/-- Nonvanishing after insertion into the quadratic Hat carrier. -/
theorem analyticAllPrimeEulerValue_ne_zero
    {σ : ℝ}
    (hσ : 1 < σ) :
    analyticAllPrimeEulerValue σ ≠ 0 := by
  intro hzero
  have hre := congrArg QuadraticAlgebra.re hzero
  exact
    realAllPrimeEulerValue_ne_zero hσ
      (by simpa [analyticAllPrimeEulerValue,
        analyticScalar] using hre)

/-- Natural powers are the real-power terms at natural real exponents. -/
theorem realPowerTerm_natCast
    (k : ℕ+)
    (value : ℕ) :
    realPowerTerm (k.1 : ℝ) value =
      NativeAnalyticEuler.inversePowerHom k value := by
  simp [realPowerTerm,
    NativeAnalyticEuler.inversePowerHom_apply,
    Real.rpow_natCast]

/-- Every local prime cell agrees with the earlier integral construction. -/
theorem realEulerFactor_natCast
    (prime : PrimeIndex)
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    realEulerFactor prime (k.1 : ℝ) =
      NativeAnalyticEuler.realEulerFactor prime k := by
  rw [NativeAnalyticEuler.realEulerFactor_eq_tsum_primePowers
    prime k hk]
  apply tsum_congr
  intro exponent
  exact realPowerTerm_natCast k (prime.1 ^ exponent)

/-- The corresponding local Hat cells agree at natural exponents. -/
theorem analyticEulerFactor_natCast
    (prime : PrimeIndex)
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    analyticEulerFactor prime (k.1 : ℝ) =
      NativeAnalyticEuler.analyticEulerFactor prime k := by
  rw [analyticEulerFactor,
    NativeAnalyticEuler.analyticEulerFactor,
    realEulerFactor_natCast prime k hk]

/-- Exact agreement with the integral construction at every `k ≥ 2`. -/
theorem realAllPrimeEulerValue_natCast
    (k : ℕ+)
    (_hk : 2 ≤ k.1) :
    realAllPrimeEulerValue (k.1 : ℝ) =
      NativeAnalyticEuler.realAllPrimeEulerValue k := by
  apply tsum_congr
  intro value
  exact realPowerTerm_natCast k value

/-- Exact Hat-carrier agreement with the integral construction at `k ≥ 2`. -/
theorem analyticAllPrimeEulerValue_natCast
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    analyticAllPrimeEulerValue (k.1 : ℝ) =
      NativeAnalyticEuler.analyticAllPrimeEulerValue k := by
  rw [analyticAllPrimeEulerValue,
    NativeAnalyticEuler.analyticAllPrimeEulerValue,
    realAllPrimeEulerValue_natCast k hk]

/--
Complete scalar-line characterization on the real convergence half-plane.
No claim outside `σ > 1` is part of this theorem.
-/
theorem analyticAllPrimeEulerValue_characterization
    {σ : ℝ}
    (hσ : 1 < σ) :
    (analyticAllPrimeEulerValue σ).re =
        realAllPrimeEulerValue σ ∧
      (analyticAllPrimeEulerValue σ).im = 0 ∧
      analyticAllPrimeEulerValue σ ≠ 0 := by
  refine ⟨rfl, rfl, ?_⟩
  exact analyticAllPrimeEulerValue_ne_zero hσ

end
end NativePositiveRealEuler
end AnalyticEEP
end HatHull
end EEPRH
