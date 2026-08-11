import EEPRH.AnalyticEEP.NativeFormalEulerCompletion
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Native analytic evaluation of the all-prime Euler object

`NativeFormalEulerCompletion` constructs the exact all-prime Euler object
before evaluation.  This file gives its first unconditional analytic
evaluation, at a positive integral exponent `k ≥ 2`.

The analytic carrier remains the quadratic Hat carrier `Hat.Coeff ℝ`.  The
Euler value occupies its scalar line, while multiplication is still the
fixed-carrier Hat `Fold`.  We prove:

* absolute summability of the native inverse-power arithmetic;
* convergence of every one-prime geometric factor;
* convergence of finite products over all primes below a cutoff;
* equality of the all-prime product with the intrinsic Dirichlet sum;
* convergence of the corresponding Hat-carrier cells; and
* strict positivity and nonvanishing of the completed value.

No complex coordinates, classical zeta or Gamma function, Xi function,
analytic continuation, functional equation, or spectral determinant occurs
in this module.  The theorem is deliberately restricted to the honest
half-plane represented here by integral exponents `k ≥ 2`.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeAnalyticEuler

open scoped BigOperators Topology QuadraticAlgebra
open Filter
open NativeEuler

noncomputable section

/-- The Archimedean quadratic Hat carrier used for analytic evaluation. -/
abbrev AnalyticCarrier :=
  Hat.Coeff ℝ

/-- Fixed-carrier Hat multiplication at the Archimedean place. -/
def analyticFold
    (left right : AnalyticCarrier) :
    AnalyticCarrier :=
  left * right

/-- The real scalar line inside the Archimedean Hat carrier. -/
def analyticScalar (value : ℝ) : AnalyticCarrier :=
  Hat.mk value 0

@[simp]
theorem analyticScalar_zero :
    analyticScalar 0 = 0 := by
  ext <;> simp [analyticScalar]

@[simp]
theorem analyticScalar_one :
    analyticScalar 1 = 1 := by
  ext <;> simp [analyticScalar]

@[simp]
theorem analyticScalar_add
    (left right : ℝ) :
    analyticScalar (left + right) =
      analyticScalar left + analyticScalar right := by
  ext <;> simp [analyticScalar]

@[simp]
theorem analyticScalar_mul
    (left right : ℝ) :
    analyticScalar (left * right) =
      analyticFold
        (analyticScalar left)
        (analyticScalar right) := by
  rw [analyticFold, analyticScalar, analyticScalar, analyticScalar,
    Hat.mk_mul_mk]
  simp

/-- The scalar-line embedding as a ring homomorphism. -/
def analyticScalarHom : ℝ →+* AnalyticCarrier where
  toFun := analyticScalar
  map_zero' := analyticScalar_zero
  map_one' := analyticScalar_one
  map_add' := analyticScalar_add
  map_mul' := by
    intro left right
    rw [analyticScalar_mul]
    rfl

@[simp]
theorem analyticScalarHom_apply
    (value : ℝ) :
    analyticScalarHom value = analyticScalar value :=
  rfl

/--
The completely multiplicative inverse-power arithmetic at positive integral
exponent `k`.  Its value at zero is zero, exactly as required by an Euler
product over positive integers.
-/
def inversePowerHom (k : ℕ+) : ℕ →*₀ ℝ :=
  invMonoidWithZeroHom.comp
    ((powMonoidWithZeroHom k.2.ne').comp
      (Nat.castRingHom ℝ).toMonoidWithZeroHom)

@[simp]
theorem inversePowerHom_apply
    (k : ℕ+)
    (value : ℕ) :
    inversePowerHom k value =
      ((value : ℝ) ^ k.1)⁻¹ := by
  rfl

/-- The inverse-power arithmetic is nonnegative at every natural number. -/
theorem inversePowerHom_nonneg
    (k : ℕ+)
    (value : ℕ) :
    0 ≤ inversePowerHom k value := by
  simp [inversePowerHom_apply]

/--
At every exponent `k ≥ 2`, the native inverse-power arithmetic is absolutely
summable.  This is the elementary `p`-series convergence boundary.
-/
theorem inversePowerHom_summable
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    Summable (inversePowerHom k) := by
  refine
    (Real.summable_nat_pow_inv.mpr
      (by omega : 1 < k.1)).congr ?_
  intro value
  rfl

/-- Absolute summability in the form consumed by the Euler-product theorem. -/
theorem inversePowerHom_norm_summable
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    Summable (fun value : ℕ => ‖inversePowerHom k value‖) := by
  exact (inversePowerHom_summable k hk).norm

/-- One real Euler factor attached to one native prime cell. -/
def realEulerFactor
    (prime : PrimeIndex)
    (k : ℕ+) : ℝ :=
  (1 - inversePowerHom k prime.1)⁻¹

/-- The same factor as a cell in the quadratic Hat carrier. -/
def analyticEulerFactor
    (prime : PrimeIndex)
    (k : ℕ+) : AnalyticCarrier :=
  analyticScalar (realEulerFactor prime k)

/--
Every local factor is exactly the convergent geometric sum of the evaluations
of its formal coefficient-one prime-power cells.
-/
theorem realEulerFactor_eq_tsum_primePowers
    (prime : PrimeIndex)
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    realEulerFactor prime k =
      ∑' exponent : ℕ,
        inversePowerHom k (prime.1 ^ exponent) := by
  have hsum :=
    inversePowerHom_norm_summable k hk
  exact
    EulerProduct.one_sub_inv_eq_geometric_of_summable_norm
      prime.2 hsum

/--
The one-prime analytic factor therefore evaluates the coefficient-one formal
factor from `NativeFormalEulerCompletion`.
-/
theorem analyticEulerFactor_eq_scalar_tsum_primePowers
    (prime : PrimeIndex)
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    analyticEulerFactor prime k =
      analyticScalar
        (∑' exponent : ℕ,
          inversePowerHom k (prime.1 ^ exponent)) := by
  rw [analyticEulerFactor, realEulerFactor_eq_tsum_primePowers prime k hk]

/-- A finite product of native prime cells, using only the Hat Fold. -/
def analyticFiniteEulerProduct
    (primes : Finset PrimeIndex)
    (k : ℕ+) : AnalyticCarrier :=
  ∏ prime ∈ primes, analyticEulerFactor prime k

@[simp]
theorem analyticFiniteEulerProduct_empty
    (k : ℕ+) :
    analyticFiniteEulerProduct ∅ k = 1 := by
  simp [analyticFiniteEulerProduct]

/-- Adjoining a prime is one more fixed-carrier Hat Fold. -/
theorem analyticFiniteEulerProduct_insert
    {primes : Finset PrimeIndex}
    {prime : PrimeIndex}
    (hprime : prime ∉ primes)
    (k : ℕ+) :
    analyticFiniteEulerProduct (insert prime primes) k =
      analyticFold
        (analyticEulerFactor prime k)
        (analyticFiniteEulerProduct primes k) := by
  simp [analyticFiniteEulerProduct, analyticFold, hprime]

/--
Cutoff product over all native prime cells below `cutoff`, written on the real
scalar line before insertion into the Hat carrier.
-/
def realFiniteEulerProductBelow
    (cutoff : ℕ)
    (k : ℕ+) : ℝ :=
  ∏ prime ∈ cutoff.primesBelow,
    (1 - inversePowerHom k prime)⁻¹

/-- The same cutoff product in the quadratic Hat carrier. -/
def analyticFiniteEulerProductBelow
    (cutoff : ℕ)
    (k : ℕ+) : AnalyticCarrier :=
  analyticScalar (realFiniteEulerProductBelow cutoff k)

/--
The cutoff carrier is not merely a scalar inserted after evaluation: it is
exactly the finite fixed-carrier Hat product of the embedded local factors.
-/
theorem analyticFiniteEulerProductBelow_eq_foldProduct
    (cutoff : ℕ)
    (k : ℕ+) :
    analyticFiniteEulerProductBelow cutoff k =
      ∏ prime ∈ cutoff.primesBelow,
        analyticScalar
          ((1 - inversePowerHom k prime)⁻¹) := by
  change
    analyticScalar
        (∏ prime ∈ cutoff.primesBelow,
          (1 - inversePowerHom k prime)⁻¹) =
      _
  exact map_prod analyticScalarHom
    (fun prime => (1 - inversePowerHom k prime)⁻¹)
    cutoff.primesBelow

/-- The convergent intrinsic Dirichlet evaluation of the all-prime object. -/
def realAllPrimeEulerValue
    (k : ℕ+) : ℝ :=
  ∑' value : ℕ, inversePowerHom k value

/-- The completed all-prime value in the quadratic Hat carrier. -/
def analyticAllPrimeEulerValue
    (k : ℕ+) : AnalyticCarrier :=
  analyticScalar (realAllPrimeEulerValue k)

/--
Finite products over all primes below the cutoff converge to the intrinsic
all-natural-number sum.
-/
theorem realFiniteEulerProductBelow_tendsto
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    Tendsto
      (fun cutoff : ℕ =>
        realFiniteEulerProductBelow cutoff k)
      atTop
      (𝓝 (realAllPrimeEulerValue k)) := by
  simpa [realFiniteEulerProductBelow, realAllPrimeEulerValue] using
    (EulerProduct.eulerProduct_completely_multiplicative
      (f := inversePowerHom k)
      (inversePowerHom_norm_summable k hk))

/--
Enumeration-independent form of the same convergence theorem: the family of
all native prime factors has product equal to the intrinsic Dirichlet sum.
-/
theorem realEulerFactors_hasProd
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    HasProd
      (fun prime : PrimeIndex =>
        realEulerFactor prime k)
      (realAllPrimeEulerValue k) := by
  simpa [realEulerFactor, realAllPrimeEulerValue] using
    (EulerProduct.eulerProduct_completely_multiplicative_hasProd
      (f := inversePowerHom k)
      (inversePowerHom_norm_summable k hk))

/--
Intrinsic coordinatewise convergence in the quadratic Hat carrier.  This
avoids imposing an unrelated external topology on `QuadraticAlgebra`: both
native Hat coordinates must converge.
-/
def HatCarrierTendsto
    (sequence : ℕ → AnalyticCarrier)
    (limit : AnalyticCarrier) :
    Prop :=
  Tendsto
      (fun cutoff => (sequence cutoff).re)
      atTop (𝓝 limit.re) ∧
    Tendsto
      (fun cutoff => (sequence cutoff).im)
      atTop (𝓝 limit.im)

/--
The all-prime convergence survives insertion into the fixed quadratic Hat
carrier.  No coordinate is discarded: the limit is an actual EEP/Hat cell.
-/
theorem analyticFiniteEulerProductBelow_tendsto
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    HatCarrierTendsto
      (fun cutoff : ℕ =>
        analyticFiniteEulerProductBelow cutoff k)
      (analyticAllPrimeEulerValue k) := by
  constructor
  · simpa [analyticFiniteEulerProductBelow,
      analyticAllPrimeEulerValue, analyticScalar] using
        realFiniteEulerProductBelow_tendsto k hk
  · simp [analyticFiniteEulerProductBelow,
      analyticAllPrimeEulerValue, analyticScalar]

/-- The all-prime real value contains the unit term and is at least one. -/
theorem one_le_realAllPrimeEulerValue
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    1 ≤ realAllPrimeEulerValue k := by
  have hsum := inversePowerHom_summable k hk
  calc
    1 = inversePowerHom k 1 := by simp
    _ = ∑ value ∈ ({1} : Finset ℕ),
          inversePowerHom k value := by simp
    _ ≤ ∑' value : ℕ, inversePowerHom k value :=
      hsum.sum_le_tsum _
        (fun value _ => inversePowerHom_nonneg k value)
    _ = realAllPrimeEulerValue k := rfl

/-- Hence the completed all-prime scalar is strictly positive. -/
theorem realAllPrimeEulerValue_pos
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    0 < realAllPrimeEulerValue k :=
  lt_of_lt_of_le zero_lt_one
    (one_le_realAllPrimeEulerValue k hk)

/-- The completed all-prime scalar does not vanish. -/
theorem realAllPrimeEulerValue_ne_zero
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    realAllPrimeEulerValue k ≠ 0 :=
  ne_of_gt (realAllPrimeEulerValue_pos k hk)

/-- The corresponding completed Hat cell does not vanish. -/
theorem analyticAllPrimeEulerValue_ne_zero
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    analyticAllPrimeEulerValue k ≠ 0 := by
  intro hzero
  have hre := congrArg QuadraticAlgebra.re hzero
  exact
    realAllPrimeEulerValue_ne_zero k hk
      (by simpa [analyticAllPrimeEulerValue, analyticScalar] using hre)

/-- The real coordinate of the completed EEP cell is the intrinsic sum. -/
@[simp]
theorem analyticAllPrimeEulerValue_re
    (k : ℕ+) :
    (analyticAllPrimeEulerValue k).re =
      realAllPrimeEulerValue k :=
  rfl

/-- The completed Euler value stays exactly on the native EEP scalar line. -/
@[simp]
theorem analyticAllPrimeEulerValue_im
    (k : ℕ+) :
    (analyticAllPrimeEulerValue k).im = 0 :=
  rfl

/--
Complete unconditional characterization in the proved domain `k ≥ 2`.

This theorem deliberately says only what this module establishes: the
all-prime formal Euler object has a convergent, nonzero, scalar-line EEP value
at positive integral exponents at least two.  It does not assert continuation
away from these exponents or any reflection/functional equation.
-/
theorem analyticAllPrimeEulerValue_characterization
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    (analyticAllPrimeEulerValue k).re =
        realAllPrimeEulerValue k ∧
      (analyticAllPrimeEulerValue k).im = 0 ∧
      analyticAllPrimeEulerValue k ≠ 0 :=
  ⟨analyticAllPrimeEulerValue_re k,
    analyticAllPrimeEulerValue_im k,
    analyticAllPrimeEulerValue_ne_zero k hk⟩

end
end NativeAnalyticEuler
end AnalyticEEP
end HatHull
end EEPRH
