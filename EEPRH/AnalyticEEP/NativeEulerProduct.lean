import EEPRH.HatHull.PadicHierarchyArithmetic
import Mathlib.Data.PNat.Notation
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Native finite Euler cells in the quadratic Hat carrier

This file constructs the finite arithmetic part of an Euler product without
using complex coordinates, `Gamma`, zeta, or a spectral approximation.

There are two exact carriers:

* `IntegralCarrier = O_H ⊗ ℤ_[3]` is the completed quadratic 3-adic Hat
  integer carrier.  Natural numbers, prime cells, prime powers, and the
  numerator/denominator of every finite Euler product live here.  Its
  reduction to every finite precision is serialized by the canonical legal
  `H → H → H` hierarchy addresses from
  `HatHull/PadicHierarchyArithmetic.lean`.
* `LocalizedCarrier = O_H ⊗ ℚ_[3]` is the scalar localization required by
  Euler denominators.  We prove the integral carrier embeds injectively, prove
  every denominator used below is nonzero, and define each inverse factor
  explicitly on the scalar line.  No field structure on the whole quadratic
  carrier is assumed.

The positive-integer exponent used here is an *internal finite arithmetic
parameter*.  This module does not define analytic continuation or make a
claim about the Riemann hypothesis.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEuler

open scoped QuadraticAlgebra
noncomputable section

/-- The completed quadratic Hat integer carrier at the hierarchy prime `3`. -/
abbrev IntegralCarrier :=
  Hat.Coeff ℤ_[3]

/--
The localized quadratic Hat carrier.  Localization is needed because an
Euler denominator such as `p^s - 1` need not be a unit of `ℤ_[3]`.
-/
abbrev LocalizedCarrier :=
  Hat.Coeff ℚ_[3]

/-- Native fixed-carrier multiplication on integral Hat cells. -/
def integralFold (left right : IntegralCarrier) : IntegralCarrier :=
  left * right

/-- Native fixed-carrier multiplication on localized Hat cells. -/
def localizedFold
    (left right : LocalizedCarrier) : LocalizedCarrier :=
  left * right

/-- The scalar line inside the integral quadratic Hat carrier. -/
def integralScalar (value : ℤ_[3]) : IntegralCarrier :=
  Hat.mk value 0

/-- The scalar line inside the localized quadratic Hat carrier. -/
def localizedScalar (value : ℚ_[3]) : LocalizedCarrier :=
  Hat.mk value 0

@[simp]
theorem integralScalar_mul
    (left right : ℤ_[3]) :
    integralScalar left * integralScalar right =
      integralScalar (left * right) := by
  rw [integralScalar, integralScalar, integralScalar,
    Hat.mk_mul_mk]
  simp

@[simp]
theorem localizedScalar_mul
    (left right : ℚ_[3]) :
    localizedScalar left * localizedScalar right =
      localizedScalar (left * right) := by
  rw [localizedScalar, localizedScalar, localizedScalar,
    Hat.mk_mul_mk]
  simp

@[simp]
theorem integralScalar_add
    (left right : ℤ_[3]) :
    integralScalar left + integralScalar right =
      integralScalar (left + right) := by
  ext <;> simp [integralScalar]

@[simp]
theorem localizedScalar_add
    (left right : ℚ_[3]) :
    localizedScalar left + localizedScalar right =
      localizedScalar (left + right) := by
  ext <;> simp [localizedScalar]

/-- Natural numbers as internal cells of the completed Hat integer carrier. -/
def naturalCell (value : ℕ) : IntegralCarrier :=
  integralScalar value

@[simp]
theorem naturalCell_zero :
    naturalCell 0 = 0 := by
  ext <;> simp [naturalCell, integralScalar]

@[simp]
theorem naturalCell_one :
    naturalCell 1 = 1 := by
  ext <;> simp [naturalCell, integralScalar]

@[simp]
theorem naturalCell_add
    (left right : ℕ) :
    naturalCell (left + right) =
      naturalCell left + naturalCell right := by
  ext <;> simp [naturalCell, integralScalar]

@[simp]
theorem naturalCell_mul
    (left right : ℕ) :
    naturalCell (left * right) =
      integralFold (naturalCell left) (naturalCell right) := by
  simp [naturalCell, integralFold]

/-- A prime together with its proof, used as the index of one Euler cell. -/
abbrev PrimeIndex :=
  Nat.Primes

/-- A prime as an internal quadratic Hat integer cell. -/
def primeCell (prime : PrimeIndex) : IntegralCarrier :=
  naturalCell prime.1

/--
Prime powers are generated recursively by the same fixed-carrier Fold used
for all other integral Hat multiplication.
-/
def primePowerCell
    (prime : PrimeIndex) : ℕ → IntegralCarrier
  | 0 => 1
  | exponent + 1 =>
      integralFold (primePowerCell prime exponent) (primeCell prime)

@[simp]
theorem primePowerCell_zero
    (prime : PrimeIndex) :
    primePowerCell prime 0 = 1 :=
  rfl

@[simp]
theorem primePowerCell_succ
    (prime : PrimeIndex)
    (exponent : ℕ) :
    primePowerCell prime (exponent + 1) =
      integralFold
        (primePowerCell prime exponent)
        (primeCell prime) :=
  rfl

/-- The recursive native Fold power agrees with ordinary natural exponentiation. -/
theorem primePowerCell_eq_naturalCell_pow
    (prime : PrimeIndex)
    (exponent : ℕ) :
    primePowerCell prime exponent =
      naturalCell (prime.1 ^ exponent) := by
  induction exponent with
  | zero => simp
  | succ exponent ih =>
      rw [primePowerCell_succ, ih]
      simp [primeCell, Nat.pow_succ]

/--
Reduce a completed integral Hat cell to every finite quadratic 3-adic
precision.  The resulting inverse-limit state is projectively compatible by
the published `toZModPow` compatibility theorem.
-/
def integralState
    (value : IntegralCarrier) :
    Hat.PadicState 3 where
  residue depth :=
    Hat.coeffMap (PadicInt.toZModPow (depth + 1)) value
  compatible := by
    intro inner outer hio
    apply QuadraticAlgebra.ext
    · change
        Hat.scalarReduce 3 hio
            (PadicInt.toZModPow (outer + 1) value.re) =
          PadicInt.toZModPow (inner + 1) value.re
      exact
        congrFun
          (congrArg DFunLike.coe
            (PadicInt.zmod_cast_comp_toZModPow
              (inner + 1) (outer + 1)
              (Nat.add_le_add_right hio 1)))
          value.re
    · change
        Hat.scalarReduce 3 hio
            (PadicInt.toZModPow (outer + 1) value.im) =
          PadicInt.toZModPow (inner + 1) value.im
      exact
        congrFun
          (congrArg DFunLike.coe
            (PadicInt.zmod_cast_comp_toZModPow
              (inner + 1) (outer + 1)
              (Nat.add_le_add_right hio 1)))
          value.im

@[simp]
theorem integralState_add
    (left right : IntegralCarrier) :
    integralState (left + right) =
      Hat.PadicState.add
        (integralState left) (integralState right) := by
  apply Hat.PadicState.ext
  funext depth
  exact map_add _ left right

@[simp]
theorem integralState_mul
    (left right : IntegralCarrier) :
    integralState (left * right) =
      Hat.PadicState.mul
        (integralState left) (integralState right) := by
  apply Hat.PadicState.ext
  funext depth
  exact map_mul _ left right

@[simp]
theorem integralState_neg
    (value : IntegralCarrier) :
    integralState (-value) =
      Hat.PadicState.neg (integralState value) := by
  apply Hat.PadicState.ext
  funext depth
  exact map_neg _ value

/-- Canonical legal Hat hierarchy branch serializing one integral cell. -/
def integralBranch
    (value : IntegralCarrier) :
    padicHierarchySystem.Branch :=
  padicStateToHierarchyBranch (integralState value)

/-- Integral Fold is exactly the branch-level canonical Hat Fold. -/
theorem integralBranch_fold
    (left right : IntegralCarrier) :
    integralBranch (integralFold left right) =
      hierarchyPadicArithmetic.foldBranch
        (integralBranch left)
        (integralBranch right) := by
  unfold integralBranch integralFold
  rw [integralState_mul]
  exact padicStateToHierarchyBranch_mul _ _

/--
Every successor prime power is one additional legal hierarchy Fold, on the
same branch carrier and without changing type.
-/
theorem integralBranch_primePower_succ
    (prime : PrimeIndex)
    (exponent : ℕ) :
    integralBranch (primePowerCell prime (exponent + 1)) =
      hierarchyPadicArithmetic.foldBranch
        (integralBranch (primePowerCell prime exponent))
        (integralBranch (primeCell prime)) := by
  rw [primePowerCell_succ]
  exact integralBranch_fold _ _

/--
The exact embedding of the integral Hat carrier into its scalar localization.
-/
def localize :
    IntegralCarrier →+* LocalizedCarrier :=
  Hat.coeffMap PadicInt.Coe.ringHom

@[simp]
theorem localize_mk
    (real hat : ℤ_[3]) :
    localize (Hat.mk real hat) =
      Hat.mk (real : ℚ_[3]) (hat : ℚ_[3]) :=
  rfl

/-- Localization does not identify two distinct integral Hat cells. -/
theorem localize_injective :
    Function.Injective localize := by
  intro left right heq
  apply QuadraticAlgebra.ext
  · have := congrArg QuadraticAlgebra.re heq
    exact Subtype.coe_injective this
  · have := congrArg QuadraticAlgebra.im heq
    exact Subtype.coe_injective this

@[simp]
theorem localize_naturalCell
    (value : ℕ) :
    localize (naturalCell value) =
      localizedScalar value := by
  ext <;> simp [localize, naturalCell, integralScalar,
    localizedScalar]

@[simp]
theorem localize_primePowerCell
    (prime : PrimeIndex)
    (exponent : ℕ) :
    localize (primePowerCell prime exponent) =
      localizedScalar (prime.1 ^ exponent : ℕ) := by
  rw [primePowerCell_eq_naturalCell_pow,
    localize_naturalCell]

/-- The scalar prime power in the localized fixed EEP carrier. -/
def localizedPrimePower
    (prime : PrimeIndex)
    (exponent : ℕ+) :
    LocalizedCarrier :=
  localizedScalar (prime.1 ^ exponent.1 : ℕ)

/-- A positive prime power is strictly larger than one as a natural number. -/
theorem one_lt_prime_pow
    (prime : PrimeIndex)
    (exponent : ℕ+) :
    1 < prime.1 ^ exponent.1 := by
  exact
    Nat.one_lt_pow
      (Nat.ne_of_gt exponent.2)
      prime.2.one_lt

/-- Therefore its image in the 3-adic field is not one. -/
theorem padic_prime_pow_ne_one
    (prime : PrimeIndex)
    (exponent : ℕ+) :
    ((prime.1 ^ exponent.1 : ℕ) : ℚ_[3]) ≠ 1 := by
  exact_mod_cast
    (ne_of_gt (one_lt_prime_pow prime exponent))

/-- Every Euler denominator used by this finite construction is nonzero. -/
theorem localizedPrimePower_sub_one_ne_zero
    (prime : PrimeIndex)
    (exponent : ℕ+) :
    ((prime.1 ^ exponent.1 : ℕ) : ℚ_[3]) - 1 ≠ 0 :=
  sub_ne_zero.mpr (padic_prime_pow_ne_one prime exponent)

/--
One intrinsic finite Euler factor.

It is written as `q / (q-1)` because this is `(1-q⁻¹)⁻¹` without requiring
`q` itself to be an integral unit.  The division occurs only in the proved
scalar localization `ℚ_[3]`; the surrounding quadratic Hat carrier remains
fixed.
-/
def eulerFactor
    (prime : PrimeIndex)
    (exponent : ℕ+) :
    LocalizedCarrier :=
  let q : ℚ_[3] := (prime.1 ^ exponent.1 : ℕ)
  localizedScalar (q / (q - 1))

/-- The factor satisfies its defining denominator identity exactly. -/
theorem eulerFactor_mul_denominator
    (prime : PrimeIndex)
    (exponent : ℕ+) :
    localizedFold
        (eulerFactor prime exponent)
        (localizedPrimePower prime exponent - 1) =
      localizedPrimePower prime exponent := by
  let q : ℚ_[3] := (prime.1 ^ exponent.1 : ℕ)
  have hq : q - 1 ≠ 0 :=
    localizedPrimePower_sub_one_ne_zero prime exponent
  change
    localizedScalar (q / (q - 1)) *
        (localizedScalar q - 1) =
      localizedScalar q
  have hone :
      (1 : LocalizedCarrier) = localizedScalar 1 := by
    ext <;> simp [localizedScalar]
  rw [hone]
  rw [show
      localizedScalar q - localizedScalar 1 =
        localizedScalar (q - 1) by
      ext <;> simp [localizedScalar]]
  rw [localizedScalar_mul]
  congr 1
  field_simp

/-- Integral numerator of one finite Euler factor. -/
def factorNumerator
    (prime : PrimeIndex)
    (exponent : ℕ+) :
    IntegralCarrier :=
  primePowerCell prime exponent.1

/-- Integral denominator of one finite Euler factor. -/
def factorDenominator
    (prime : PrimeIndex)
    (exponent : ℕ+) :
    IntegralCarrier :=
  factorNumerator prime exponent - 1

@[simp]
theorem localize_factorNumerator
    (prime : PrimeIndex)
    (exponent : ℕ+) :
    localize (factorNumerator prime exponent) =
      localizedPrimePower prime exponent := by
  simp [factorNumerator, localizedPrimePower]

@[simp]
theorem localize_factorDenominator
    (prime : PrimeIndex)
    (exponent : ℕ+) :
    localize (factorDenominator prime exponent) =
      localizedPrimePower prime exponent - 1 := by
  simp [factorDenominator]

/-- Product of all integral numerators in a finite prime set. -/
def finiteNumerator
    (primes : Finset PrimeIndex)
    (exponent : ℕ+) :
    IntegralCarrier :=
  ∏ prime ∈ primes, factorNumerator prime exponent

/-- Product of all integral denominators in a finite prime set. -/
def finiteDenominator
    (primes : Finset PrimeIndex)
    (exponent : ℕ+) :
    IntegralCarrier :=
  ∏ prime ∈ primes, factorDenominator prime exponent

/-- Finite intrinsic Euler product in the fixed localized Hat carrier. -/
def finiteEulerProduct
    (primes : Finset PrimeIndex)
    (exponent : ℕ+) :
    LocalizedCarrier :=
  ∏ prime ∈ primes, eulerFactor prime exponent

@[simp]
theorem finiteEulerProduct_empty
    (exponent : ℕ+) :
    finiteEulerProduct ∅ exponent = 1 := by
  simp [finiteEulerProduct]

/-- Finite products extend by one native fixed-carrier Fold. -/
theorem finiteEulerProduct_insert
    {primes : Finset PrimeIndex}
    {prime : PrimeIndex}
    (hprime : prime ∉ primes)
    (exponent : ℕ+) :
    finiteEulerProduct (insert prime primes) exponent =
      localizedFold
        (eulerFactor prime exponent)
        (finiteEulerProduct primes exponent) := by
  simp [finiteEulerProduct, localizedFold, hprime]

/-- The finite denominator remains nonzero after scalar localization. -/
theorem localize_finiteDenominator_ne_zero
    (primes : Finset PrimeIndex)
    (exponent : ℕ+) :
    localize (finiteDenominator primes exponent) ≠ 0 := by
  have hscalar :
      localize (finiteDenominator primes exponent) =
        localizedScalar
          (∏ prime ∈ primes,
            (((prime.1 ^ exponent.1 : ℕ) : ℚ_[3]) - 1)) := by
    rw [finiteDenominator, map_prod]
    induction primes using Finset.induction_on with
    | empty =>
        ext <;> simp [localizedScalar]
    | @insert prime primes hprime ih =>
        rw [Finset.prod_insert hprime]
        rw [ih]
        rw [localize_factorDenominator]
        change
          (localizedScalar
              (((prime.1 ^ exponent.1 : ℕ) : ℚ_[3])) - 1) *
              localizedScalar
                (∏ nextPrime ∈ primes,
                  (((nextPrime.1 ^ exponent.1 : ℕ) : ℚ_[3]) - 1)) =
            _
        have hone :
            (1 : LocalizedCarrier) = localizedScalar 1 := by
          ext <;> simp [localizedScalar]
        rw [hone]
        rw [show
            localizedScalar
                (((prime.1 ^ exponent.1 : ℕ) : ℚ_[3])) -
                localizedScalar 1 =
              localizedScalar
                ((((prime.1 ^ exponent.1 : ℕ) : ℚ_[3])) - 1) by
            ext <;> simp [localizedScalar]]
        rw [localizedScalar_mul]
        congr 1
        rw [Finset.prod_insert hprime]
  rw [hscalar]
  intro hzero
  have hre := congrArg QuadraticAlgebra.re hzero
  change
    (∏ prime ∈ primes,
      (((prime.1 ^ exponent.1 : ℕ) : ℚ_[3]) - 1)) = 0
    at hre
  have hproduct :
      (∏ prime ∈ primes,
        (((prime.1 ^ exponent.1 : ℕ) : ℚ_[3]) - 1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro prime hprime
    exact localizedPrimePower_sub_one_ne_zero prime exponent
  exact hproduct hre

/--
The product of localized Euler factors obeys the exact global fraction
identity.  Thus the finite construction is not merely syntax: multiplying by
the proved nonzero denominator recovers the integral numerator.
-/
theorem finiteEulerProduct_mul_denominator
    (primes : Finset PrimeIndex)
    (exponent : ℕ+) :
    finiteEulerProduct primes exponent *
        localize (finiteDenominator primes exponent) =
      localize (finiteNumerator primes exponent) := by
  rw [finiteEulerProduct, finiteDenominator, finiteNumerator]
  simp only [map_prod]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro prime hprime
  simpa only [localize_factorDenominator,
    localize_factorNumerator, localizedFold] using
      eulerFactor_mul_denominator prime exponent

/--
Every finite numerator has a projectively compatible finite-precision
serialization in the canonical legal Hat hierarchy.
-/
theorem finiteNumerator_projective
    (primes : Finset PrimeIndex)
    (exponent : ℕ+)
    {inner outer : ℕ}
    (hio : inner ≤ outer) :
    Hat.reduce 3 hio
        ((integralState
          (finiteNumerator primes exponent)).residue outer) =
      (integralState
        (finiteNumerator primes exponent)).residue inner :=
  (integralState (finiteNumerator primes exponent)).compatible hio

/--
Every finite denominator has a projectively compatible finite-precision
serialization in the canonical legal Hat hierarchy.
-/
theorem finiteDenominator_projective
    (primes : Finset PrimeIndex)
    (exponent : ℕ+)
    {inner outer : ℕ}
    (hio : inner ≤ outer) :
    Hat.reduce 3 hio
        ((integralState
          (finiteDenominator primes exponent)).residue outer) =
      (integralState
        (finiteDenominator primes exponent)).residue inner :=
  (integralState (finiteDenominator primes exponent)).compatible hio

/-- The numerator's legal hierarchy branch is closed under native Fold. -/
theorem integralBranch_finiteNumerator_insert
    {primes : Finset PrimeIndex}
    {prime : PrimeIndex}
    (hprime : prime ∉ primes)
    (exponent : ℕ+) :
    integralBranch
        (finiteNumerator (insert prime primes) exponent) =
      hierarchyPadicArithmetic.foldBranch
        (integralBranch (factorNumerator prime exponent))
        (integralBranch (finiteNumerator primes exponent)) := by
  rw [finiteNumerator]
  simp only [Finset.prod_insert hprime]
  exact integralBranch_fold _ _

end
end NativeEuler
end AnalyticEEP
end HatHull
end EEPRH
