import EEPRH.AnalyticEEP.NativeEulerProduct
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# The intrinsic formal all-prime Euler completion

`NativeEulerProduct` constructs every finite Euler product in the localized
quadratic Hat carrier.  This file constructs the exact *all-prime formal
object* which lies before any question of analytic evaluation.

There is one indeterminate `X prime` for each native Hat prime cell and the
coefficient ring is the integral quadratic Hat carrier.  Thus an exponent
vector has finite support by construction, even though the set of variables
is the set of all primes.  The all-prime object is

`∏ prime, (1 - X prime)⁻¹`

in its intrinsic coefficientwise sense: every exponent vector has coefficient
one.  Finite-prime patches are obtained by setting all variables outside a
finite set to zero.  We prove:

* exact coefficient and finite-restriction laws;
* projective compatibility of all finite-prime patches;
* coefficientwise stabilization along every cofinal prime exhaustion;
* compatibility of coefficient multiplication with the native Hat `Fold`;
* projective finite-precision serialization of every coefficient; and
* exact agreement of finite closed specializations with
  `NativeEuler.finiteEulerProduct`.

The construction is formal.  In particular, coefficientwise stabilization is
not a statement that the values of finite Euler products converge in
`LocalizedCarrier`.  No evaluation of the all-prime series, analytic
continuation, archimedean factor, `Gamma`, zeta, `Xi`, or spectral determinant
is defined or assumed here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeFormalEuler

open scoped BigOperators
open NativeEuler

noncomputable section

/--
A monomial records a finite multiplicity at each native prime cell.  Finite
support is part of `Finsupp`, so no enumeration or ordering of primes enters
the all-prime object.
-/
abbrev ExponentVector :=
  PrimeIndex →₀ ℕ

/--
The intrinsic formal carrier: one variable for each native prime cell and
coefficients in the completed integral quadratic Hat carrier.
-/
abbrev FormalSeries :=
  MvPowerSeries PrimeIndex IntegralCarrier

/-- The formal coefficient of a series at an exponent vector. -/
abbrev formalCoeff
    (exponents : ExponentVector)
    (series : FormalSeries) :
    IntegralCarrier :=
  MvPowerSeries.coeff exponents series

/--
Native formal Fold is the multivariate Cauchy product.  Each coefficient uses
only the finite antidiagonal of its exponent vector.
-/
def formalFold
    (left right : FormalSeries) :
    FormalSeries :=
  left * right

/--
Every coefficient of native formal Fold is a finite sum of fixed-carrier
integral Hat Folds.
-/
theorem coeff_formalFold
    (left right : FormalSeries)
    (exponents : ExponentVector) :
    formalCoeff exponents (formalFold left right) =
      ∑ split ∈ Finset.antidiagonal exponents,
        integralFold
          (formalCoeff split.1 left)
          (formalCoeff split.2 right) := by
  classical
  change
    MvPowerSeries.coeff exponents (left * right) =
      ∑ split ∈ Finset.antidiagonal exponents,
        formalCoeff split.1 left *
          formalCoeff split.2 right
  exact MvPowerSeries.coeff_mul exponents left right

@[simp]
theorem formalFold_one_left
    (series : FormalSeries) :
    formalFold 1 series = series := by
  simp [formalFold]

@[simp]
theorem formalFold_one_right
    (series : FormalSeries) :
    formalFold series 1 = series := by
  simp [formalFold]

theorem formalFold_assoc
    (first second third : FormalSeries) :
    formalFold (formalFold first second) third =
      formalFold first (formalFold second third) := by
  simp [formalFold, mul_assoc]

theorem formalFold_comm
    (left right : FormalSeries) :
    formalFold left right =
      formalFold right left := by
  simp [formalFold, mul_comm]

/--
Each individual Cauchy-product contribution is realized by the already
verified canonical hierarchy branch Fold.
-/
theorem convolutionTerm_branch_fold
    (left right : FormalSeries)
    (split : ExponentVector × ExponentVector) :
    integralBranch
        (integralFold
          (formalCoeff split.1 left)
          (formalCoeff split.2 right)) =
      hierarchyPadicArithmetic.foldBranch
        (integralBranch
          (formalCoeff split.1 left))
        (integralBranch
          (formalCoeff split.2 right)) :=
  integralBranch_fold _ _

/--
The exact all-prime formal Euler object.  Every finite exponent vector occurs
once, which is precisely the coefficient law of a product of independent
geometric factors.
-/
def allPrimeEuler : FormalSeries :=
  fun _ => 1

@[simp]
theorem coeff_allPrimeEuler
    (exponents : ExponentVector) :
    formalCoeff exponents allPrimeEuler = 1 :=
  rfl

/--
Set every prime variable outside `primes` to zero.  This is an algebraic
coefficient restriction, not an analytic limit.
-/
def restrictTo
    (primes : Finset PrimeIndex)
    (series : FormalSeries) :
    FormalSeries :=
  fun exponents =>
    if exponents.support ⊆ primes then
      formalCoeff exponents series
    else
      0

theorem coeff_restrictTo
    (primes : Finset PrimeIndex)
    (series : FormalSeries)
    (exponents : ExponentVector) :
    formalCoeff exponents (restrictTo primes series) =
      if exponents.support ⊆ primes then
        formalCoeff exponents series
      else
        0 :=
  rfl

/-- The finite-prime patch of the all-prime formal Euler object. -/
def finiteEulerPatch
    (primes : Finset PrimeIndex) :
    FormalSeries :=
  restrictTo primes allPrimeEuler

theorem coeff_finiteEulerPatch
    (primes : Finset PrimeIndex)
    (exponents : ExponentVector) :
    formalCoeff exponents (finiteEulerPatch primes) =
      if exponents.support ⊆ primes then 1 else 0 := by
  rfl

@[simp]
theorem coeff_finiteEulerPatch_of_subset
    {primes : Finset PrimeIndex}
    {exponents : ExponentVector}
    (hsupport : exponents.support ⊆ primes) :
    formalCoeff exponents (finiteEulerPatch primes) = 1 := by
  rw [coeff_finiteEulerPatch, if_pos hsupport]

@[simp]
theorem coeff_finiteEulerPatch_of_not_subset
    {primes : Finset PrimeIndex}
    {exponents : ExponentVector}
    (hsupport : ¬ exponents.support ⊆ primes) :
    formalCoeff exponents (finiteEulerPatch primes) = 0 := by
  rw [coeff_finiteEulerPatch, if_neg hsupport]

@[simp]
theorem finiteEulerPatch_empty :
    finiteEulerPatch ∅ = 1 := by
  apply MvPowerSeries.ext
  intro exponents
  by_cases hexponents : exponents = 0
  · subst exponents
    calc
      formalCoeff 0 (finiteEulerPatch ∅) = 1 :=
        coeff_finiteEulerPatch_of_subset (by simp)
      _ = formalCoeff 0 (1 : FormalSeries) :=
        (MvPowerSeries.coeff_zero_one).symm
  · have hsupport :
        ¬ exponents.support ⊆ (∅ : Finset PrimeIndex) := by
      intro h
      have : exponents.support = ∅ :=
        Finset.subset_empty.mp h
      exact hexponents (Finsupp.support_eq_empty.mp this)
    classical
    calc
      formalCoeff exponents (finiteEulerPatch ∅) = 0 :=
        coeff_finiteEulerPatch_of_not_subset hsupport
      _ = formalCoeff exponents (1 : FormalSeries) := by
        simp [formalCoeff, MvPowerSeries.coeff_one, hexponents]

/--
Restriction is transitive along inclusion of finite prime sets.  This is the
basic projective law.
-/
theorem restrictTo_restrictTo_of_subset
    {inner outer : Finset PrimeIndex}
    (hio : inner ⊆ outer)
    (series : FormalSeries) :
    restrictTo inner (restrictTo outer series) =
      restrictTo inner series := by
  apply MvPowerSeries.ext
  intro exponents
  simp only [restrictTo, MvPowerSeries.coeff_apply]
  by_cases hinner : exponents.support ⊆ inner
  · have houter : exponents.support ⊆ outer :=
      hinner.trans hio
    simp [hinner, houter]
  · simp [hinner]

/-- Every smaller finite Euler patch is the restriction of every larger one. -/
theorem finiteEulerPatch_projective
    {inner outer : Finset PrimeIndex}
    (hio : inner ⊆ outer) :
    restrictTo inner (finiteEulerPatch outer) =
      finiteEulerPatch inner := by
  exact restrictTo_restrictTo_of_subset hio allPrimeEuler

/--
The coefficient at a monomial is already visible in every patch containing
the finite support of that monomial.
-/
theorem coeff_finiteEulerPatch_eq_allPrime
    {primes : Finset PrimeIndex}
    {exponents : ExponentVector}
    (hsupport : exponents.support ⊆ primes) :
    formalCoeff exponents (finiteEulerPatch primes) =
      formalCoeff exponents allPrimeEuler := by
  simp [hsupport]

/--
Finite restrictions jointly separate formal series.  Hence the all-prime
object is an exact projective completion, rather than an unspecified symbol.
-/
theorem eq_of_restrictTo_eq
    {left right : FormalSeries}
    (hpatch :
      ∀ primes : Finset PrimeIndex,
        restrictTo primes left = restrictTo primes right) :
    left = right := by
  apply MvPowerSeries.ext
  intro exponents
  have h :=
    congrArg
      (formalCoeff exponents)
      (hpatch exponents.support)
  simpa [coeff_restrictTo] using h

/--
The coefficient-one law uniquely determines the all-prime completion from its
finite patches.
-/
theorem allPrimeEuler_unique
    {series : FormalSeries}
    (hpatch :
      ∀ primes : Finset PrimeIndex,
        restrictTo primes series = finiteEulerPatch primes) :
    series = allPrimeEuler := by
  apply eq_of_restrictTo_eq
  intro primes
  simpa [finiteEulerPatch] using hpatch primes

/--
A prime exhaustion is cofinal when it eventually contains every prescribed
finite set of prime cells.  No preferred enumeration is built into the
definition.
-/
def IsCofinalPrimeExhaustion
    (patches : ℕ → Finset PrimeIndex) :
    Prop :=
  ∀ required : Finset PrimeIndex,
    ∃ cutoff : ℕ,
      ∀ index : ℕ,
        cutoff ≤ index →
          required ⊆ patches index

/--
Formal convergence means eventual equality of each coefficient.  It makes no
claim about evaluation of the series in a normed or topological field.
-/
def CoefficientwiseStabilizesTo
    (sequence : ℕ → FormalSeries)
    (limit : FormalSeries) :
    Prop :=
  ∀ exponents : ExponentVector,
    ∃ cutoff : ℕ,
      ∀ index : ℕ,
        cutoff ≤ index →
          formalCoeff exponents (sequence index) =
            formalCoeff exponents limit

/--
Every cofinal family of finite patches stabilizes coefficientwise to the
all-prime formal Euler object.
-/
theorem finiteEulerPatch_coefficientwise_stabilizes
    {patches : ℕ → Finset PrimeIndex}
    (hcofinal : IsCofinalPrimeExhaustion patches) :
    CoefficientwiseStabilizesTo
      (fun index => finiteEulerPatch (patches index))
      allPrimeEuler := by
  intro exponents
  obtain ⟨cutoff, hcutoff⟩ :=
    hcofinal exponents.support
  refine ⟨cutoff, ?_⟩
  intro index hindex
  exact
    coeff_finiteEulerPatch_eq_allPrime
      (hcutoff index hindex)

/--
The all-prime coefficient law is multiplicative under addition of exponent
vectors, using exactly the fixed-carrier native integral Fold.
-/
theorem coeff_add_eq_integralFold
    (left right : ExponentVector) :
    formalCoeff (left + right) allPrimeEuler =
      integralFold
        (formalCoeff left allPrimeEuler)
        (formalCoeff right allPrimeEuler) := by
  simp [integralFold]

/--
The preceding multiplicativity is realized by the canonical legal Hat
hierarchy Fold at branch level.
-/
theorem coefficientBranch_add_fold
    (left right : ExponentVector) :
    integralBranch
        (formalCoeff (left + right) allPrimeEuler) =
      hierarchyPadicArithmetic.foldBranch
        (integralBranch
          (formalCoeff left allPrimeEuler))
        (integralBranch
          (formalCoeff right allPrimeEuler)) := by
  rw [coeff_add_eq_integralFold]
  exact integralBranch_fold _ _

/--
Every coefficient has a projectively compatible serialization at all finite
Hat hierarchy precisions.
-/
theorem coefficient_projective
    (exponents : ExponentVector)
    {inner outer : ℕ}
    (hio : inner ≤ outer) :
    Hat.reduce 3 hio
        ((integralState
          (formalCoeff exponents allPrimeEuler)).residue outer) =
      (integralState
        (formalCoeff exponents allPrimeEuler)).residue inner :=
  (integralState
    (formalCoeff exponents allPrimeEuler)).compatible hio

/--
The same finite-precision projective law holds for every coefficient of every
finite-prime patch, including its zero coefficients.
-/
theorem finitePatch_coefficient_projective
    (primes : Finset PrimeIndex)
    (exponents : ExponentVector)
    {inner outer : ℕ}
    (hio : inner ≤ outer) :
    Hat.reduce 3 hio
        ((integralState
          (formalCoeff exponents
            (finiteEulerPatch primes))).residue outer) =
      (integralState
        (formalCoeff exponents
          (finiteEulerPatch primes))).residue inner :=
  (integralState
    (formalCoeff exponents
      (finiteEulerPatch primes))).compatible hio

/-- One formal geometric factor, supported on one native prime variable. -/
def primeFormalFactor
    (prime : PrimeIndex) :
    FormalSeries :=
  finiteEulerPatch {prime}

theorem coeff_primeFormalFactor
    (prime : PrimeIndex)
    (exponents : ExponentVector) :
    formalCoeff exponents (primeFormalFactor prime) =
      if exponents.support ⊆ {prime} then 1 else 0 := by
  rfl

/--
The coefficient selected from each one-prime factor is the native unit cell.
This is the local geometric-series coefficient law.
-/
@[simp]
theorem coeff_primeFormalFactor_single
    (prime : PrimeIndex)
    (multiplicity : ℕ) :
    formalCoeff
        (Finsupp.single prime multiplicity)
        (primeFormalFactor prime) =
      1 := by
  apply coeff_finiteEulerPatch_of_subset
  intro nextPrime hnext
  have hEq : nextPrime = prime := by
    by_contra hne
    rw [Finsupp.mem_support_iff] at hnext
    exact hnext (by simp [hne])
  simp [hEq]

/--
Adjoining a new prime is exactly multiplication by its one-prime geometric
factor in the multivariate Cauchy-product ring.  The proof identifies the
unique contributing antidiagonal split:

`exponents = single prime (exponents prime) + exponents.erase prime`.
-/
theorem finiteEulerPatch_insert
    {primes : Finset PrimeIndex}
    {prime : PrimeIndex}
    (hprime : prime ∉ primes) :
    finiteEulerPatch (insert prime primes) =
      primeFormalFactor prime * finiteEulerPatch primes := by
  apply MvPowerSeries.ext
  intro exponents
  classical
  rw [MvPowerSeries.coeff_mul]
  let chosen : ExponentVector × ExponentVector :=
    (Finsupp.single prime (exponents prime),
      exponents.erase prime)
  have hchosen :
      chosen ∈ Finset.antidiagonal exponents := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact Finsupp.single_add_erase prime exponents
  rw [Finset.sum_eq_single chosen]
  · change
      formalCoeff exponents
            (finiteEulerPatch (insert prime primes)) =
        formalCoeff
              (Finsupp.single prime (exponents prime))
              (primeFormalFactor prime) *
            formalCoeff (exponents.erase prime)
              (finiteEulerPatch primes)
    rw [coeff_primeFormalFactor_single]
    rw [coeff_finiteEulerPatch, coeff_finiteEulerPatch]
    simp only [one_mul]
    have hequiv :
        exponents.support.erase prime ⊆ primes ↔
          exponents.support ⊆ insert prime primes :=
      Finset.subset_insert_iff.symm
    by_cases hsupport :
        exponents.support ⊆ insert prime primes
    · have herase := hequiv.mpr hsupport
      simp [Finsupp.support_erase, hsupport, herase]
    · have herase :
          ¬ exponents.support.erase prime ⊆ primes := by
        exact fun h => hsupport (hequiv.mp h)
      simp [Finsupp.support_erase, hsupport, herase]
  · intro pair hpair hpairNe
    by_cases hleft :
        pair.1.support ⊆ ({prime} : Finset PrimeIndex)
    · by_cases hright :
          pair.2.support ⊆ primes
      · exfalso
        apply hpairNe
        have hsum :
            pair.1 + pair.2 = exponents :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp hpair
        have hrightPrime : pair.2 prime = 0 := by
          by_contra hne
          have hmem :
              prime ∈ pair.2.support :=
            Finsupp.mem_support_iff.mpr hne
          exact hprime (hright hmem)
        have hleftEq :
            pair.1 =
              Finsupp.single prime (exponents prime) := by
          apply Finsupp.ext
          intro nextPrime
          by_cases hnext : nextPrime = prime
          · subst nextPrime
            have hatPrime :=
              DFunLike.congr_fun hsum prime
            simpa [hrightPrime] using hatPrime
          · have hzero : pair.1 nextPrime = 0 := by
              by_contra hne
              have hmem :
                  nextPrime ∈ pair.1.support :=
                Finsupp.mem_support_iff.mpr hne
              have :=
                Finset.mem_singleton.mp (hleft hmem)
              exact hnext this
            simp [hnext, hzero]
        have hrightEq :
            pair.2 = exponents.erase prime := by
          apply add_left_cancel
          calc
            pair.1 + pair.2 = exponents := hsum
            _ =
                Finsupp.single prime (exponents prime) +
                  exponents.erase prime :=
              (Finsupp.single_add_erase
                prime exponents).symm
            _ = pair.1 + exponents.erase prime := by
              rw [hleftEq]
        exact Prod.ext hleftEq hrightEq
      · have hzero :
            formalCoeff pair.2
                (finiteEulerPatch primes) =
              0 :=
          coeff_finiteEulerPatch_of_not_subset hright
        simp [hzero]
    · have hzero :
          formalCoeff pair.1
              (primeFormalFactor prime) =
            0 := by
        exact
          coeff_finiteEulerPatch_of_not_subset hleft
      simp [hzero]
  · intro hnot
    exact (hnot hchosen).elim

/--
The insertion law is closure under the named native formal Fold.
-/
theorem finiteEulerPatch_insert_formalFold
    {primes : Finset PrimeIndex}
    {prime : PrimeIndex}
    (hprime : prime ∉ primes) :
    finiteEulerPatch (insert prime primes) =
      formalFold
        (primeFormalFactor prime)
        (finiteEulerPatch primes) := by
  simpa [formalFold] using finiteEulerPatch_insert hprime

/--
Consequently every finite patch is literally the finite Cauchy product of its
one-prime formal geometric factors.
-/
theorem finiteEulerPatch_eq_prod_primeFormalFactor
    (primes : Finset PrimeIndex) :
    finiteEulerPatch primes =
      ∏ prime ∈ primes, primeFormalFactor prime := by
  induction primes using Finset.induction_on with
  | empty =>
      simp
  | @insert prime primes hprime ih =>
      rw [finiteEulerPatch_insert hprime]
      rw [ih]
      simp [hprime]

/-- The formal denominator belonging to one native prime variable. -/
def primeFormalDenominator
    (prime : PrimeIndex) :
    FormalSeries :=
  1 - MvPowerSeries.X prime

/--
The directly defined one-prime coefficient series is exactly a geometric
factor: multiplication by `1 - X prime` gives one in the formal-series ring.
No convergence or infinite summation is used.
-/
theorem primeFormalFactor_mul_denominator
    (prime : PrimeIndex) :
    primeFormalFactor prime *
        primeFormalDenominator prime =
      1 := by
  apply MvPowerSeries.ext
  intro exponents
  classical
  change
    formalCoeff exponents
        (primeFormalFactor prime *
          (1 - MvPowerSeries.X prime)) =
      formalCoeff exponents (1 : FormalSeries)
  rw [mul_sub, mul_one]
  simp only [map_sub]
  rw [MvPowerSeries.X_def]
  rw [MvPowerSeries.coeff_mul_monomial]
  simp only [mul_one]
  by_cases hatPrime : exponents prime = 0
  · have hnotLe :
        ¬ Finsupp.single prime 1 ≤ exponents := by
      rw [Finsupp.single_le_iff]
      simp [hatPrime]
    rw [if_neg hnotLe, sub_zero]
    by_cases hzero : exponents = 0
    · subst exponents
      change
        formalCoeff 0 (primeFormalFactor prime) =
          formalCoeff 0 (1 : FormalSeries)
      calc
        formalCoeff 0 (primeFormalFactor prime) = 1 :=
          coeff_finiteEulerPatch_of_subset (by simp)
        _ = formalCoeff 0 (1 : FormalSeries) :=
          (MvPowerSeries.coeff_zero_one).symm
    · have hnotSupport :
          ¬ exponents.support ⊆
            ({prime} : Finset PrimeIndex) := by
        intro hsupport
        apply hzero
        apply Finsupp.ext
        intro nextPrime
        by_cases hnext : nextPrime = prime
        · subst nextPrime
          simpa using hatPrime
        · have hnextZero :
              exponents nextPrime = 0 := by
            by_contra hne
            have hmem :
                nextPrime ∈ exponents.support :=
              Finsupp.mem_support_iff.mpr hne
            exact
              hnext
                (Finset.mem_singleton.mp
                  (hsupport hmem))
          simp [hnextZero]
      change
        formalCoeff exponents
            (primeFormalFactor prime) =
          formalCoeff exponents (1 : FormalSeries)
      rw [coeff_primeFormalFactor]
      rw [if_neg hnotSupport]
      simp [formalCoeff, MvPowerSeries.coeff_one, hzero]
  · have hle :
        Finsupp.single prime 1 ≤ exponents := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr hatPrime
    rw [if_pos hle]
    have hnotZero : exponents ≠ 0 := by
      intro hzero
      have :=
        DFunLike.congr_fun hzero prime
      exact hatPrime (by simpa using this)
    have hone :
        formalCoeff exponents (1 : FormalSeries) = 0 := by
      simp [formalCoeff, MvPowerSeries.coeff_one, hnotZero]
    change
      formalCoeff exponents
            (primeFormalFactor prime) -
          formalCoeff
            (exponents - Finsupp.single prime 1)
            (primeFormalFactor prime) =
        formalCoeff exponents (1 : FormalSeries)
    rw [hone]
    have hsupportEquiv :
        (exponents - Finsupp.single prime 1).support ⊆
              ({prime} : Finset PrimeIndex) ↔
            exponents.support ⊆
              ({prime} : Finset PrimeIndex) := by
      constructor
      · intro hsupport nextPrime hnextMem
        by_cases hnext : nextPrime = prime
        · simp [hnext]
        · have hne :
              (exponents -
                (Finsupp.single prime 1 :
                  ExponentVector)) nextPrime ≠ 0 := by
            simpa [hnext] using
              (Finsupp.mem_support_iff.mp hnextMem)
          have hmem :
              nextPrime ∈
                (exponents -
                  Finsupp.single prime 1).support :=
            Finsupp.mem_support_iff.mpr hne
          exact hsupport hmem
      · intro hsupport nextPrime hnextMem
        have hne :
            (exponents -
              (Finsupp.single prime 1 :
                ExponentVector)) nextPrime ≠ 0 :=
          Finsupp.mem_support_iff.mp hnextMem
        by_cases hnext : nextPrime = prime
        · simp [hnext]
        · have horiginal :
              exponents nextPrime ≠ 0 := by
            simpa [hnext] using hne
          exact
            hsupport
              (Finsupp.mem_support_iff.mpr horiginal)
    by_cases hsupport :
        exponents.support ⊆
          ({prime} : Finset PrimeIndex)
    · have hsubSupport := hsupportEquiv.mpr hsupport
      rw [coeff_primeFormalFactor]
      rw [coeff_primeFormalFactor]
      simp [hsupport, hsubSupport]
    · have hsubSupport :
          ¬ (exponents -
              Finsupp.single prime 1).support ⊆
                ({prime} : Finset PrimeIndex) :=
        fun h => hsupport (hsupportEquiv.mp h)
      rw [coeff_primeFormalFactor]
      rw [coeff_primeFormalFactor]
      simp [hsupport, hsubSupport]

/-- Product of the formal denominator factors over a finite prime set. -/
def finiteFormalDenominator
    (primes : Finset PrimeIndex) :
    FormalSeries :=
  ∏ prime ∈ primes, primeFormalDenominator prime

/--
Every finite Euler patch is an exact inverse of its finite formal
denominator.
-/
theorem finiteEulerPatch_mul_denominator
    (primes : Finset PrimeIndex) :
    finiteEulerPatch primes *
        finiteFormalDenominator primes =
      1 := by
  rw [finiteEulerPatch_eq_prod_primeFormalFactor]
  rw [finiteFormalDenominator]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro prime hprime
  exact primeFormalFactor_mul_denominator prime

/--
Every coefficient of a finite patch factors, inside the same integral Hat
carrier, as the finite native Fold-product of its one-prime coefficients.
-/
theorem finitePatch_coeff_eq_primeFold
    {primes : Finset PrimeIndex}
    {exponents : ExponentVector}
    (hsupport : exponents.support ⊆ primes) :
    formalCoeff exponents (finiteEulerPatch primes) =
      ∏ prime ∈ primes,
        formalCoeff
          (Finsupp.single prime (exponents prime))
          (primeFormalFactor prime) := by
  rw [coeff_finiteEulerPatch_of_subset hsupport]
  simp

/--
The preceding finite coefficient factorization is closed under the native
branch-level Fold when a new prime is inserted.
-/
theorem finitePatch_coefficient_insert_fold
    {primes : Finset PrimeIndex}
    {prime : PrimeIndex}
    (_hprime : prime ∉ primes)
    {exponents : ExponentVector}
    (hsupport : exponents.support ⊆ insert prime primes) :
    integralBranch
        (formalCoeff exponents
          (finiteEulerPatch (insert prime primes))) =
      hierarchyPadicArithmetic.foldBranch
        (integralBranch
          (formalCoeff
            (Finsupp.single prime (exponents prime))
            (primeFormalFactor prime)))
        (integralBranch
          (formalCoeff (exponents.erase prime)
            (finiteEulerPatch primes))) := by
  have herase :
      (exponents.erase prime).support ⊆ primes := by
    rw [Finsupp.support_erase]
    intro nextPrime hnext
    have hnextSupport : nextPrime ∈ exponents.support :=
      (Finset.mem_erase.mp hnext).2
    have hnextInsert := hsupport hnextSupport
    rcases Finset.mem_insert.mp hnextInsert with hEq | hMem
    · exact (Finset.mem_erase.mp hnext).1 hEq |>.elim
    · exact hMem
  rw [coeff_finiteEulerPatch_of_subset hsupport]
  rw [coeff_primeFormalFactor_single]
  rw [coeff_finiteEulerPatch_of_subset herase]
  change integralBranch 1 =
    hierarchyPadicArithmetic.foldBranch
      (integralBranch 1) (integralBranch 1)
  simpa [integralFold] using integralBranch_fold (1 : IntegralCarrier) 1

/--
The exact finite closed specialization of the formal prime variables at the
native positive-integer weight.  It is deliberately defined only for a finite
prime set.
-/
def finiteClosedSpecialization
    (primes : Finset PrimeIndex)
    (exponent : ℕ+) :
    LocalizedCarrier :=
  finiteEulerProduct primes exponent

@[simp]
theorem finiteClosedSpecialization_empty
    (exponent : ℕ+) :
    finiteClosedSpecialization ∅ exponent = 1 :=
  finiteEulerProduct_empty exponent

/--
Adding one formal prime factor agrees exactly with one localized native Fold
after finite closed specialization.
-/
theorem finiteClosedSpecialization_insert
    {primes : Finset PrimeIndex}
    {prime : PrimeIndex}
    (hprime : prime ∉ primes)
    (exponent : ℕ+) :
    finiteClosedSpecialization (insert prime primes) exponent =
      localizedFold
        (eulerFactor prime exponent)
        (finiteClosedSpecialization primes exponent) :=
  finiteEulerProduct_insert hprime exponent

/--
Finite specialization satisfies the exact numerator/denominator identity
proved in the native carrier.  This is an algebraic finite identity, not a
convergence theorem.
-/
theorem finiteClosedSpecialization_mul_denominator
    (primes : Finset PrimeIndex)
    (exponent : ℕ+) :
    finiteClosedSpecialization primes exponent *
        localize (NativeEuler.finiteDenominator primes exponent) =
      localize (finiteNumerator primes exponent) :=
  finiteEulerProduct_mul_denominator primes exponent

/--
An explicit interface for the analytic datum which is *not* constructed in
this module: a ring evaluation of the whole formal-series carrier assigning
the expected inverse prime power to every variable.

Finite closed specialization above does not produce an inhabitant of this
structure, because it is only defined factorwise on finite prime sets.
-/
structure GlobalEvaluationAt
    (exponent : ℕ+) where
  toRingHom : FormalSeries →+* LocalizedCarrier
  map_prime :
    ∀ prime : PrimeIndex,
      toRingHom (MvPowerSeries.X prime) =
        localizedScalar
          (((prime.1 ^ exponent.1 : ℕ) : ℚ_[3])⁻¹)

end
end NativeFormalEuler
end AnalyticEEP
end HatHull
end EEPRH
