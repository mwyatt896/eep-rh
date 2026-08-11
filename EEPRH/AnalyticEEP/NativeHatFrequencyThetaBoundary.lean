import EEPRH.AnalyticEEP.NativeHatFrequencyTheta

/-!
# Arithmetic boundary of the native Hat theta

The scale-stable Hat frequency module does produce a convergent theta series,
but its quadratic form is intrinsically rank two.  This file puts that fact in
an exact integral normal form.

The original Hat Minkowski form

`2a² + 6ab + 7b²`

is integrally equivalent, through `(a,b) ↦ (a+b,b)`, to

`2x² + 2xy + 3y²`.

The latter has discriminant `-20`.  Thus the analytic object constructed in
`NativeHatFrequencyTheta` is a binary quadratic theta family rather than a
mere reindexing of the one-dimensional square theta used by the classical
Riemann completion.

This does not make the Hat theta irrelevant: it identifies the exact
arithmetic family supplied by the enlarged Hat carrier.  It also prevents an
unproved identification with the Riemann theta from being hidden behind the
word "inflation".  No zeta zero, selection, or RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatFrequencyThetaBoundary

open NativeHatFrequencyModule
open NativeHatFrequencyTheta

noncomputable section

/-- Integral reduction from the original Hat basis to a reduced basis. -/
def reduceFrequency (frequency : HatFrequency) : HatFrequency :=
  (frequency.1 + frequency.2, frequency.2)

/-- Inverse integral basis change. -/
def unreduceFrequency (frequency : HatFrequency) : HatFrequency :=
  (frequency.1 - frequency.2, frequency.2)

@[simp]
theorem unreduceFrequency_reduceFrequency
    (frequency : HatFrequency) :
    unreduceFrequency (reduceFrequency frequency) = frequency := by
  rcases frequency with ⟨a, b⟩
  simp [reduceFrequency, unreduceFrequency]

@[simp]
theorem reduceFrequency_unreduceFrequency
    (frequency : HatFrequency) :
    reduceFrequency (unreduceFrequency frequency) = frequency := by
  rcases frequency with ⟨a, b⟩
  simp [reduceFrequency, unreduceFrequency]

/-- Integral equivalence implementing reduction of the Hat quadratic form. -/
def reduceFrequencyEquiv : HatFrequency ≃ HatFrequency where
  toFun := reduceFrequency
  invFun := unreduceFrequency
  left_inv := unreduceFrequency_reduceFrequency
  right_inv := reduceFrequency_unreduceFrequency

/-- Reduced positive binary quadratic form of the native Hat theta. -/
def reducedHatQuadraticForm (frequency : HatFrequency) : ℤ :=
  2 * frequency.1 ^ 2 +
    2 * frequency.1 * frequency.2 +
    3 * frequency.2 ^ 2

/-- Exact integral equivalence between the original and reduced forms. -/
theorem integralMinkowskiForm_eq_reducedHatQuadraticForm
    (frequency : HatFrequency) :
    integralMinkowskiForm frequency =
      reducedHatQuadraticForm (reduceFrequency frequency) := by
  rcases frequency with ⟨a, b⟩
  simp only [integralMinkowskiForm, reducedHatQuadraticForm,
    reduceFrequency]
  ring

/-- Sum-of-squares presentation of the reduced Hat form. -/
theorem reducedHatQuadraticForm_eq_sumSquares
    (frequency : HatFrequency) :
    reducedHatQuadraticForm frequency =
      frequency.1 ^ 2 +
        (frequency.1 + frequency.2) ^ 2 +
        2 * frequency.2 ^ 2 := by
  unfold reducedHatQuadraticForm
  ring

/-- The reduced integral Hat form is nonnegative. -/
theorem reducedHatQuadraticForm_nonneg
    (frequency : HatFrequency) :
    0 ≤ reducedHatQuadraticForm frequency := by
  rw [reducedHatQuadraticForm_eq_sumSquares]
  positivity

/-- The reduced form vanishes only at the zero frequency. -/
theorem reducedHatQuadraticForm_eq_zero_iff
    (frequency : HatFrequency) :
    reducedHatQuadraticForm frequency = 0 ↔ frequency = 0 := by
  rw [reducedHatQuadraticForm_eq_sumSquares]
  constructor
  · intro hzero
    have hsecond : frequency.2 = 0 := by
      nlinarith [sq_nonneg frequency.1,
        sq_nonneg (frequency.1 + frequency.2),
        sq_nonneg frequency.2]
    have hfirst : frequency.1 = 0 := by
      rw [hsecond, add_zero] at hzero
      nlinarith [sq_nonneg frequency.1]
    exact Prod.ext hfirst hsecond
  · rintro rfl
    norm_num

/-- The discriminant of `[2,2,3]` is exactly `-20`. -/
theorem reducedHatQuadraticForm_discriminant :
    (2 : ℤ) ^ 2 - 4 * 2 * 3 = -20 := by
  norm_num

/--
The real analytic energy is exactly the reduced integral form after the
unimodular basis change.
-/
theorem minkowskiEnergy_eq_reducedHatQuadraticForm
    (frequency : HatFrequency) :
    minkowskiEnergy frequency =
      (reducedHatQuadraticForm
        (reduceFrequency frequency) : ℝ) := by
  rw [minkowskiEnergy_eq_integralMinkowskiForm,
    integralMinkowskiForm_eq_reducedHatQuadraticForm]

/-- The ordinary one-coordinate line is only a proper subcarrier. -/
theorem reduceFrequency_diagonal
    (mode : ℤ) :
    reduceFrequency (mode, 0) = (mode, 0) := by
  simp [reduceFrequency]

/-- Inflation rotates the ordinary square-mode line into the other coordinate. -/
theorem inflateFrequency_diagonal
    (mode : ℤ) :
    inflateFrequency (mode, 0) = (0, mode) := by
  simp [inflateFrequency]

/-- No nonzero diagonal square mode remains on the diagonal after inflation. -/
theorem inflateFrequency_diagonal_not_diagonal
    {mode : ℤ}
    (hmode : mode ≠ 0) :
    ∀ nextMode : ℤ,
      inflateFrequency (mode, 0) ≠ (nextMode, 0) := by
  intro nextMode
  rw [inflateFrequency_diagonal]
  intro heq
  have : mode = 0 := by
    exact congrArg Prod.snd heq
  exact hmode this

/-- An explicit Hat frequency lies outside the ordinary square-mode line. -/
theorem contractingMode_not_on_diagonal
    (mode : ℤ) :
    (0, 1) ≠ reduceFrequency (mode, 0) := by
  simp [reduceFrequency]

/-- The explicit extra mode has native energy `7`. -/
theorem integralMinkowskiForm_contractingMode :
    integralMinkowskiForm (0, 1) = 7 := by
  norm_num [integralMinkowskiForm]

/-- The Hat inflation polynomial has no integral root. -/
theorem inflationPolynomial_ne_zero
    (scale : ℤ) :
    scale ^ 2 - 3 * scale + 1 ≠ 0 := by
  by_cases hnonpos : scale ≤ 0
  · intro hzero
    nlinarith [sq_nonneg scale]
  by_cases hlarge : 3 ≤ scale
  · intro hzero
    nlinarith [sq_nonneg (scale - 3)]
  have hcases : scale = 1 ∨ scale = 2 := by
    omega
  rcases hcases with rfl | rfl <;> norm_num

/--
There is no nonzero integral eigenfrequency for Hat inflation.  Consequently
no rank-one integral carrier can recover the ordinary theta while remaining
closed under the native scale action.
-/
theorem no_nonzero_integral_eigenfrequency
    (scale : ℤ)
    (frequency : HatFrequency)
    (heigen :
      inflateFrequency frequency =
        (scale * frequency.1, scale * frequency.2)) :
    frequency = 0 := by
  have hfirst :
      -frequency.2 = scale * frequency.1 := by
    exact congrArg Prod.fst heigen
  have hsecond :
      frequency.1 + 3 * frequency.2 =
        scale * frequency.2 := by
    exact congrArg Prod.snd heigen
  have hfrequencySecond :
      frequency.2 = -scale * frequency.1 := by
    linarith
  have hpoly :
      (scale ^ 2 - 3 * scale + 1) *
          frequency.1 = 0 := by
    calc
      (scale ^ 2 - 3 * scale + 1) * frequency.1 =
          frequency.1 -
            3 * scale * frequency.1 +
            scale ^ 2 * frequency.1 := by ring
      _ =
          frequency.1 + 3 * frequency.2 -
            scale * frequency.2 := by
          rw [hfrequencySecond]
          ring
      _ = 0 := by linarith
  have hfirstZero : frequency.1 = 0 := by
    rcases mul_eq_zero.mp hpoly with hscale | hfrequency
    · exact (inflationPolynomial_ne_zero scale hscale).elim
    · exact hfrequency
  have hsecondZero : frequency.2 = 0 := by
    rw [hfirstZero, mul_zero] at hfirst
    linarith
  exact Prod.ext hfirstZero hsecondZero

/--
No nonzero integral linear projection from the rank-two Hat carrier to a
rank-one integral clock can intertwine Hat inflation with multiplication by
an integral scale.
-/
theorem no_nonzero_integral_scaleCovariantProjection
    (firstWeight secondWeight scale : ℤ)
    (hcovariant :
      ∀ frequency : HatFrequency,
        firstWeight * (inflateFrequency frequency).1 +
            secondWeight * (inflateFrequency frequency).2 =
          scale *
            (firstWeight * frequency.1 +
              secondWeight * frequency.2)) :
    firstWeight = 0 ∧ secondWeight = 0 := by
  have hfirstBasis := hcovariant (1, 0)
  have hsecondBasis := hcovariant (0, 1)
  simp [inflateFrequency] at hfirstBasis hsecondBasis
  have hpoly :
      (scale ^ 2 - 3 * scale + 1) * firstWeight = 0 := by
    calc
      (scale ^ 2 - 3 * scale + 1) * firstWeight =
          scale * (scale * firstWeight) -
            3 * (scale * firstWeight) +
            firstWeight := by ring
      _ =
          scale * secondWeight -
            3 * secondWeight +
            firstWeight := by rw [hfirstBasis]
      _ = 0 := by linarith
  have hfirstZero : firstWeight = 0 := by
    rcases mul_eq_zero.mp hpoly with hscale | hweight
    · exact (inflationPolynomial_ne_zero scale hscale).elim
    · exact hweight
  have hsecondZero : secondWeight = 0 := by
    rw [hfirstZero, mul_zero] at hfirstBasis
    exact hfirstBasis
  exact ⟨hfirstZero, hsecondZero⟩

/-- The ordinary one-coordinate subline has rates `2n²`. -/
theorem integralMinkowskiForm_diagonal
    (mode : ℤ) :
    integralMinkowskiForm (mode, 0) = 2 * mode ^ 2 := by
  simp [integralMinkowskiForm]

/-- Exact quadratic-form presentation of the isotropic Hat Gaussian. -/
theorem isotropicHatFrequencyGaussian_eq_reduced
    (time : ℝ)
    (frequency : HatFrequency) :
    hatFrequencyGaussian time 1 1 frequency =
      Real.exp
        (-time *
          (reducedHatQuadraticForm
            (reduceFrequency frequency) : ℝ)) := by
  unfold hatFrequencyGaussian anisotropicGaussianMode
    anisotropicEnergy
  rw [one_mul, one_mul,
    ← minkowskiEnergy_eq_reducedHatQuadraticForm]
  rfl

/-- The ordinary square Gaussian occurs on the diagonal subcarrier. -/
theorem isotropicHatFrequencyGaussian_diagonal
    (time : ℝ)
    (mode : ℤ) :
    hatFrequencyGaussian time 1 1 (mode, 0) =
      NativeArithmeticThetaReciprocity.arithmeticGaussianOnInt
        (2 * time) mode := by
  rw [isotropicHatFrequencyGaussian_eq_reduced]
  unfold NativeArithmeticThetaReciprocity.arithmeticGaussianOnInt
  congr 1
  simp only [reduceFrequency, reducedHatQuadraticForm,
    Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_zero, mul_zero, add_zero]
  ring

/-- The theta series written directly in the reduced discriminant-`-20` basis. -/
def reducedHatFrequencyTheta (time : ℝ) : ℝ :=
  ∑' frequency : HatFrequency,
    Real.exp
      (-time * (reducedHatQuadraticForm frequency : ℝ))

/-- Exact integral-basis identification of the analytic Hat theta. -/
theorem isotropicHatFrequencyTheta_eq_reducedHatFrequencyTheta
    (time : ℝ) :
    isotropicHatFrequencyTheta time =
      reducedHatFrequencyTheta time := by
  unfold isotropicHatFrequencyTheta hatFrequencyTheta
    reducedHatFrequencyTheta
  calc
    (∑' frequency : HatFrequency,
        hatFrequencyGaussian time 1 1 frequency) =
      ∑' frequency : HatFrequency,
        Real.exp
          (-time *
            (reducedHatQuadraticForm
              (reduceFrequency frequency) : ℝ)) := by
      apply tsum_congr
      intro frequency
      exact isotropicHatFrequencyGaussian_eq_reduced
        time frequency
    _ =
      ∑' frequency : HatFrequency,
        Real.exp
          (-time *
            (reducedHatQuadraticForm frequency : ℝ)) := by
      exact
        reduceFrequencyEquiv.tsum_eq
          (fun frequency : HatFrequency =>
            Real.exp
              (-time *
                (reducedHatQuadraticForm frequency : ℝ)))

/--
The diagonal square-mode subseries, represented on the full carrier by
retaining exactly the frequencies whose second integral coordinate is zero.
-/
def diagonalSquareModeSubseries (time : ℝ) : ℝ :=
  ∑' frequency : HatFrequency,
    if frequency.2 = 0 then
      hatFrequencyGaussian time 1 1 frequency
    else
      0

/-- The diagonal square-mode subseries is summable at positive heat time. -/
theorem summable_diagonalSquareModeGaussian
    {time : ℝ}
    (htime : 0 < time) :
    Summable
      (fun frequency : HatFrequency =>
        if frequency.2 = 0 then
          hatFrequencyGaussian time 1 1 frequency
        else
          0) := by
  refine
    Summable.of_nonneg_of_le
      (fun frequency => ?_)
      (fun frequency => ?_)
      (summable_isotropicHatFrequencyGaussian htime)
  · split_ifs
    · exact hatFrequencyGaussian_nonneg time 1 1 frequency
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact hatFrequencyGaussian_nonneg time 1 1 frequency

/--
At every positive heat time, the full rank-two Hat theta is strictly larger
than its diagonal square-mode subseries.  The strict witness is the explicit
positive off-diagonal frequency `(0,1)`, whose integral energy is `7`.
-/
theorem diagonalSquareModeSubseries_lt_isotropicHatFrequencyTheta
    {time : ℝ}
    (htime : 0 < time) :
    diagonalSquareModeSubseries time <
      isotropicHatFrequencyTheta time := by
  have hsparse :=
    summable_diagonalSquareModeGaussian htime
  have hfull :=
    summable_isotropicHatFrequencyGaussian htime
  unfold diagonalSquareModeSubseries
    isotropicHatFrequencyTheta hatFrequencyTheta
  exact
    Summable.tsum_lt_tsum
      (fun frequency => by
        by_cases hdiagonal : frequency.2 = 0
        · simp [hdiagonal]
        · simp [hdiagonal,
            hatFrequencyGaussian_nonneg
              time 1 1 frequency])
      (i := ((0, 1) : HatFrequency))
      (by
        simpa using
          hatFrequencyGaussian_pos
            time 1 1 ((0, 1) : HatFrequency))
      hsparse hfull

end

end NativeHatFrequencyThetaBoundary
end AnalyticEEP
end HatHull
end EEPRH
