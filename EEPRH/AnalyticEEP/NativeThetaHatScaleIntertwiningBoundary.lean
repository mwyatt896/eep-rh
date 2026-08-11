import EEPRH.AnalyticEEP.PFMeasure
import EEPRH.AnalyticEEP.NativeArithmeticThetaReciprocity
import Mathlib.NumberTheory.Real.Irrational

/-!
# Boundary for direct Hat reindexing of arithmetic theta modes

The arithmetic theta channel used by the native completed Xi construction
has square frequencies `n²`.  One published Hat inflation multiplies area by

`Λ = (7 + 3√5) / 2`.

This file proves that `Λ` is irrational and therefore cannot carry one
nonzero integral square frequency to another by direct scalar
multiplication.  Thus the missing arithmetic/Hat intertwiner cannot simply
permute the existing integral Gaussian modes under one Hat inflation.  A
successful construction must instead mix child channels, enlarge the
frequency module, or supply another genuinely Hat-native spectral
realization.

This is an exact obstruction to the simplest proposed intertwiner.  It is
not a zero-location theorem and uses no Xi-zero or Riemann-hypothesis
premise.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeThetaHatScaleIntertwiningBoundary

open NativeArithmeticThetaReciprocity

noncomputable section

/-- The published Hat area/substitution inflation scale is irrational. -/
theorem areaScale_irrational :
    Irrational areaScale := by
  have hsqrt :
      Irrational (Real.sqrt 5) :=
    Nat.Prime.irrational_sqrt
      (show Nat.Prime 5 by norm_num)
  have hmul :
      Irrational ((3 : ℚ) * Real.sqrt 5) := by
    simpa only [Rat.cast_ofNat] using
      hsqrt.ratCast_mul
        (show (3 : ℚ) ≠ 0 by norm_num)
  have hadd :
      Irrational ((7 : ℚ) + (3 : ℚ) * Real.sqrt 5) :=
    hmul.ratCast_add 7
  have hhalf :
      Irrational
        (((1 / 2 : ℚ) : ℝ) *
          ((7 : ℚ) + (3 : ℚ) * Real.sqrt 5)) := by
    exact
      hadd.ratCast_mul
        (show (1 / 2 : ℚ) ≠ 0 by norm_num)
  rw [areaScale_eq]
  convert hhalf using 1 <;>
    norm_num <;>
    ring

/--
No nonzero integral square frequency is sent to another integral square
frequency by multiplication with one Hat area scale.
-/
theorem no_nonzero_integer_square_hat_reindex
    (source target : ℤ)
    (hsource : source ≠ 0) :
    (target : ℝ) ^ 2 ≠
      areaScale * (source : ℝ) ^ 2 := by
  intro heq
  have hsourceRealSq :
      (source : ℝ) ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (Int.cast_ne_zero.mpr hsource)
  have hscale :
      areaScale =
        ((target ^ 2 : ℤ) : ℝ) /
          ((source ^ 2 : ℤ) : ℝ) := by
    rw [Int.cast_pow, Int.cast_pow]
    apply (eq_div_iff hsourceRealSq).2
    nlinarith
  exact
    (areaScale_irrational.ne_rational
      (target ^ 2) (source ^ 2))
      hscale

/--
The same obstruction stated directly for positive natural theta modes.
-/
theorem no_positive_natural_square_hat_reindex
    (source target : ℕ)
    (hsource : 0 < source) :
    ((target : ℝ) ^ 2) ≠
      areaScale * ((source : ℝ) ^ 2) := by
  exact
    no_nonzero_integer_square_hat_reindex
      source target
      (by exact_mod_cast Nat.ne_of_gt hsource)

end

end NativeThetaHatScaleIntertwiningBoundary
end AnalyticEEP
end HatHull
end EEPRH
