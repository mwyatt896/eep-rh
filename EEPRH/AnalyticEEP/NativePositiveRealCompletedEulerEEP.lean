import EEPRH.AnalyticEEP.NativePositiveRealEulerEEP
import EEPRH.AnalyticEEP.NativeCompletedEulerEEP

/-!
# Native completed Euler factors on the positive-real ray

This file extends `NativeCompletedEulerEEP` from integral exponents `k ≥ 2`
to every real parameter `σ > 1`.  It combines, inside the quadratic Hat
carrier:

* the convergent positive-real all-prime Euler value;
* the native positive-real heat/Mellin moment at `σ / 2`; and
* the native pole reservoir at the scalar EEP parameter `σ`.

Composition is exactly the existing fixed-carrier Hat Fold.  The result is
strictly positive, nonzero, scalar-line, and chirality invariant throughout
the proved domain.  At integral parameters it agrees exactly with
`NativeCompletedEulerEEP`.

Critical reflection preserves the pole reservoir, but sends every `σ > 1`
to `1 - σ < 0`, outside both the Euler convergence domain and the
positive-real Gamma domain used here.  Accordingly this file proves no
completed reflection equation, analytic continuation, Xi identity, or
spectral statement.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePositiveRealCompletedEuler

open scoped QuadraticAlgebra

noncomputable section

open NativeAnalyticEuler

/-! ## Native positive-real factors -/

/-- A positive-real parameter represented on the scalar line of the EEP. -/
def realEEPParameter
    (σ : ℝ) :
    NativeParameter :=
  analyticScalar σ

/-- The native half-parameter used by the quadratic heat moment. -/
def realHalfParameter
    (σ : ℝ) :
    ℝ :=
  σ / 2

/-- Native heat/Mellin factor at half the positive-real parameter. -/
def positiveRealArchimedeanFactor
    (σ : ℝ) :
    NativeAnalyticEuler.AnalyticCarrier :=
  realGammaEEP (realHalfParameter σ)

/-- Convergent all-prime factor on the positive-real Euler domain. -/
def positiveRealAllPrimeFactor
    (σ : ℝ) :
    NativeAnalyticEuler.AnalyticCarrier :=
  NativePositiveRealEuler.analyticAllPrimeEulerValue σ

/-- Native two-reservoir pole factor at the positive-real parameter. -/
def positiveRealPoleFactor
    (σ : ℝ) :
    NativeAnalyticEuler.AnalyticCarrier :=
  poleReservoirFold (realEEPParameter σ)

/--
The native completed Euler cell on the positive-real convergence ray.
Its parenthesization records the exact public Hat Fold.
-/
def positiveRealCompletedEulerEEP
    (σ : ℝ) :
    NativeAnalyticEuler.AnalyticCarrier :=
  NativeAnalyticEuler.analyticFold
    (positiveRealPoleFactor σ)
    (NativeAnalyticEuler.analyticFold
      (positiveRealArchimedeanFactor σ)
      (positiveRealAllPrimeFactor σ))

/-! ## Exact Fold and coordinate formulas -/

/-- The completed value is literally the three-factor fixed-carrier Fold. -/
theorem positiveRealCompletedEulerEEP_eq_fold
    (σ : ℝ) :
    positiveRealCompletedEulerEEP σ =
      positiveRealPoleFactor σ *
        (positiveRealArchimedeanFactor σ *
          positiveRealAllPrimeFactor σ) :=
  rfl

@[simp]
theorem realEEPParameter_re
    (σ : ℝ) :
    (realEEPParameter σ).re = σ :=
  rfl

@[simp]
theorem realEEPParameter_hat
    (σ : ℝ) :
    (realEEPParameter σ).im = 0 :=
  rfl

@[simp]
theorem positiveRealPoleFactor_re
    (σ : ℝ) :
    (positiveRealPoleFactor σ).re =
      σ * (σ - 1) := by
  simp [positiveRealPoleFactor, poleReservoirFold,
    zeroPoleReservoir, onePoleReservoir,
    realEEPParameter, analyticScalar]

@[simp]
theorem positiveRealPoleFactor_hat
    (σ : ℝ) :
    (positiveRealPoleFactor σ).im = 0 := by
  simp [positiveRealPoleFactor, poleReservoirFold,
    zeroPoleReservoir, onePoleReservoir,
    realEEPParameter, analyticScalar]

@[simp]
theorem positiveRealArchimedeanFactor_re
    (σ : ℝ) :
    (positiveRealArchimedeanFactor σ).re =
      nativeRealGamma (realHalfParameter σ) :=
  rfl

@[simp]
theorem positiveRealArchimedeanFactor_hat
    (σ : ℝ) :
    (positiveRealArchimedeanFactor σ).im = 0 :=
  rfl

@[simp]
theorem positiveRealAllPrimeFactor_re
    (σ : ℝ) :
    (positiveRealAllPrimeFactor σ).re =
      NativePositiveRealEuler.realAllPrimeEulerValue σ :=
  rfl

@[simp]
theorem positiveRealAllPrimeFactor_hat
    (σ : ℝ) :
    (positiveRealAllPrimeFactor σ).im = 0 :=
  rfl

/-- Exact real coordinate of the completed positive-real cell. -/
@[simp]
theorem positiveRealCompletedEulerEEP_re
    (σ : ℝ) :
    (positiveRealCompletedEulerEEP σ).re =
      (σ * (σ - 1)) *
        (nativeRealGamma (realHalfParameter σ) *
          NativePositiveRealEuler.realAllPrimeEulerValue σ) := by
  simp [positiveRealCompletedEulerEEP_eq_fold]

/-- The complete value remains on the scalar line of the Hat carrier. -/
@[simp]
theorem positiveRealCompletedEulerEEP_hat
    (σ : ℝ) :
    (positiveRealCompletedEulerEEP σ).im = 0 := by
  simp [positiveRealCompletedEulerEEP_eq_fold]

/-! ## Positivity and nonvanishing for `σ > 1` -/

/-- Half of every parameter in the Euler domain is positive. -/
theorem realHalfParameter_pos
    {σ : ℝ}
    (hσ : 1 < σ) :
    0 < realHalfParameter σ := by
  unfold realHalfParameter
  positivity

/-- The native pole factor is positive on `σ > 1`. -/
theorem positiveRealPoleFactor_re_pos
    {σ : ℝ}
    (hσ : 1 < σ) :
    0 < (positiveRealPoleFactor σ).re := by
  rw [positiveRealPoleFactor_re]
  exact mul_pos (zero_lt_one.trans hσ) (sub_pos.mpr hσ)

/-- The native Archimedean factor is positive on `σ > 1`. -/
theorem positiveRealArchimedeanFactor_re_pos
    {σ : ℝ}
    (hσ : 1 < σ) :
    0 < (positiveRealArchimedeanFactor σ).re := by
  rw [positiveRealArchimedeanFactor_re]
  exact nativeRealGamma_pos (realHalfParameter_pos hσ)

/-- The all-prime factor is positive throughout its convergence domain. -/
theorem positiveRealAllPrimeFactor_re_pos
    {σ : ℝ}
    (hσ : 1 < σ) :
    0 < (positiveRealAllPrimeFactor σ).re := by
  rw [positiveRealAllPrimeFactor_re]
  exact
    NativePositiveRealEuler.realAllPrimeEulerValue_pos hσ

/-- Strict positivity of the full three-factor native completion. -/
theorem positiveRealCompletedEulerEEP_re_pos
    {σ : ℝ}
    (hσ : 1 < σ) :
    0 < (positiveRealCompletedEulerEEP σ).re := by
  rw [positiveRealCompletedEulerEEP_re]
  have hpole : 0 < σ * (σ - 1) := by
    simpa using positiveRealPoleFactor_re_pos hσ
  exact mul_pos hpole
    (mul_pos
      (positiveRealArchimedeanFactor_re_pos hσ)
      (positiveRealAllPrimeFactor_re_pos hσ))

/-- The full completed Hat cell never vanishes on `σ > 1`. -/
theorem positiveRealCompletedEulerEEP_ne_zero
    {σ : ℝ}
    (hσ : 1 < σ) :
    positiveRealCompletedEulerEEP σ ≠ 0 := by
  intro hzero
  have hpos :=
    positiveRealCompletedEulerEEP_re_pos hσ
  rw [hzero] at hpos
  simp at hpos

/-! ## Chirality and critical reflection -/

@[simp]
theorem conj_realEEPParameter
    (σ : ℝ) :
    Hat.conj (realEEPParameter σ) =
      realEEPParameter σ := by
  ext <;> simp [realEEPParameter,
    analyticScalar, Hat.conj_mk]

@[simp]
theorem conj_positiveRealPoleFactor
    (σ : ℝ) :
    Hat.conj (positiveRealPoleFactor σ) =
      positiveRealPoleFactor σ := by
  rw [show
    positiveRealPoleFactor σ =
      analyticScalar (σ * (σ - 1)) by
      ext <;> simp [analyticScalar]]
  ext <;> simp [analyticScalar, Hat.conj_mk]

@[simp]
theorem conj_positiveRealArchimedeanFactor
    (σ : ℝ) :
    Hat.conj (positiveRealArchimedeanFactor σ) =
      positiveRealArchimedeanFactor σ := by
  exact conj_realGammaEEP (realHalfParameter σ)

@[simp]
theorem conj_positiveRealAllPrimeFactor
    (σ : ℝ) :
    Hat.conj (positiveRealAllPrimeFactor σ) =
      positiveRealAllPrimeFactor σ := by
  unfold positiveRealAllPrimeFactor
    NativePositiveRealEuler.analyticAllPrimeEulerValue
  ext <;> simp [analyticScalar, Hat.conj_mk]

/-- Chirality fixes the complete positive-real native Fold. -/
@[simp]
theorem conj_positiveRealCompletedEulerEEP
    (σ : ℝ) :
    Hat.conj (positiveRealCompletedEulerEEP σ) =
      positiveRealCompletedEulerEEP σ := by
  rw [positiveRealCompletedEulerEEP_eq_fold,
    Hat.conj_mul, Hat.conj_mul]
  simp

/-- The pole factor retains exact critical-reflection symmetry. -/
theorem positiveRealPoleFactor_reflect
    (σ : ℝ) :
    poleReservoirFold
        (parameterReflect (realEEPParameter σ)) =
      positiveRealPoleFactor σ := by
  exact poleReservoirFold_reflect (realEEPParameter σ)

@[simp]
theorem reflectedRealEEPParameter_re
    (σ : ℝ) :
    (parameterReflect (realEEPParameter σ)).re =
      1 - σ := by
  simp [parameterReflect]

@[simp]
theorem reflectedRealEEPParameter_hat
    (σ : ℝ) :
    (parameterReflect (realEEPParameter σ)).im = 0 := by
  simp [parameterReflect]

/--
Critical reflection sends the whole proved ray `σ > 1` outside the
positive-real domain.  This prevents the pole symmetry alone from implying a
functional equation for the complete value.
-/
theorem reflectedRealEEPParameter_re_neg
    {σ : ℝ}
    (hσ : 1 < σ) :
    (parameterReflect (realEEPParameter σ)).re < 0 := by
  rw [reflectedRealEEPParameter_re]
  linarith

/-! ## Agreement with the integral construction -/

/-- Exact agreement with `NativeCompletedEulerEEP` at every `k ≥ 2`. -/
theorem positiveRealCompletedEulerEEP_natCast
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    positiveRealCompletedEulerEEP (k.1 : ℝ) =
      NativeCompletedEuler.nativeCompletedEulerEEP k := by
  unfold positiveRealCompletedEulerEEP
    positiveRealPoleFactor
    positiveRealArchimedeanFactor
    positiveRealAllPrimeFactor
    realEEPParameter
    realHalfParameter
    NativeCompletedEuler.nativeCompletedEulerEEP
    NativeCompletedEuler.nativePoleFactor
    NativeCompletedEuler.nativeArchimedeanFactor
    NativeCompletedEuler.nativeAllPrimeFactor
    NativeCompletedEuler.integralEEPParameter
    NativeCompletedEuler.nativeHalfParameter
  rw [
    NativePositiveRealEuler.analyticAllPrimeEulerValue_natCast
      k hk]

/-!
## Honest achieved boundary

The object above is unconditional exactly for `σ > 1`.  The Euler product and
Dirichlet sum are proved there, the heat moment is proved for positive
half-parameter, and the pole factor is positive there.  Reflection reaches
`1 - σ < 0`, where neither analytic input is presently defined by the proved
theorems.  No continuation or reflection law is silently imported.
-/

/-- Complete characterization on the proved positive-real domain. -/
theorem positiveRealCompletedEulerEEP_characterization
    {σ : ℝ}
    (hσ : 1 < σ) :
    0 < (positiveRealCompletedEulerEEP σ).re ∧
      (positiveRealCompletedEulerEEP σ).im = 0 ∧
      positiveRealCompletedEulerEEP σ ≠ 0 ∧
      Hat.conj (positiveRealCompletedEulerEEP σ) =
        positiveRealCompletedEulerEEP σ ∧
      poleReservoirFold
          (parameterReflect (realEEPParameter σ)) =
        positiveRealPoleFactor σ ∧
      (parameterReflect
          (realEEPParameter σ)).re < 0 :=
  ⟨positiveRealCompletedEulerEEP_re_pos hσ,
    positiveRealCompletedEulerEEP_hat σ,
    positiveRealCompletedEulerEEP_ne_zero hσ,
    conj_positiveRealCompletedEulerEEP σ,
    positiveRealPoleFactor_reflect σ,
    reflectedRealEEPParameter_re_neg hσ⟩

end

end NativePositiveRealCompletedEuler
end AnalyticEEP
end HatHull
end EEPRH
