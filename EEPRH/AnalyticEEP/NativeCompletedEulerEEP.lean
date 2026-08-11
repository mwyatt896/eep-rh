import EEPRH.AnalyticEEP.NativeRealGammaEEP
import EEPRH.AnalyticEEP.NativeAnalyticEulerEEP
import EEPRH.AnalyticEEP.NativePoleReservoir

/-!
# Native completed Euler factors on the proved integral ray

This file combines the three unconditional EEP-native factors that have
already been constructed:

* the all-prime Euler value at a positive integral exponent `k ≥ 2`;
* the positive-real Hat heat moment at `k / 2`; and
* the two native pole reservoirs at the scalar EEP parameter `k`.

All three factors remain visible in the quadratic Hat carrier
`Hat.Coeff ℝ`, and their composition is the existing fixed-carrier Hat
`Fold`, namely multiplication in that carrier.  The Archimedean factor is
the Mellin moment of the native heat ray; no classical Gamma API is used.

The achieved object is deliberately called `nativeCompletedEulerEEP`, not
`Xi`.  The proved domain is the positive integral ray `k ≥ 2`.  On this
domain the completed value is a positive, nonzero scalar-line Hat cell and
is fixed by chirality.  The pole reservoir has its already-proved critical
reflection symmetry.  There is no claim here that the Euler or heat factors
extend to the reflected parameter `1 - k`, so no completed functional
equation is asserted.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCompletedEuler

open scoped QuadraticAlgebra

noncomputable section

open NativeAnalyticEuler

/-! ## The three native factors -/

/-- Positive integral exponent represented on the scalar line of the EEP. -/
def integralEEPParameter
    (k : ℕ+) :
    NativeParameter :=
  analyticScalar (k.1 : ℝ)

/--
The native Archimedean parameter.  It is the half-exponent forced by the
usual quadratic scaling, but its factor is constructed solely as a Mellin
moment of the native Hat heat ray.
-/
def nativeHalfParameter
    (k : ℕ+) :
    ℝ :=
  (k.1 : ℝ) / 2

/-- The positive-real native Hat heat/Gamma factor at half the exponent. -/
def nativeArchimedeanFactor
    (k : ℕ+) :
    AnalyticCarrier :=
  realGammaEEP (nativeHalfParameter k)

/-- The convergent all-prime Euler value in the quadratic Hat carrier. -/
def nativeAllPrimeFactor
    (k : ℕ+) :
    AnalyticCarrier :=
  analyticAllPrimeEulerValue k

/-- The two-reservoir pole factor at the integral EEP parameter. -/
def nativePoleFactor
    (k : ℕ+) :
    AnalyticCarrier :=
  poleReservoirFold (integralEEPParameter k)

/--
The strongest unconditional completed Euler cell currently available.

The parenthesization records the public fixed-carrier Fold:

`pole Fold (archimedean Fold all-prime)`.
-/
def nativeCompletedEulerEEP
    (k : ℕ+) :
    AnalyticCarrier :=
  analyticFold
    (nativePoleFactor k)
    (analyticFold
      (nativeArchimedeanFactor k)
      (nativeAllPrimeFactor k))

/-! ## Exact Fold and coordinate formulas -/

/-- The completed value is literally the three-factor fixed-carrier Fold. -/
theorem nativeCompletedEulerEEP_eq_fold
    (k : ℕ+) :
    nativeCompletedEulerEEP k =
      nativePoleFactor k *
        (nativeArchimedeanFactor k *
          nativeAllPrimeFactor k) :=
  rfl

/-- The integral parameter remains on the scalar EEP line. -/
@[simp]
theorem integralEEPParameter_re
    (k : ℕ+) :
    (integralEEPParameter k).re = (k.1 : ℝ) :=
  rfl

@[simp]
theorem integralEEPParameter_hat
    (k : ℕ+) :
    (integralEEPParameter k).im = 0 :=
  rfl

/-- Exact scalar value of the native two-reservoir factor. -/
@[simp]
theorem nativePoleFactor_re
    (k : ℕ+) :
    (nativePoleFactor k).re =
      (k.1 : ℝ) * ((k.1 : ℝ) - 1) := by
  simp [nativePoleFactor, poleReservoirFold,
    zeroPoleReservoir, onePoleReservoir,
    integralEEPParameter, analyticScalar,
    ]

@[simp]
theorem nativePoleFactor_hat
    (k : ℕ+) :
    (nativePoleFactor k).im = 0 := by
  simp [nativePoleFactor, poleReservoirFold,
    zeroPoleReservoir, onePoleReservoir,
    integralEEPParameter, analyticScalar,
    ]

@[simp]
theorem nativeArchimedeanFactor_re
    (k : ℕ+) :
    (nativeArchimedeanFactor k).re =
      nativeRealGamma (nativeHalfParameter k) :=
  rfl

@[simp]
theorem nativeArchimedeanFactor_hat
    (k : ℕ+) :
    (nativeArchimedeanFactor k).im = 0 :=
  rfl

@[simp]
theorem nativeAllPrimeFactor_re
    (k : ℕ+) :
    (nativeAllPrimeFactor k).re =
      realAllPrimeEulerValue k :=
  rfl

@[simp]
theorem nativeAllPrimeFactor_hat
    (k : ℕ+) :
    (nativeAllPrimeFactor k).im = 0 :=
  rfl

/-- Exact real coordinate of the completed native cell. -/
@[simp]
theorem nativeCompletedEulerEEP_re
    (k : ℕ+) :
    (nativeCompletedEulerEEP k).re =
      ((k.1 : ℝ) * ((k.1 : ℝ) - 1)) *
        (nativeRealGamma (nativeHalfParameter k) *
          realAllPrimeEulerValue k) := by
  simp [nativeCompletedEulerEEP_eq_fold,
    ]

/-- The completed value stays on the scalar line of the full Hat carrier. -/
@[simp]
theorem nativeCompletedEulerEEP_hat
    (k : ℕ+) :
    (nativeCompletedEulerEEP k).im = 0 := by
  simp [nativeCompletedEulerEEP_eq_fold,
    ]

/-! ## Positivity and nonvanishing on the proved domain -/

/-- The native half-parameter is positive for every positive exponent. -/
theorem nativeHalfParameter_pos
    (k : ℕ+) :
    0 < nativeHalfParameter k := by
  unfold nativeHalfParameter
  exact div_pos (by exact_mod_cast k.2) (by norm_num)

/-- The pole reservoir is positive on the achieved ray `k ≥ 2`. -/
theorem nativePoleFactor_re_pos
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    0 < (nativePoleFactor k).re := by
  rw [nativePoleFactor_re]
  have hk0 : 0 < (k.1 : ℝ) := by
    exact_mod_cast k.2
  have hk1 : 0 < (k.1 : ℝ) - 1 := by
    have hk1nat : 1 < k.1 := by omega
    have hk1real : (1 : ℝ) < (k.1 : ℝ) := by
      exact_mod_cast hk1nat
    linarith
  exact mul_pos hk0 hk1

/-- The native Archimedean heat factor is strictly positive. -/
theorem nativeArchimedeanFactor_re_pos
    (k : ℕ+) :
    0 < (nativeArchimedeanFactor k).re := by
  rw [nativeArchimedeanFactor_re]
  exact nativeRealGamma_pos (nativeHalfParameter_pos k)

/-- The native all-prime factor is strictly positive for `k ≥ 2`. -/
theorem nativeAllPrimeFactor_re_pos
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    0 < (nativeAllPrimeFactor k).re := by
  rw [nativeAllPrimeFactor_re]
  exact realAllPrimeEulerValue_pos k hk

/-- The completed Euler cell has a strictly positive real coordinate. -/
theorem nativeCompletedEulerEEP_re_pos
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    0 < (nativeCompletedEulerEEP k).re := by
  rw [nativeCompletedEulerEEP_re]
  have hpole :
      0 <
        (k.1 : ℝ) * ((k.1 : ℝ) - 1) := by
    simpa using nativePoleFactor_re_pos k hk
  exact mul_pos
    hpole
    (mul_pos
      (nativeArchimedeanFactor_re_pos k)
      (nativeAllPrimeFactor_re_pos k hk))

/-- Hence the native completed Euler cell never vanishes on `k ≥ 2`. -/
theorem nativeCompletedEulerEEP_ne_zero
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    nativeCompletedEulerEEP k ≠ 0 := by
  intro hzero
  have hre :=
    congrArg QuadraticAlgebra.re hzero
  have hpos :=
    nativeCompletedEulerEEP_re_pos k hk
  rw [hzero] at hpos
  simp at hpos

/-! ## Chirality and the available reflection symmetry -/

/-- Chirality fixes the integral scalar parameter. -/
@[simp]
theorem conj_integralEEPParameter
    (k : ℕ+) :
    Hat.conj (integralEEPParameter k) =
      integralEEPParameter k := by
  ext <;> simp [integralEEPParameter, analyticScalar]

/-- Chirality fixes the native pole factor. -/
@[simp]
theorem conj_nativePoleFactor
    (k : ℕ+) :
    Hat.conj (nativePoleFactor k) =
      nativePoleFactor k := by
  rw [show
    nativePoleFactor k =
      analyticScalar
        ((k.1 : ℝ) * ((k.1 : ℝ) - 1)) by
      ext <;> simp [analyticScalar]]
  ext <;> simp [analyticScalar, Hat.conj_mk]

/-- Chirality fixes the native Archimedean heat factor. -/
@[simp]
theorem conj_nativeArchimedeanFactor
    (k : ℕ+) :
    Hat.conj (nativeArchimedeanFactor k) =
      nativeArchimedeanFactor k := by
  exact conj_realGammaEEP (nativeHalfParameter k)

/-- Chirality fixes the all-prime scalar-line factor. -/
@[simp]
theorem conj_nativeAllPrimeFactor
    (k : ℕ+) :
    Hat.conj (nativeAllPrimeFactor k) =
      nativeAllPrimeFactor k := by
  unfold nativeAllPrimeFactor
    analyticAllPrimeEulerValue
  ext <;> simp [analyticScalar, Hat.conj_mk]

/-- Chirality fixes the complete three-factor native Fold. -/
@[simp]
theorem conj_nativeCompletedEulerEEP
    (k : ℕ+) :
    Hat.conj (nativeCompletedEulerEEP k) =
      nativeCompletedEulerEEP k := by
  rw [nativeCompletedEulerEEP_eq_fold,
    Hat.conj_mul, Hat.conj_mul]
  simp

/--
The pole component has exact critical-reflection symmetry at every native
parameter, hence in particular at the integral parameter used here.
-/
theorem nativePoleFactor_reflect
    (k : ℕ+) :
    poleReservoirFold
        (parameterReflect (integralEEPParameter k)) =
      nativePoleFactor k := by
  exact poleReservoirFold_reflect
    (integralEEPParameter k)

/-- Exact scalar coordinate of the reflected integral parameter. -/
@[simp]
theorem reflectedIntegralEEPParameter_re
    (k : ℕ+) :
    (parameterReflect (integralEEPParameter k)).re =
      1 - (k.1 : ℝ) := by
  simp [parameterReflect]

@[simp]
theorem reflectedIntegralEEPParameter_hat
    (k : ℕ+) :
    (parameterReflect (integralEEPParameter k)).im = 0 := by
  simp [parameterReflect]

/--
For `k ≥ 2`, critical reflection leaves the positive-real Gamma domain.
This is the exact reason the pole symmetry above does not promote to a
completed functional equation in the present module.
-/
theorem reflectedIntegralEEPParameter_re_neg
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    (parameterReflect (integralEEPParameter k)).re < 0 := by
  rw [reflectedIntegralEEPParameter_re]
  have hkreal : (1 : ℝ) < (k.1 : ℝ) := by
    exact_mod_cast (show 1 < k.1 by omega)
  linarith

/--
Complete honest characterization of the achieved completed Euler cell.

The theorem records positivity, scalar-line placement, chirality, and the
available pole reflection.  It intentionally contains no reflection claim
for the Gamma or all-prime factor outside the proved integral ray.
-/
theorem nativeCompletedEulerEEP_characterization
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    0 < (nativeCompletedEulerEEP k).re ∧
      (nativeCompletedEulerEEP k).im = 0 ∧
      nativeCompletedEulerEEP k ≠ 0 ∧
      Hat.conj (nativeCompletedEulerEEP k) =
        nativeCompletedEulerEEP k ∧
      poleReservoirFold
          (parameterReflect (integralEEPParameter k)) =
        nativePoleFactor k ∧
      (parameterReflect
          (integralEEPParameter k)).re < 0 :=
  ⟨nativeCompletedEulerEEP_re_pos k hk,
    nativeCompletedEulerEEP_hat k,
    nativeCompletedEulerEEP_ne_zero k hk,
    conj_nativeCompletedEulerEEP k,
    nativePoleFactor_reflect k,
    reflectedIntegralEEPParameter_re_neg k hk⟩

end

end NativeCompletedEuler
end AnalyticEEP
end HatHull
end EEPRH
