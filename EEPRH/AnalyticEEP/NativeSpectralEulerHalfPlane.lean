import EEPRH.AnalyticEEP.NativeSpectralParameterPlane
import EEPRH.AnalyticEEP.NativePositiveRealEulerEEP
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Native spectral Euler arithmetic on `Re(s) > 1`

This module evaluates the intrinsic EEP spectral parameter

`s = σ + τι`

throughout its unconditional Euler-product domain `σ > 1`.  No Mathlib
complex number, Gamma, zeta, Xi, analytic-continuation, functional-equation,
or Riemann-hypothesis API is imported.

The iterated quadratic EEP carrier itself has four real coordinates but no
canonical positive complete norm: its Hat coefficient norm is indefinite
over `ℝ`.  Analytic convergence is therefore proved in the minimal faithful
two-real-coordinate phase subring

`x + yι`,  `ι² = -1`,

equipped with the complete `ℓ¹` norm `|x| + |y|`.  A proved ring embedding
then transports every value into the phase-scalar line of
`NativeSpectralParameterPlane.ParameterPlane`.

For `n > 0`,

`n^{-s} = n^{-σ}(cos(τ log n) - ι sin(τ log n))`.

We prove complete multiplicativity, absolute summability for `σ > 1`, the
all-natural Dirichlet sum, the finite and infinite Euler product, convergence
in both the faithful phase model and the four-coordinate EEP carrier,
conjugation under `τ ↦ -τ`, and exact agreement with the existing
positive-real EEP Euler value at `τ = 0`.

Nothing in this file defines or claims continuation outside `σ > 1`.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeSpectralEulerHalfPlane

open scoped BigOperators Topology QuadraticAlgebra ENNReal
open Filter
open NativeEuler

noncomputable section

/-! ## A minimal complete native phase ring -/

/-- Algebraic two-coordinate phase carrier with relation `ι² = -1`. -/
abbrev RawPhase :=
  QuadraticAlgebra ℝ (-1 : ℝ) 0

/--
The same algebra with the `ℓ¹` topology transported from two real
coordinates.  `WithLp` is used only as a type-level norm wrapper.
-/
def PhaseScalar :=
  WithLp 1 RawPhase

/-- Forget the `ℓ¹` wrapper. -/
def phaseToRaw : PhaseScalar ≃ RawPhase :=
  WithLp.equiv 1 RawPhase

noncomputable instance phaseScalarCommRing :
    CommRing PhaseScalar :=
  Equiv.commRing phaseToRaw

/-- The transported ring equivalence to the raw quadratic phase algebra. -/
def phaseRingEquiv : PhaseScalar ≃+* RawPhase where
  toFun := phaseToRaw
  invFun := phaseToRaw.symm
  left_inv := phaseToRaw.left_inv
  right_inv := phaseToRaw.right_inv
  map_add' := by intros; rfl
  map_mul' := by intros; rfl

/-- Coordinate constructor `x + yι`. -/
def phaseMk (x y : ℝ) : PhaseScalar :=
  phaseToRaw.symm ⟨x, y⟩

/-- Real phase coordinate. -/
def phaseRe (value : PhaseScalar) : ℝ :=
  (phaseToRaw value).re

/-- Imaginary phase coordinate. -/
def phaseIm (value : PhaseScalar) : ℝ :=
  (phaseToRaw value).im

@[simp]
theorem phaseRe_mk (x y : ℝ) :
    phaseRe (phaseMk x y) = x :=
  rfl

@[simp]
theorem phaseIm_mk (x y : ℝ) :
    phaseIm (phaseMk x y) = y :=
  rfl

/-- Every phase scalar has a unique two-real-coordinate normal form. -/
theorem eq_phaseMk_coordinates
    (value : PhaseScalar) :
    value = phaseMk (phaseRe value) (phaseIm value) := by
  apply phaseRingEquiv.injective
  rfl

@[simp]
theorem phaseMk_zero :
    phaseMk 0 0 = 0 := by
  apply phaseToRaw.injective
  rfl

@[simp]
theorem phaseMk_one :
    phaseMk 1 0 = 1 := by
  apply phaseToRaw.injective
  rfl

@[simp]
theorem phaseMk_add
    (a b c d : ℝ) :
    phaseMk a b + phaseMk c d =
      phaseMk (a + c) (b + d) := by
  apply phaseToRaw.injective
  rfl

@[simp]
theorem phaseMk_neg
    (a b : ℝ) :
    -phaseMk a b = phaseMk (-a) (-b) := by
  apply phaseToRaw.injective
  rfl

@[simp]
theorem phaseMk_mul
    (a b c d : ℝ) :
    phaseMk a b * phaseMk c d =
      phaseMk (a * c - b * d) (a * d + b * c) := by
  apply phaseRingEquiv.injective
  rw [map_mul]
  change
    (⟨a, b⟩ : RawPhase) * ⟨c, d⟩ =
      ⟨a * c - b * d, a * d + b * c⟩
  ext <;> simp <;> ring

/-- The additive-coordinate equivalence to the complete real `ℓ¹` product. -/
noncomputable def phaseAddEquivPair :
    PhaseScalar ≃+ WithLp 1 (ℝ × ℝ) :=
  phaseRingEquiv.toAddEquiv |>.trans
    { toFun := fun value : RawPhase =>
        WithLp.toLp 1 (value.re, value.im)
      invFun := fun value =>
        ⟨(WithLp.ofLp value).1, (WithLp.ofLp value).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }

@[simp]
theorem phaseAddEquivPair_fst
    (value : PhaseScalar) :
    (phaseAddEquivPair value).fst = phaseRe value :=
  rfl

@[simp]
theorem phaseAddEquivPair_snd
    (value : PhaseScalar) :
    (phaseAddEquivPair value).snd = phaseIm value :=
  rfl

noncomputable instance phaseScalarNormedAddCommGroup :
    NormedAddCommGroup PhaseScalar :=
  NormedAddCommGroup.induced
    PhaseScalar
    (WithLp 1 (ℝ × ℝ))
    phaseAddEquivPair
    phaseAddEquivPair.injective

/-- The native phase norm is exactly the `ℓ¹` norm of its two coordinates. -/
theorem phaseNorm_eq
    (value : PhaseScalar) :
    ‖value‖ = |phaseRe value| + |phaseIm value| := by
  change
    ‖phaseAddEquivPair value‖ =
      |(phaseToRaw value).re| + |(phaseToRaw value).im|
  rw [WithLp.prod_norm_eq_of_L1]
  simp [phaseAddEquivPair, phaseRingEquiv, phaseToRaw]

@[simp]
theorem phaseRe_zero :
    phaseRe 0 = 0 := by
  change (phaseRingEquiv 0).re = 0
  simp

@[simp]
theorem phaseIm_zero :
    phaseIm 0 = 0 := by
  change (phaseRingEquiv 0).im = 0
  simp

@[simp]
theorem phaseRe_one :
    phaseRe 1 = 1 := by
  change (phaseRingEquiv 1).re = 1
  simp

@[simp]
theorem phaseIm_one :
    phaseIm 1 = 0 := by
  change (phaseRingEquiv 1).im = 0
  simp

@[simp]
theorem phaseRe_add
    (left right : PhaseScalar) :
    phaseRe (left + right) =
      phaseRe left + phaseRe right := by
  change
    (phaseRingEquiv (left + right)).re =
      (phaseRingEquiv left).re + (phaseRingEquiv right).re
  simp

@[simp]
theorem phaseIm_add
    (left right : PhaseScalar) :
    phaseIm (left + right) =
      phaseIm left + phaseIm right := by
  change
    (phaseRingEquiv (left + right)).im =
      (phaseRingEquiv left).im + (phaseRingEquiv right).im
  simp

@[simp]
theorem phaseRe_mul
    (left right : PhaseScalar) :
    phaseRe (left * right) =
      phaseRe left * phaseRe right -
        phaseIm left * phaseIm right := by
  change
    (phaseRingEquiv (left * right)).re =
      (phaseRingEquiv left).re * (phaseRingEquiv right).re -
        (phaseRingEquiv left).im * (phaseRingEquiv right).im
  rw [map_mul]
  simp [sub_eq_add_neg]

@[simp]
theorem phaseIm_mul
    (left right : PhaseScalar) :
    phaseIm (left * right) =
      phaseRe left * phaseIm right +
        phaseIm left * phaseRe right := by
  change
    (phaseRingEquiv (left * right)).im =
      (phaseRingEquiv left).re * (phaseRingEquiv right).im +
        (phaseRingEquiv left).im * (phaseRingEquiv right).re
  simp

noncomputable instance phaseScalarNormedCommRing :
    NormedCommRing PhaseScalar where
  __ := phaseScalarCommRing
  __ := phaseScalarNormedAddCommGroup
  norm_mul_le left right := by
    rw [phaseNorm_eq, phaseNorm_eq, phaseNorm_eq]
    rw [phaseRe_mul, phaseIm_mul]
    show
      |phaseRe left * phaseRe right -
            phaseIm left * phaseIm right| +
          |phaseRe left * phaseIm right +
            phaseIm left * phaseRe right| ≤
        (|phaseRe left| + |phaseIm left|) *
          (|phaseRe right| + |phaseIm right|)
    calc
      _ ≤
          (|phaseRe left * phaseRe right| +
              |phaseIm left * phaseIm right|) +
            (|phaseRe left * phaseIm right| +
              |phaseIm left * phaseRe right|) := by
        gcongr
        · exact abs_sub _ _
        · exact abs_add_le _ _
      _ =
          (|phaseRe left| + |phaseIm left|) *
            (|phaseRe right| + |phaseIm right|) := by
        simp only [abs_mul]
        ring

/-- The `ℓ¹` phase ring is complete because its two real coordinates are. -/
noncomputable def phaseIsometryEquivPair :
    PhaseScalar ≃ᵢ WithLp 1 (ℝ × ℝ) where
  toEquiv := phaseAddEquivPair
  isometry_toFun :=
    AddMonoidHomClass.isometry_of_norm
      phaseAddEquivPair
      (fun _ => rfl)

noncomputable instance phaseScalarCompleteSpace :
    CompleteSpace PhaseScalar :=
  completeSpace_congr
      phaseIsometryEquivPair.isometry.isUniformEmbedding |>.mpr
    inferInstance

/-! ## Transport into the four-coordinate EEP parameter plane -/

open NativeSpectralParameterPlane

/-- Faithful phase-scalar embedding into the intrinsic four-coordinate EEP plane. -/
def phaseToEEP (value : PhaseScalar) : ParameterPlane :=
  mk4 (phaseRe value) 0 (phaseIm value) 0

/-- The phase embedding is injective. -/
theorem phaseToEEP_injective :
    Function.Injective phaseToEEP := by
  intro left right heq
  apply phaseToRaw.injective
  apply QuadraticAlgebra.ext
  · exact congrArg coord00 heq
  · exact congrArg coord10 heq

@[simp]
theorem phaseToEEP_mk
    (x y : ℝ) :
    phaseToEEP (phaseMk x y) =
      mk4 x 0 y 0 :=
  rfl

@[simp]
theorem phaseToEEP_zero :
    phaseToEEP 0 = 0 := by
  ext <;> simp [phaseToEEP, mk4]

@[simp]
theorem phaseToEEP_one :
    phaseToEEP 1 = 1 := by
  ext <;> simp [phaseToEEP, mk4]

@[simp]
theorem phaseToEEP_add
    (left right : PhaseScalar) :
    phaseToEEP (left + right) =
      phaseToEEP left + phaseToEEP right := by
  ext <;> simp [phaseToEEP, mk4]

@[simp]
theorem phaseToEEP_mul
    (left right : PhaseScalar) :
    phaseToEEP (left * right) =
      fold (phaseToEEP left) (phaseToEEP right) := by
  ext <;> simp [phaseToEEP, mk4, fold] <;> ring

/-- The faithful transport bundled as a ring homomorphism. -/
def phaseToEEPHom : PhaseScalar →+* ParameterPlane where
  toFun := phaseToEEP
  map_zero' := phaseToEEP_zero
  map_one' := phaseToEEP_one
  map_add' := phaseToEEP_add
  map_mul' := by
    intro left right
    rw [phaseToEEP_mul]
    rfl

/-! ## Phase conjugation -/

/-- Native phase conjugation, independent of Hat chirality. -/
def phaseConjScalar (value : PhaseScalar) : PhaseScalar :=
  phaseMk (phaseRe value) (-phaseIm value)

@[simp]
theorem phaseConjScalar_mk
    (x y : ℝ) :
    phaseConjScalar (phaseMk x y) =
      phaseMk x (-y) :=
  rfl

@[simp]
theorem phaseConjScalar_phaseConjScalar
    (value : PhaseScalar) :
    phaseConjScalar (phaseConjScalar value) = value := by
  rw [eq_phaseMk_coordinates value]
  simp

@[simp]
theorem phaseConjScalar_add
    (left right : PhaseScalar) :
    phaseConjScalar (left + right) =
      phaseConjScalar left + phaseConjScalar right := by
  rw [eq_phaseMk_coordinates left,
    eq_phaseMk_coordinates right]
  simp
  congr 1
  ring

@[simp]
theorem phaseConjScalar_mul
    (left right : PhaseScalar) :
    phaseConjScalar (left * right) =
      phaseConjScalar left * phaseConjScalar right := by
  rw [eq_phaseMk_coordinates left,
    eq_phaseMk_coordinates right]
  simp
  congr 1 <;> ring

/-- Phase conjugation as an additive equivalence. -/
def phaseConjAddEquiv : PhaseScalar ≃+ PhaseScalar where
  toFun := phaseConjScalar
  invFun := phaseConjScalar
  left_inv := phaseConjScalar_phaseConjScalar
  right_inv := phaseConjScalar_phaseConjScalar
  map_add' := phaseConjScalar_add

@[simp]
theorem phaseConjAddEquiv_apply
    (value : PhaseScalar) :
    phaseConjAddEquiv value =
      phaseConjScalar value :=
  rfl

@[simp]
theorem phaseNorm_conj
    (value : PhaseScalar) :
    ‖phaseConjScalar value‖ = ‖value‖ := by
  simp [phaseNorm_eq, phaseConjScalar]

/-- Phase conjugation is an isometry and hence commutes with convergent sums. -/
theorem phaseConj_isometry :
    Isometry phaseConjScalar :=
  AddMonoidHomClass.isometry_of_norm
    phaseConjAddEquiv
    phaseNorm_conj

@[simp]
theorem phaseToEEP_conj
    (value : PhaseScalar) :
    phaseToEEP (phaseConjScalar value) =
      phaseConj (phaseToEEP value) := by
  ext <;> simp [phaseToEEP, phaseConjScalar, phaseConj, mk4]

/-! ## Intrinsic spectral inverse powers -/

open NativePositiveRealEuler

/--
The native spectral inverse-power arithmetic.

The explicit zero branch ensures the completely multiplicative convention
at `0`; on positive naturals this is exactly
`n^{-σ}(cos(τ log n) - ι sin(τ log n))`.
-/
def spectralPowerTerm
    (σ τ : ℝ)
    (value : ℕ) : PhaseScalar :=
  if value = 0 then 0
  else
    let magnitude := realPowerTerm σ value
    let angle := τ * Real.log value
    phaseMk
      (magnitude * Real.cos angle)
      (-(magnitude * Real.sin angle))

@[simp]
theorem spectralPowerTerm_zero
    (σ τ : ℝ) :
    spectralPowerTerm σ τ 0 = 0 := by
  simp [spectralPowerTerm]

@[simp]
theorem spectralPowerTerm_one
    (σ τ : ℝ) :
    spectralPowerTerm σ τ 1 = 1 := by
  simp [spectralPowerTerm, realPowerTerm]

/-- Native spectral inverse powers are completely multiplicative. -/
theorem spectralPowerTerm_mul
    (σ τ : ℝ)
    (left right : ℕ) :
    spectralPowerTerm σ τ (left * right) =
      spectralPowerTerm σ τ left *
        spectralPowerTerm σ τ right := by
  rcases eq_or_ne left 0 with rfl | hleft
  · simp
  rcases eq_or_ne right 0 with rfl | hright
  · simp
  have hmul : left * right ≠ 0 :=
    Nat.mul_ne_zero hleft hright
  have hleftR : (left : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hleft
  have hrightR : (right : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hright
  simp only [spectralPowerTerm, if_neg hleft,
    if_neg hright, if_neg hmul]
  rw [realPowerTerm_mul]
  rw [Nat.cast_mul, Real.log_mul hleftR hrightR]
  have hangle :
      τ * (Real.log left + Real.log right) =
        τ * Real.log left + τ * Real.log right := by
    ring
  rw [hangle, Real.cos_add, Real.sin_add, phaseMk_mul]
  congr 1 <;> ring

/-- The spectral norm is bounded by twice the positive-real magnitude. -/
theorem norm_spectralPowerTerm_le
    (σ τ : ℝ)
    (value : ℕ) :
    ‖spectralPowerTerm σ τ value‖ ≤
      2 * realPowerTerm σ value := by
  rcases eq_or_ne value 0 with rfl | hvalue
  · have hnonneg := realPowerTerm_nonneg σ 0
    simpa using
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hnonneg)
  simp only [spectralPowerTerm, if_neg hvalue]
  rw [phaseNorm_eq]
  simp only [phaseRe_mk, phaseIm_mk, abs_neg, abs_mul]
  have hmagnitude :
      0 ≤ realPowerTerm σ value :=
    realPowerTerm_nonneg σ value
  rw [abs_of_nonneg hmagnitude]
  nlinarith [Real.abs_cos_le_one (τ * Real.log value),
    Real.abs_sin_le_one (τ * Real.log value)]

/-- Absolute summability on the full native half-plane `σ > 1`. -/
theorem spectralPowerTerm_norm_summable
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    Summable
      (fun value : ℕ =>
        ‖spectralPowerTerm σ τ value‖) := by
  apply Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _)
    (fun value => norm_spectralPowerTerm_le σ τ value)
  exact (realPowerTerm_summable hσ).mul_left 2

/-- Convergence of the native spectral Dirichlet series. -/
theorem spectralPowerTerm_summable
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    Summable (spectralPowerTerm σ τ) :=
  Summable.of_norm (spectralPowerTerm_norm_summable hσ)

/-- Reversing the native phase coordinate conjugates every inverse power. -/
theorem spectralPowerTerm_neg_phase
    (σ τ : ℝ)
    (value : ℕ) :
    spectralPowerTerm σ (-τ) value =
      phaseConjScalar (spectralPowerTerm σ τ value) := by
  rcases eq_or_ne value 0 with rfl | hvalue
  · simp [phaseConjScalar]
  simp only [spectralPowerTerm, if_neg hvalue]
  rw [neg_mul, Real.cos_neg, Real.sin_neg]
  simp [phaseConjScalar]

/-! ## Dirichlet value and Euler product -/

/-- The intrinsic all-natural Dirichlet value on `σ > 1`. -/
def spectralAllNaturalValue
    (σ τ : ℝ) : PhaseScalar :=
  ∑' value : ℕ, spectralPowerTerm σ τ value

/-- One intrinsic prime-power Euler cell. -/
def spectralEulerFactor
    (prime : PrimeIndex)
    (σ τ : ℝ) : PhaseScalar :=
  ∑' exponent : ℕ,
    spectralPowerTerm σ τ (prime.1 ^ exponent)

/-- Every local prime-power cell converges absolutely. -/
theorem spectralEulerFactor_summable
    (prime : PrimeIndex)
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    Summable
      (fun exponent : ℕ =>
        spectralPowerTerm σ τ
          (prime.1 ^ exponent)) :=
  (spectralPowerTerm_summable hσ).comp_injective
    (Nat.pow_right_injective prime.2.one_lt)

/-- Finite native spectral Euler product over an arbitrary prime set. -/
def spectralFiniteEulerProduct
    (primes : Finset PrimeIndex)
    (σ τ : ℝ) : PhaseScalar :=
  ∏ prime ∈ primes,
    spectralEulerFactor prime σ τ

/-- Finite prime product below a natural cutoff. -/
def spectralFiniteEulerProductBelow
    (cutoff : ℕ)
    (σ τ : ℝ) : PhaseScalar :=
  ∏ prime ∈ cutoff.primesBelow,
    ∑' exponent : ℕ,
      spectralPowerTerm σ τ (prime ^ exponent)

/--
Generic unique-factorization Euler-product convergence in the faithful
native phase ring.
-/
theorem spectralFiniteEulerProductBelow_tendsto
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    Tendsto
      (fun cutoff : ℕ =>
        spectralFiniteEulerProductBelow cutoff σ τ)
      atTop
      (𝓝 (spectralAllNaturalValue σ τ)) := by
  simpa [spectralFiniteEulerProductBelow,
    spectralAllNaturalValue] using
      (EulerProduct.eulerProduct
        (f := spectralPowerTerm σ τ)
        (spectralPowerTerm_one σ τ)
        (fun {_ _} _ =>
          spectralPowerTerm_mul σ τ _ _)
        (spectralPowerTerm_norm_summable hσ)
        (spectralPowerTerm_zero σ τ))

/-- Enumeration-independent all-prime product theorem. -/
theorem spectralEulerFactors_hasProd
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    HasProd
      (fun prime : PrimeIndex =>
        spectralEulerFactor prime σ τ)
      (spectralAllNaturalValue σ τ) := by
  simpa [spectralEulerFactor,
    spectralAllNaturalValue] using
      (EulerProduct.eulerProduct_hasProd
        (f := spectralPowerTerm σ τ)
        (spectralPowerTerm_one σ τ)
        (fun {_ _} _ =>
          spectralPowerTerm_mul σ τ _ _)
        (spectralPowerTerm_norm_summable hσ)
        (spectralPowerTerm_zero σ τ))

/-! ## Conjugation of completed values -/

/-- The complete Dirichlet value respects the native phase involution. -/
theorem spectralAllNaturalValue_neg_phase
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    spectralAllNaturalValue σ (-τ) =
      phaseConjScalar
        (spectralAllNaturalValue σ τ) := by
  have hsource :=
    (spectralPowerTerm_summable
      (τ := τ) hσ).hasSum
  have hmapped :=
    hsource.map phaseConjAddEquiv
      phaseConj_isometry.continuous
  have htarget :=
    (spectralPowerTerm_summable
      (τ := -τ) hσ).hasSum
  have hmapped' :
      HasSum
        (spectralPowerTerm σ (-τ))
        (phaseConjScalar
          (spectralAllNaturalValue σ τ)) := by
    simpa [Function.comp_def, phaseConjAddEquiv,
      spectralAllNaturalValue,
      ← spectralPowerTerm_neg_phase] using hmapped
  exact htarget.unique hmapped'

/-! ## Transported four-coordinate EEP convergence -/

/--
Coordinatewise convergence native to the four-real-coordinate parameter
plane.  No unrelated topology is imposed on the full Hat coefficient ring.
-/
structure ParameterPlaneTendsto
    (sequence : ℕ → ParameterPlane)
    (limit : ParameterPlane) : Prop where
  coord00 :
    Tendsto (fun n => coord00 (sequence n))
      atTop (𝓝 (coord00 limit))
  coord01 :
    Tendsto (fun n => coord01 (sequence n))
      atTop (𝓝 (coord01 limit))
  coord10 :
    Tendsto (fun n => coord10 (sequence n))
      atTop (𝓝 (coord10 limit))
  coord11 :
    Tendsto (fun n => coord11 (sequence n))
      atTop (𝓝 (coord11 limit))

/-- Completed spectral value transported into the native EEP parameter plane. -/
def spectralEEPValue
    (σ τ : ℝ) : ParameterPlane :=
  phaseToEEP (spectralAllNaturalValue σ τ)

/-- Cutoff spectral Euler product transported into the EEP parameter plane. -/
def spectralEEPFiniteProductBelow
    (cutoff : ℕ)
    (σ τ : ℝ) : ParameterPlane :=
  phaseToEEP
    (spectralFiniteEulerProductBelow cutoff σ τ)

/-- Faithful phase convergence gives four-coordinate EEP convergence. -/
theorem spectralEEPFiniteProductBelow_tendsto
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    ParameterPlaneTendsto
      (fun cutoff =>
        spectralEEPFiniteProductBelow cutoff σ τ)
      (spectralEEPValue σ τ) := by
  have h :=
    spectralFiniteEulerProductBelow_tendsto
      (τ := τ) hσ
  have hpair :
      Tendsto
        (fun cutoff =>
          phaseAddEquivPair
            (spectralFiniteEulerProductBelow cutoff σ τ))
        atTop
        (𝓝
          (phaseAddEquivPair
            (spectralAllNaturalValue σ τ))) :=
    phaseIsometryEquivPair.continuous.tendsto _ |>.comp h
  constructor
  · simpa [Function.comp_def,
      spectralEEPFiniteProductBelow,
      spectralEEPValue, phaseToEEP] using
      ((WithLp.continuous_fst 1 ℝ ℝ).tendsto _ |>.comp hpair)
  · simp [spectralEEPFiniteProductBelow,
      spectralEEPValue, phaseToEEP]
  · simpa [Function.comp_def,
      spectralEEPFiniteProductBelow,
      spectralEEPValue, phaseToEEP] using
      ((WithLp.continuous_snd 1 ℝ ℝ).tendsto _ |>.comp hpair)
  · simp [spectralEEPFiniteProductBelow,
      spectralEEPValue, phaseToEEP]

/-- Conjugation in the EEP plane is exactly phase reversal. -/
theorem spectralEEPValue_neg_phase
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    spectralEEPValue σ (-τ) =
      phaseConj (spectralEEPValue σ τ) := by
  rw [spectralEEPValue,
    spectralAllNaturalValue_neg_phase hσ,
    phaseToEEP_conj]
  rfl

/-! ## Exact agreement with the positive-real EEP Euler value -/

/-- Embed one real magnitude on the native phase scalar line. -/
def realToPhaseHom : ℝ →+* PhaseScalar where
  toFun := fun value => phaseMk value 0
  map_zero' := phaseMk_zero
  map_one' := phaseMk_one
  map_add' := by intros; simp
  map_mul' := by intros; simp

@[simp]
theorem realToPhaseHom_apply
    (value : ℝ) :
    realToPhaseHom value = phaseMk value 0 :=
  rfl

@[simp]
theorem norm_realToPhase
    (value : ℝ) :
    ‖realToPhaseHom value‖ = ‖value‖ := by
  rw [phaseNorm_eq]
  simp [realToPhaseHom, Real.norm_eq_abs]

/-- The real scalar-line embedding is an isometry. -/
theorem realToPhase_isometry :
    Isometry realToPhaseHom :=
  AddMonoidHomClass.isometry_of_norm
    realToPhaseHom
    norm_realToPhase

/-- At zero phase, each native spectral term is the positive-real term. -/
theorem spectralPowerTerm_zero_phase
    {σ : ℝ}
    (hσ : 1 < σ)
    (value : ℕ) :
    spectralPowerTerm σ 0 value =
      realToPhaseHom (realPowerTerm σ value) := by
  rcases eq_or_ne value 0 with rfl | hvalue
  · simp [spectralPowerTerm, realToPhaseHom,
      realPowerTerm_zero hσ]
  · simp [spectralPowerTerm, hvalue, realToPhaseHom]

/-- Exact completed-value agreement at `τ = 0`. -/
theorem spectralAllNaturalValue_zero_phase
    {σ : ℝ}
    (hσ : 1 < σ) :
    spectralAllNaturalValue σ 0 =
      realToPhaseHom (realAllPrimeEulerValue σ) := by
  have hreal :=
    (realPowerTerm_summable hσ).hasSum
  have hmapped :=
    hreal.map realToPhaseHom
      realToPhase_isometry.continuous
  have hspectral :=
    (spectralPowerTerm_summable
      (τ := 0) hσ).hasSum
  have hmapped' :
      HasSum
        (spectralPowerTerm σ 0)
        (realToPhaseHom
          (realAllPrimeEulerValue σ)) := by
    have hfunction :
        (realToPhaseHom ∘ realPowerTerm σ) =
          spectralPowerTerm σ 0 := by
      funext value
      exact
        (spectralPowerTerm_zero_phase
          hσ value).symm
    rw [hfunction] at hmapped
    simpa only [realAllPrimeEulerValue] using hmapped
  exact hspectral.unique hmapped'

/--
At zero phase the four-coordinate value is precisely the outer embedding of
the previously proved positive-real Hat Euler value.
-/
theorem spectralEEPValue_zero_phase
    {σ : ℝ}
    (hσ : 1 < σ) :
    spectralEEPValue σ 0 =
      hatEmbed
        (NativePositiveRealEuler.analyticAllPrimeEulerValue σ) := by
  rw [spectralEEPValue,
    spectralAllNaturalValue_zero_phase hσ]
  ext <;> simp [phaseToEEP, realToPhaseHom,
    NativePositiveRealEuler.analyticAllPrimeEulerValue,
    NativeAnalyticEuler.analyticScalar, hatEmbed, mk4]

/-!
## Exact boundary

The construction proves a genuinely native spectral Euler product only for
`σ > 1`.  The generic Euler-product theorem provides convergence and exact
factorization there.  This module deliberately does not assert nonvanishing:
that requires an additional inverse-product or logarithmic-product argument
in the new `ℓ¹` phase ring and is not a consequence of `HasProd` alone.

No value outside `σ > 1`, analytic continuation, functional equation,
critical-line statement, Xi function, or Riemann-hypothesis conclusion is
defined or assumed here.
-/

end

end NativeSpectralEulerHalfPlane
end AnalyticEEP
end HatHull
end EEPRH
