import EEPRH.AnalyticEEP.NativeSpectralEulerNonvanishing
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Native spectral Euler multiplication operator

This module realizes the native EEP phase value on `σ > 1` as an actual
bounded operator on a two-real-coordinate Hilbert carrier.

For a native phase scalar `z = a + bι`, multiplication is the real matrix

`[[a, -b], [b, a]]`.

The construction never passes through Mathlib's complex numbers.  We prove:

* exact compatibility with native phase multiplication;
* an explicit norm-square identity and boundedness;
* composition and identity laws;
* invertibility using the native Möbius inverse;
* adjoint equals native phase conjugation;
* `τ ↦ -τ` covariance of the completed Euler operator;
* an exact criterion for when the operator is genuinely non-scalar.

No Gamma, zeta, Xi, analytic continuation, critical-line, or RH API occurs
in this file.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeSpectralEulerOperator

open scoped BigOperators Topology RealInnerProductSpace
open NativeSpectralEulerHalfPlane
open NativeSpectralEulerNonvanishing

noncomputable section

/-! ## The genuine two-real-coordinate phase Hilbert carrier -/

/-- Native two-real-coordinate Hilbert realization of one EEP phase cell. -/
abbrev PhaseHilbert :=
  EuclideanSpace ℝ (Fin 2)

/-- Construct a phase Hilbert vector from its two native coordinates. -/
def phaseHilbertMk
    (realPart imagPart : ℝ) : PhaseHilbert :=
  WithLp.toLp 2 ![realPart, imagPart]

/-- First native Hilbert coordinate. -/
def phaseHilbertRe
    (state : PhaseHilbert) : ℝ :=
  WithLp.ofLp state 0

/-- Second native Hilbert coordinate. -/
def phaseHilbertIm
    (state : PhaseHilbert) : ℝ :=
  WithLp.ofLp state 1

@[simp]
theorem phaseHilbertRe_mk
    (realPart imagPart : ℝ) :
    phaseHilbertRe
        (phaseHilbertMk realPart imagPart) =
      realPart := by
  simp [phaseHilbertRe, phaseHilbertMk]

@[simp]
theorem phaseHilbertIm_mk
    (realPart imagPart : ℝ) :
    phaseHilbertIm
        (phaseHilbertMk realPart imagPart) =
      imagPart := by
  simp [phaseHilbertIm, phaseHilbertMk]

@[simp]
theorem phaseHilbertRe_zero :
    phaseHilbertRe 0 = 0 := by
  simp [phaseHilbertRe]

@[simp]
theorem phaseHilbertIm_zero :
    phaseHilbertIm 0 = 0 := by
  simp [phaseHilbertIm]

@[simp]
theorem phaseHilbertRe_add
    (left right : PhaseHilbert) :
    phaseHilbertRe (left + right) =
      phaseHilbertRe left + phaseHilbertRe right := by
  simp [phaseHilbertRe]

@[simp]
theorem phaseHilbertIm_add
    (left right : PhaseHilbert) :
    phaseHilbertIm (left + right) =
      phaseHilbertIm left + phaseHilbertIm right := by
  simp [phaseHilbertIm]

@[simp]
theorem phaseHilbertRe_smul
    (scalar : ℝ)
    (state : PhaseHilbert) :
    phaseHilbertRe (scalar • state) =
      scalar * phaseHilbertRe state := by
  simp [phaseHilbertRe]

@[simp]
theorem phaseHilbertIm_smul
    (scalar : ℝ)
    (state : PhaseHilbert) :
    phaseHilbertIm (scalar • state) =
      scalar * phaseHilbertIm state := by
  simp [phaseHilbertIm]

/-- Native two-coordinate extensionality. -/
theorem phaseHilbert_ext
    {left right : PhaseHilbert}
    (hreal :
      phaseHilbertRe left =
        phaseHilbertRe right)
    (himag :
      phaseHilbertIm left =
        phaseHilbertIm right) :
    left = right := by
  apply PiLp.ext
  intro coordinate
  fin_cases coordinate
  · exact hreal
  · exact himag

/-- Every phase Hilbert state has its unique two-coordinate normal form. -/
theorem eq_phaseHilbertMk_coordinates
    (state : PhaseHilbert) :
    state =
      phaseHilbertMk
        (phaseHilbertRe state)
        (phaseHilbertIm state) := by
  apply phaseHilbert_ext <;> simp

/-- Exact Euclidean pairing in native coordinates. -/
theorem inner_phaseHilbertMk
    (a b c d : ℝ) :
    inner ℝ
        (phaseHilbertMk a b)
        (phaseHilbertMk c d) =
      a * c + b * d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [phaseHilbertMk, RCLike.inner_apply]
  ring

/-- Faithful Hilbert representative of a native phase scalar. -/
def phaseScalarState
    (value : PhaseScalar) : PhaseHilbert :=
  phaseHilbertMk
    (phaseRe value)
    (phaseIm value)

/-- Read a native phase scalar from a Hilbert representative. -/
def phaseScalarOfState
    (state : PhaseHilbert) : PhaseScalar :=
  phaseMk
    (phaseHilbertRe state)
    (phaseHilbertIm state)

@[simp]
theorem phaseScalarOfState_state
    (value : PhaseScalar) :
    phaseScalarOfState
        (phaseScalarState value) =
      value := by
  rw [eq_phaseMk_coordinates value]
  simp [phaseScalarOfState, phaseScalarState]

@[simp]
theorem phaseScalarState_ofState
    (state : PhaseHilbert) :
    phaseScalarState
        (phaseScalarOfState state) =
      state := by
  rw [eq_phaseHilbertMk_coordinates state]
  simp [phaseScalarOfState, phaseScalarState]

/-! ## Bounded multiplication by a native phase scalar -/

/-- Real-linear multiplication by one native EEP phase scalar. -/
def phaseMultiplicationLinear
    (value : PhaseScalar) :
    PhaseHilbert →ₗ[ℝ] PhaseHilbert where
  toFun state :=
    phaseHilbertMk
      (phaseRe value * phaseHilbertRe state -
        phaseIm value * phaseHilbertIm state)
      (phaseIm value * phaseHilbertRe state +
        phaseRe value * phaseHilbertIm state)
  map_add' := by
    intro left right
    apply phaseHilbert_ext <;> simp
    <;> ring
  map_smul' := by
    intro scalar state
    apply phaseHilbert_ext <;> simp
    <;> ring

@[simp]
theorem phaseMultiplicationLinear_apply
    (value : PhaseScalar)
    (state : PhaseHilbert) :
    phaseMultiplicationLinear value state =
      phaseHilbertMk
        (phaseRe value * phaseHilbertRe state -
          phaseIm value * phaseHilbertIm state)
        (phaseIm value * phaseHilbertRe state +
          phaseRe value * phaseHilbertIm state) :=
  rfl

/--
The genuine bounded multiplication operator.  Continuity is obtained from
the finite-dimensional native two-real-coordinate carrier.
-/
def phaseMultiplicationOperator
    (value : PhaseScalar) :
    PhaseHilbert →L[ℝ] PhaseHilbert :=
  (phaseMultiplicationLinear value).toContinuousLinearMap

@[simp]
theorem phaseMultiplicationOperator_apply
    (value : PhaseScalar)
    (state : PhaseHilbert) :
    phaseMultiplicationOperator value state =
      phaseHilbertMk
        (phaseRe value * phaseHilbertRe state -
          phaseIm value * phaseHilbertIm state)
        (phaseIm value * phaseHilbertRe state +
          phaseRe value * phaseHilbertIm state) :=
  rfl

/-- Operator action is exactly native phase multiplication. -/
theorem phaseMultiplicationOperator_scalarState
    (left right : PhaseScalar) :
    phaseMultiplicationOperator left
        (phaseScalarState right) =
      phaseScalarState (left * right) := by
  apply phaseHilbert_ext <;>
    simp [phaseMultiplicationOperator,
      phaseMultiplicationLinear, phaseScalarState]
  <;> ring

/-- Composition is native phase multiplication on every Hilbert state. -/
theorem phaseMultiplicationOperator_mul
    (left right : PhaseScalar)
    (state : PhaseHilbert) :
    phaseMultiplicationOperator left
        (phaseMultiplicationOperator right state) =
      phaseMultiplicationOperator
        (left * right) state := by
  apply phaseHilbert_ext <;>
    simp [phaseMultiplicationOperator]
  <;> ring

/-- Multiplication by the native unit is the identity. -/
theorem phaseMultiplicationOperator_one :
    phaseMultiplicationOperator (1 : PhaseScalar) =
      ContinuousLinearMap.id ℝ PhaseHilbert := by
  apply ContinuousLinearMap.ext
  intro state
  apply phaseHilbert_ext <;>
    simp [phaseMultiplicationOperator]

/-- Exact norm-square transport under native phase multiplication. -/
theorem norm_phaseMultiplicationOperator_sq
    (value : PhaseScalar)
    (state : PhaseHilbert) :
    ‖phaseMultiplicationOperator value state‖ ^ 2 =
      (phaseRe value ^ 2 + phaseIm value ^ 2) *
        ‖state‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  rw [eq_phaseHilbertMk_coordinates state]
  simp only [phaseMultiplicationOperator_apply,
    phaseHilbertRe_mk, phaseHilbertIm_mk]
  repeat rw [inner_phaseHilbertMk]
  ring

/-- Native Euclidean modulus of one phase scalar. -/
def phaseEuclideanModulus
    (value : PhaseScalar) : ℝ :=
  Real.sqrt
    (phaseRe value ^ 2 +
      phaseIm value ^ 2)

theorem phaseEuclideanModulus_nonneg
    (value : PhaseScalar) :
    0 ≤ phaseEuclideanModulus value :=
  Real.sqrt_nonneg _

/-- Exact norm scaling, not merely boundedness. -/
theorem norm_phaseMultiplicationOperator_apply
    (value : PhaseScalar)
    (state : PhaseHilbert) :
    ‖phaseMultiplicationOperator value state‖ =
      phaseEuclideanModulus value * ‖state‖ := by
  apply
    (sq_eq_sq₀
      (norm_nonneg _)
      (mul_nonneg
        (phaseEuclideanModulus_nonneg value)
        (norm_nonneg _))).mp
  rw [norm_phaseMultiplicationOperator_sq,
    mul_pow, phaseEuclideanModulus]
  congr 1
  exact
    (Real.sq_sqrt
      (add_nonneg
        (sq_nonneg (phaseRe value))
        (sq_nonneg (phaseIm value)))).symm

/-- Exact operator norm of native phase multiplication. -/
theorem norm_phaseMultiplicationOperator
    (value : PhaseScalar) :
    ‖phaseMultiplicationOperator value‖ =
      phaseEuclideanModulus value := by
  apply le_antisymm
  · apply
      (phaseMultiplicationOperator value).opNorm_le_bound
        (phaseEuclideanModulus_nonneg value)
    intro state
    rw [norm_phaseMultiplicationOperator_apply]
  · have hratio :=
      (phaseMultiplicationOperator value).ratio_le_opNorm
        (phaseHilbertMk 1 0)
    have hunit :
        ‖phaseHilbertMk 1 0‖ = 1 := by
      rw [EuclideanSpace.norm_eq,
        Fin.sum_univ_two]
      simp [phaseHilbertMk]
    rw [norm_phaseMultiplicationOperator_apply,
      hunit, mul_one, div_one] at hratio
    exact hratio

/-- Explicit native `ℓ¹`-coordinate bound for the bounded operator. -/
theorem norm_phaseMultiplicationOperator_apply_le
    (value : PhaseScalar)
    (state : PhaseHilbert) :
    ‖phaseMultiplicationOperator value state‖ ≤
      (|phaseRe value| + |phaseIm value|) *
        ‖state‖ := by
  have hsquare :=
    norm_phaseMultiplicationOperator_sq
      value state
  have hcoefficient :
      phaseRe value ^ 2 + phaseIm value ^ 2 ≤
        (|phaseRe value| +
          |phaseIm value|) ^ 2 := by
    rw [add_sq, sq_abs, sq_abs]
    nlinarith [abs_nonneg (phaseRe value),
      abs_nonneg (phaseIm value)]
  have hnormsquare :
      ‖phaseMultiplicationOperator value state‖ ^ 2 ≤
        ((|phaseRe value| + |phaseIm value|) *
          ‖state‖) ^ 2 := by
    rw [hsquare, mul_pow]
    exact mul_le_mul_of_nonneg_right
      hcoefficient (sq_nonneg ‖state‖)
  exact
    (sq_le_sq₀
      (norm_nonneg _)
      (mul_nonneg
        (add_nonneg (abs_nonneg _)
          (abs_nonneg _))
        (norm_nonneg _))).mp
      hnormsquare

/-- Explicit operator-norm bound. -/
theorem norm_phaseMultiplicationOperator_le
    (value : PhaseScalar) :
    ‖phaseMultiplicationOperator value‖ ≤
      |phaseRe value| + |phaseIm value| :=
  (phaseMultiplicationOperator value).opNorm_le_bound
    (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (norm_phaseMultiplicationOperator_apply_le value)

/-! ## Adjoint is phase conjugation -/

/-- Native multiplication and phase conjugation satisfy the adjoint pairing. -/
theorem inner_phaseMultiplication_conj
    (value : PhaseScalar)
    (left right : PhaseHilbert) :
    inner ℝ
        (phaseMultiplicationOperator
          (phaseConjScalar value) left)
        right =
      inner ℝ left
        (phaseMultiplicationOperator value right) := by
  rw [eq_phaseHilbertMk_coordinates left,
    eq_phaseHilbertMk_coordinates right]
  simp only [phaseMultiplicationOperator_apply,
    phaseHilbertRe_mk, phaseHilbertIm_mk]
  rw [eq_phaseMk_coordinates value]
  simp only [phaseConjScalar_mk, phaseRe_mk,
    phaseIm_mk]
  repeat rw [inner_phaseHilbertMk]
  ring

/-- The Hilbert adjoint is exactly native phase conjugation. -/
theorem phaseMultiplicationOperator_adjoint
    (value : PhaseScalar) :
    (phaseMultiplicationOperator value).adjoint =
      phaseMultiplicationOperator
        (phaseConjScalar value) := by
  symm
  exact
    (ContinuousLinearMap.eq_adjoint_iff
      (phaseMultiplicationOperator
        (phaseConjScalar value))
      (phaseMultiplicationOperator value)).mpr
      (inner_phaseMultiplication_conj value)

/-! ## The completed native Euler operator on `σ > 1` -/

/-- Bounded native spectral Euler multiplication operator. -/
def spectralEulerOperator
    (σ τ : ℝ) :
    PhaseHilbert →L[ℝ] PhaseHilbert :=
  phaseMultiplicationOperator
    (spectralAllNaturalValue σ τ)

/-- Its explicit bounded native Möbius inverse operator. -/
def spectralEulerInverseOperator
    (σ τ : ℝ) :
    PhaseHilbert →L[ℝ] PhaseHilbert :=
  phaseMultiplicationOperator
    (spectralMobiusValue σ τ)

/-- The Euler operator followed by the Möbius operator is the identity. -/
theorem spectralEulerOperator_comp_inverse
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    (spectralEulerOperator σ τ).comp
        (spectralEulerInverseOperator σ τ) =
      ContinuousLinearMap.id ℝ PhaseHilbert := by
  apply ContinuousLinearMap.ext
  intro state
  simp only [ContinuousLinearMap.comp_apply,
    spectralEulerOperator,
    spectralEulerInverseOperator]
  rw [phaseMultiplicationOperator_mul,
    spectralAllNaturalValue_mul_mobius hσ]
  exact
    DFunLike.congr_fun
      phaseMultiplicationOperator_one state

/-- The Möbius operator followed by the Euler operator is the identity. -/
theorem spectralEulerInverseOperator_comp
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    (spectralEulerInverseOperator σ τ).comp
        (spectralEulerOperator σ τ) =
      ContinuousLinearMap.id ℝ PhaseHilbert := by
  apply ContinuousLinearMap.ext
  intro state
  simp only [ContinuousLinearMap.comp_apply,
    spectralEulerOperator,
    spectralEulerInverseOperator]
  rw [phaseMultiplicationOperator_mul,
    spectralMobiusValue_mul_allNatural hσ]
  exact
    DFunLike.congr_fun
      phaseMultiplicationOperator_one state

/--
The native spectral Euler operator bundled as a continuous real-linear
equivalence, with the Möbius series as its literal inverse map.
-/
def spectralEulerOperatorEquiv
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    PhaseHilbert ≃L[ℝ] PhaseHilbert :=
  ContinuousLinearEquiv.mk
    { toFun := spectralEulerOperator σ τ
      invFun := spectralEulerInverseOperator σ τ
      left_inv := by
        intro state
        have happly :=
          DFunLike.congr_fun
            (spectralEulerInverseOperator_comp
              (τ := τ) hσ)
            state
        simpa using happly
      right_inv := by
        intro state
        have happly :=
          DFunLike.congr_fun
            (spectralEulerOperator_comp_inverse
              (τ := τ) hσ)
            state
        simpa using happly
      map_add' :=
        (spectralEulerOperator σ τ).map_add
      map_smul' :=
        (spectralEulerOperator σ τ).map_smul }
    (spectralEulerOperator σ τ).continuous
    (spectralEulerInverseOperator σ τ).continuous

@[simp]
theorem spectralEulerOperatorEquiv_apply
    {σ τ : ℝ}
    (hσ : 1 < σ)
    (state : PhaseHilbert) :
    spectralEulerOperatorEquiv
        (τ := τ) hσ state =
      spectralEulerOperator σ τ state :=
  rfl

@[simp]
theorem spectralEulerOperatorEquiv_symm_apply
    {σ τ : ℝ}
    (hσ : 1 < σ)
    (state : PhaseHilbert) :
    (spectralEulerOperatorEquiv
      (τ := τ) hσ).symm state =
      spectralEulerInverseOperator σ τ state :=
  rfl

/-- Native `τ ↦ -τ` reflection is precisely Hilbert adjunction. -/
theorem spectralEulerOperator_neg_phase
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    spectralEulerOperator σ (-τ) =
      (spectralEulerOperator σ τ).adjoint := by
  simp only [spectralEulerOperator]
  rw [spectralAllNaturalValue_neg_phase hσ]
  exact
    (phaseMultiplicationOperator_adjoint
      (spectralAllNaturalValue σ τ)).symm

/-! ## Exact scalar/non-scalar boundary -/

/-- Ordinary real-scalar multiplication on the two-coordinate carrier. -/
def realScalarOperator
    (scalar : ℝ) :
    PhaseHilbert →L[ℝ] PhaseHilbert :=
  scalar • ContinuousLinearMap.id ℝ PhaseHilbert

/--
Native phase multiplication is an ordinary real scalar operator exactly
when its independent phase coordinate vanishes.
-/
theorem phaseMultiplicationOperator_isScalar_iff
    (value : PhaseScalar) :
    (∃ scalar : ℝ,
      phaseMultiplicationOperator value =
        realScalarOperator scalar) ↔
      phaseIm value = 0 := by
  constructor
  · rintro ⟨scalar, heq⟩
    have happly :=
      DFunLike.congr_fun heq
        (phaseHilbertMk 1 0)
    have himag :=
      congrArg phaseHilbertIm happly
    simpa [realScalarOperator] using himag
  · intro himag
    refine ⟨phaseRe value, ?_⟩
    apply ContinuousLinearMap.ext
    intro state
    apply phaseHilbert_ext
    · simp [realScalarOperator, himag]
    · simp [realScalarOperator, himag]

/-- Exact non-scalar criterion for a native phase multiplication operator. -/
theorem phaseMultiplicationOperator_nonScalar_iff
    (value : PhaseScalar) :
    (¬ ∃ scalar : ℝ,
      phaseMultiplicationOperator value =
        realScalarOperator scalar) ↔
      phaseIm value ≠ 0 := by
  rw [phaseMultiplicationOperator_isScalar_iff]

/--
The native spectral Euler operator is genuinely non-scalar precisely when
the completed native Euler value has nonzero phase coordinate.
-/
theorem spectralEulerOperator_nonScalar_iff
    (σ τ : ℝ) :
    (¬ ∃ scalar : ℝ,
      spectralEulerOperator σ τ =
        realScalarOperator scalar) ↔
      phaseIm
        (spectralAllNaturalValue σ τ) ≠ 0 := by
  exact
    phaseMultiplicationOperator_nonScalar_iff
      (spectralAllNaturalValue σ τ)

/-- On the positive-real ray `τ = 0`, the native Euler operator is scalar. -/
theorem spectralEulerOperator_zero_phase_isScalar
    {σ : ℝ}
    (hσ : 1 < σ) :
    ∃ scalar : ℝ,
      spectralEulerOperator σ 0 =
        realScalarOperator scalar := by
  rw [spectralEulerOperator,
    phaseMultiplicationOperator_isScalar_iff,
    spectralAllNaturalValue_zero_phase hσ]
  simp [realToPhaseHom]

/-!
## Exact boundary

This is a genuine bounded invertible two-real-coordinate operator carrying
the native EEP Euler value on `σ > 1`.  Its adjoint and scalar boundary are
fully characterized internally.

It is still a multiplication operator on one native phase cell.  This file
does not claim an infinite-scale determinant, analytic continuation,
functional equation, Xi realization, critical-line theorem, or RH.
-/

end

end NativeSpectralEulerOperator
end AnalyticEEP
end HatHull
end EEPRH
