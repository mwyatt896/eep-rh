import EEPRH.AnalyticEEP.NativeSpectralEulerOperator
import EEPRH.AnalyticEEP.NativeScaleOperator

/-!
# Native spectral Euler--Hat scale coupling

This module couples the proved two-real-coordinate spectral Euler operator
to the genuine infinite-dimensional native Hat hierarchy Hilbert space.

The carrier is the Hilbert direct sum

`TwoSidedScaleHilbert ⊕₂ TwoSidedScaleHilbert`.

Equivalently at the level of real coordinates, it is the standard
two-channel realization of `ℝ² ⊗ TwoSidedScaleHilbert`.  We deliberately
formalize the direct sum itself; this file does not identify it with a
completed topological tensor-product type.

For `z = a + bι`, the coupled action is

`(u,v) ↦ (a u - b v, b u + a v)`.

We prove boundedness, native Möbius invertibility on `σ > 1`, adjoint equals
phase conjugation, `τ ↦ -τ` covariance, and exact commutation with the
unitary Hat inflation shift.  Thus this is a genuine non-scalar operator on
an infinite-dimensional Hat carrier whenever the phase coordinate is
nonzero; it remains a constant two-channel multiplication operator rather
than an infinite-scale Euler determinant.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeSpectralHatCoupling

open scoped BigOperators Topology RealInnerProductSpace
open NativeSpectralEulerHalfPlane
open NativeSpectralEulerNonvanishing
open NativeSpectralEulerOperator

noncomputable section

/-! ## The honest Hilbert direct-sum carrier -/

/--
Two copies of the infinite-dimensional native Hat scale Hilbert carrier,
equipped with the Hilbert `ℓ²` direct-sum norm.
-/
abbrev SpectralHatHilbert :=
  PiLp 2
    (fun _ : Fin 2 => TwoSidedScaleHilbert)

/-- Two-channel constructor. -/
def spectralHatMk
    (realChannel phaseChannel :
      TwoSidedScaleHilbert) :
    SpectralHatHilbert :=
  WithLp.toLp 2 ![realChannel, phaseChannel]

/-- First Hat channel. -/
def spectralHatRe
    (state : SpectralHatHilbert) :
    TwoSidedScaleHilbert :=
  WithLp.ofLp state 0

/-- Second Hat channel. -/
def spectralHatIm
    (state : SpectralHatHilbert) :
    TwoSidedScaleHilbert :=
  WithLp.ofLp state 1

@[simp]
theorem spectralHatRe_mk
    (realChannel phaseChannel :
      TwoSidedScaleHilbert) :
    spectralHatRe
        (spectralHatMk realChannel phaseChannel) =
      realChannel := by
  simp [spectralHatRe, spectralHatMk]

@[simp]
theorem spectralHatIm_mk
    (realChannel phaseChannel :
      TwoSidedScaleHilbert) :
    spectralHatIm
        (spectralHatMk realChannel phaseChannel) =
      phaseChannel := by
  simp [spectralHatIm, spectralHatMk]

@[simp]
theorem spectralHatRe_zero :
    spectralHatRe 0 = 0 := by
  simp [spectralHatRe]

@[simp]
theorem spectralHatIm_zero :
    spectralHatIm 0 = 0 := by
  simp [spectralHatIm]

@[simp]
theorem spectralHatRe_add
    (left right : SpectralHatHilbert) :
    spectralHatRe (left + right) =
      spectralHatRe left + spectralHatRe right := by
  simp [spectralHatRe]

@[simp]
theorem spectralHatIm_add
    (left right : SpectralHatHilbert) :
    spectralHatIm (left + right) =
      spectralHatIm left + spectralHatIm right := by
  simp [spectralHatIm]

@[simp]
theorem spectralHatRe_smul
    (scalar : ℝ)
    (state : SpectralHatHilbert) :
    spectralHatRe (scalar • state) =
      scalar • spectralHatRe state := by
  simp [spectralHatRe]

@[simp]
theorem spectralHatIm_smul
    (scalar : ℝ)
    (state : SpectralHatHilbert) :
    spectralHatIm (scalar • state) =
      scalar • spectralHatIm state := by
  simp [spectralHatIm]

/-- Two-channel extensionality. -/
theorem spectralHat_ext
    {left right : SpectralHatHilbert}
    (hreal :
      spectralHatRe left = spectralHatRe right)
    (hphase :
      spectralHatIm left = spectralHatIm right) :
    left = right := by
  apply PiLp.ext
  intro channel
  fin_cases channel
  · exact hreal
  · exact hphase

/-- Every state has its unique two-channel presentation. -/
theorem eq_spectralHatMk_channels
    (state : SpectralHatHilbert) :
    state =
      spectralHatMk
        (spectralHatRe state)
        (spectralHatIm state) := by
  apply spectralHat_ext <;> simp

/-- Exact direct-sum inner product. -/
theorem inner_spectralHatMk
    (a b c d : TwoSidedScaleHilbert) :
    inner ℝ
        (spectralHatMk a b)
        (spectralHatMk c d) =
      inner ℝ a c + inner ℝ b d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [spectralHatMk]

/-! ## Phase multiplication across two Hat channels -/

/-- Quarter-turn of the two Hat channels. -/
def spectralHatQuarterTurn
    (state : SpectralHatHilbert) :
    SpectralHatHilbert :=
  spectralHatMk
    (-spectralHatIm state)
    (spectralHatRe state)

/-- The quarter-turn preserves the Hilbert direct-sum norm. -/
theorem norm_spectralHatQuarterTurn
    (state : SpectralHatHilbert) :
    ‖spectralHatQuarterTurn state‖ = ‖state‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  repeat rw [Fin.sum_univ_two]
  simp [spectralHatQuarterTurn, spectralHatMk,
    spectralHatRe, spectralHatIm, add_comm]

/-- Raw native phase action on the two Hat channels. -/
def spectralHatAction
    (value : PhaseScalar)
    (state : SpectralHatHilbert) :
    SpectralHatHilbert :=
  spectralHatMk
    (phaseRe value • spectralHatRe state -
      phaseIm value • spectralHatIm state)
    (phaseIm value • spectralHatRe state +
      phaseRe value • spectralHatIm state)

/-- The action is scalar identity plus scalar quarter-turn. -/
theorem spectralHatAction_decompose
    (value : PhaseScalar)
    (state : SpectralHatHilbert) :
    spectralHatAction value state =
      phaseRe value • state +
        phaseIm value •
          spectralHatQuarterTurn state := by
  apply spectralHat_ext <;>
    simp [spectralHatAction,
      spectralHatQuarterTurn]
  <;> module

/-- Explicit global bound for the raw coupled action. -/
theorem norm_spectralHatAction_le
    (value : PhaseScalar)
    (state : SpectralHatHilbert) :
    ‖spectralHatAction value state‖ ≤
      (|phaseRe value| + |phaseIm value|) *
        ‖state‖ := by
  rw [spectralHatAction_decompose]
  calc
    ‖phaseRe value • state +
          phaseIm value •
            spectralHatQuarterTurn state‖
        ≤
      ‖phaseRe value • state‖ +
        ‖phaseIm value •
          spectralHatQuarterTurn state‖ :=
            norm_add_le _ _
    _ =
      |phaseRe value| * ‖state‖ +
        |phaseIm value| * ‖state‖ := by
          rw [norm_smul, norm_smul,
            norm_spectralHatQuarterTurn]
          simp only [Real.norm_eq_abs]
    _ =
      (|phaseRe value| + |phaseIm value|) *
        ‖state‖ := by ring

/-- Native phase action as a real-linear map. -/
def spectralHatMultiplicationLinear
    (value : PhaseScalar) :
    SpectralHatHilbert →ₗ[ℝ]
      SpectralHatHilbert where
  toFun := spectralHatAction value
  map_add' := by
    intro left right
    apply spectralHat_ext <;>
      simp [spectralHatAction]
    <;> module
  map_smul' := by
    intro scalar state
    apply spectralHat_ext <;>
      simp [spectralHatAction]
    <;> module

/-- Bounded native phase multiplication on the infinite Hat carrier. -/
def spectralHatMultiplicationOperator
    (value : PhaseScalar) :
    SpectralHatHilbert →L[ℝ]
      SpectralHatHilbert :=
  (spectralHatMultiplicationLinear value).mkContinuous
    (|phaseRe value| + |phaseIm value|)
    (norm_spectralHatAction_le value)

@[simp]
theorem spectralHatMultiplicationOperator_apply
    (value : PhaseScalar)
    (state : SpectralHatHilbert) :
    spectralHatMultiplicationOperator value state =
      spectralHatAction value state :=
  rfl

/-- Explicit operator norm bound. -/
theorem norm_spectralHatMultiplicationOperator_le
    (value : PhaseScalar) :
    ‖spectralHatMultiplicationOperator value‖ ≤
      |phaseRe value| + |phaseIm value| :=
  (spectralHatMultiplicationOperator value).opNorm_le_bound
    (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (norm_spectralHatAction_le value)

/-- Coupled composition is exactly native phase multiplication. -/
theorem spectralHatMultiplicationOperator_mul
    (left right : PhaseScalar)
    (state : SpectralHatHilbert) :
    spectralHatMultiplicationOperator left
        (spectralHatMultiplicationOperator right state) =
      spectralHatMultiplicationOperator
        (left * right) state := by
  apply spectralHat_ext <;>
    simp [spectralHatMultiplicationOperator,
      spectralHatMultiplicationLinear,
      spectralHatAction]
  <;> module

/-- Coupled multiplication by one is the identity. -/
theorem spectralHatMultiplicationOperator_one :
    spectralHatMultiplicationOperator
        (1 : PhaseScalar) =
      ContinuousLinearMap.id ℝ SpectralHatHilbert := by
  apply ContinuousLinearMap.ext
  intro state
  apply spectralHat_ext <;>
    simp [spectralHatMultiplicationOperator,
      spectralHatMultiplicationLinear,
      spectralHatAction]

/-! ## Adjoint is native phase conjugation -/

/-- Native two-channel multiplication satisfies the conjugate adjoint law. -/
theorem inner_spectralHatMultiplication_conj
    (value : PhaseScalar)
    (left right : SpectralHatHilbert) :
    inner ℝ
        (spectralHatMultiplicationOperator
          (phaseConjScalar value) left)
        right =
      inner ℝ left
        (spectralHatMultiplicationOperator
          value right) := by
  rw [eq_spectralHatMk_channels left,
    eq_spectralHatMk_channels right]
  simp only [spectralHatMultiplicationOperator_apply,
    spectralHatAction, spectralHatRe_mk,
    spectralHatIm_mk]
  rw [eq_phaseMk_coordinates value]
  simp only [phaseConjScalar_mk,
    phaseRe_mk, phaseIm_mk]
  repeat rw [inner_spectralHatMk]
  simp only [inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  ring

/-- Hilbert adjunction is exactly the native phase involution. -/
theorem spectralHatMultiplicationOperator_adjoint
    (value : PhaseScalar) :
    (spectralHatMultiplicationOperator value).adjoint =
      spectralHatMultiplicationOperator
        (phaseConjScalar value) := by
  symm
  exact
    (ContinuousLinearMap.eq_adjoint_iff
      (spectralHatMultiplicationOperator
        (phaseConjScalar value))
      (spectralHatMultiplicationOperator value)).mpr
      (inner_spectralHatMultiplication_conj value)

/-! ## Exact commutation with native Hat scale -/

/-- Diagonal unitary Hat inflation shift on both phase channels. -/
def coupledHatScaleShiftAction
    (state : SpectralHatHilbert) :
    SpectralHatHilbert :=
  spectralHatMk
    (scaleShiftCLM (spectralHatRe state))
    (scaleShiftCLM (spectralHatIm state))

/-- Diagonal Hat scale shift preserves the direct-sum norm. -/
theorem norm_coupledHatScaleShiftAction
    (state : SpectralHatHilbert) :
    ‖coupledHatScaleShiftAction state‖ =
      ‖state‖ := by
  rw [PiLp.norm_eq_of_L2,
    PiLp.norm_eq_of_L2]
  repeat rw [Fin.sum_univ_two]
  simp [coupledHatScaleShiftAction,
    spectralHatMk, spectralHatRe,
    spectralHatIm]

/-- Diagonal Hat scale shift as a real-linear map. -/
def coupledHatScaleShiftLinear :
    SpectralHatHilbert →ₗ[ℝ]
      SpectralHatHilbert where
  toFun := coupledHatScaleShiftAction
  map_add' := by
    intro left right
    apply spectralHat_ext <;>
      simp [coupledHatScaleShiftAction]
  map_smul' := by
    intro scalar state
    apply spectralHat_ext <;>
      simp [coupledHatScaleShiftAction]

/-- Bounded diagonal native Hat scale shift. -/
def coupledHatScaleShiftOperator :
    SpectralHatHilbert →L[ℝ]
      SpectralHatHilbert :=
  coupledHatScaleShiftLinear.mkContinuous 1
    (fun state => by
      change
        ‖coupledHatScaleShiftAction state‖ ≤
          1 * ‖state‖
      rw [norm_coupledHatScaleShiftAction]
      simp)

@[simp]
theorem coupledHatScaleShiftOperator_apply
    (state : SpectralHatHilbert) :
    coupledHatScaleShiftOperator state =
      coupledHatScaleShiftAction state :=
  rfl

/-- Native phase multiplication commutes exactly with Hat inflation scale. -/
theorem spectralHatMultiplication_commutes_scale
    (value : PhaseScalar)
    (state : SpectralHatHilbert) :
    coupledHatScaleShiftOperator
        (spectralHatMultiplicationOperator value state) =
      spectralHatMultiplicationOperator value
        (coupledHatScaleShiftOperator state) := by
  apply spectralHat_ext <;>
    simp [coupledHatScaleShiftOperator,
      coupledHatScaleShiftLinear,
      coupledHatScaleShiftAction,
      spectralHatMultiplicationOperator,
      spectralHatMultiplicationLinear,
      spectralHatAction]

/-- Operator-level commutation with the native Hat scale shift. -/
theorem spectralHatMultiplication_comp_scale
    (value : PhaseScalar) :
    coupledHatScaleShiftOperator.comp
        (spectralHatMultiplicationOperator value) =
      (spectralHatMultiplicationOperator value).comp
        coupledHatScaleShiftOperator := by
  apply ContinuousLinearMap.ext
  exact spectralHatMultiplication_commutes_scale value

/-! ## Completed Euler operator and its native inverse -/

/-- Native spectral Euler action on the infinite Hat direct sum. -/
def spectralEulerHatOperator
    (σ τ : ℝ) :
    SpectralHatHilbert →L[ℝ]
      SpectralHatHilbert :=
  spectralHatMultiplicationOperator
    (spectralAllNaturalValue σ τ)

/-- Native Möbius inverse on the same Hat carrier. -/
def spectralEulerHatInverseOperator
    (σ τ : ℝ) :
    SpectralHatHilbert →L[ℝ]
      SpectralHatHilbert :=
  spectralHatMultiplicationOperator
    (spectralMobiusValue σ τ)

/-- Exact right inverse on `σ > 1`. -/
theorem spectralEulerHatOperator_comp_inverse
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    (spectralEulerHatOperator σ τ).comp
        (spectralEulerHatInverseOperator σ τ) =
      ContinuousLinearMap.id ℝ SpectralHatHilbert := by
  apply ContinuousLinearMap.ext
  intro state
  simp only [ContinuousLinearMap.comp_apply,
    spectralEulerHatOperator,
    spectralEulerHatInverseOperator]
  rw [spectralHatMultiplicationOperator_mul,
    spectralAllNaturalValue_mul_mobius hσ]
  exact DFunLike.congr_fun
    spectralHatMultiplicationOperator_one state

/-- Exact left inverse on `σ > 1`. -/
theorem spectralEulerHatInverseOperator_comp
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    (spectralEulerHatInverseOperator σ τ).comp
        (spectralEulerHatOperator σ τ) =
      ContinuousLinearMap.id ℝ SpectralHatHilbert := by
  apply ContinuousLinearMap.ext
  intro state
  simp only [ContinuousLinearMap.comp_apply,
    spectralEulerHatOperator,
    spectralEulerHatInverseOperator]
  rw [spectralHatMultiplicationOperator_mul,
    spectralMobiusValue_mul_allNatural hσ]
  exact DFunLike.congr_fun
    spectralHatMultiplicationOperator_one state

/-- Native phase reflection is exactly adjunction on the Hat carrier. -/
theorem spectralEulerHatOperator_neg_phase
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    spectralEulerHatOperator σ (-τ) =
      (spectralEulerHatOperator σ τ).adjoint := by
  simp only [spectralEulerHatOperator]
  rw [spectralAllNaturalValue_neg_phase hσ]
  exact
    (spectralHatMultiplicationOperator_adjoint
      (spectralAllNaturalValue σ τ)).symm

/-- The completed Euler--Hat operator commutes with native scale. -/
theorem spectralEulerHatOperator_commutes_scale
    (σ τ : ℝ) :
    coupledHatScaleShiftOperator.comp
        (spectralEulerHatOperator σ τ) =
      (spectralEulerHatOperator σ τ).comp
        coupledHatScaleShiftOperator :=
  spectralHatMultiplication_comp_scale
    (spectralAllNaturalValue σ τ)

/-!
## Exact boundary

This file constructs a genuine bounded, invertible, generally non-scalar
operator on an infinite-dimensional native Hat scale carrier.  The carrier
is explicitly the Hilbert direct sum of two Hat scale sectors.  It is the
standard two-channel coordinate realization of tensoring a real Hilbert
space by a two-real-coordinate phase cell, but no formal completed tensor
equivalence is claimed.

The Euler coefficient is constant across the Hat hierarchy index, so this
operator commutes with scale.  It is therefore not yet a scale-dependent
Euler transfer operator, Fredholm determinant, analytic continuation,
functional equation, Xi realization, critical-line theorem, or RH result.
-/

end

end NativeSpectralHatCoupling
end AnalyticEEP
end HatHull
end EEPRH
