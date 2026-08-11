import EEPRH.AnalyticEEP.NativeFredholmDeterminantBridge
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Bounded invertibility of the native scale-decaying transfer

The scale-decaying native operator is diagonal over the integral marked Hat
hierarchy.  Its block at scale `n` is

`I + aₙ J`, where `aₙ = selfDualScaleWeight n` and `J² = -I`.

This file constructs the bounded coordinatewise inverse

`(I + aₙ J)⁻¹ = (I - aₙ J) / (1 + aₙ²)`

without using Mathlib's complex numbers.  It proves that the previously
constructed identity-plus-compact operator is exactly this diagonal
operator, packages the inverse as a continuous linear equivalence, and
derives Fredholmness from the exact inverse.

No trace-class or Fredholm-determinant object is asserted here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeScaleDecayingInvertibility

open scoped BigOperators Classical Topology
open NativeSpectralEulerHalfPlane
open NativeSpectralEulerOperator
open NativeScaleDecayingTransferLimit

noncomputable section

/-! ## Exact local inverse blocks -/

/-- Identity plus the purely reflected decaying phase at one Hat scale. -/
def forwardScalePhase
    (scale : ℤ) :
    PhaseScalar :=
  1 + decayingScalePhase scale

/--
The native phase scalar corresponding to
`(I - aJ) / (1 + a²)`.
-/
def inverseScalePhase
    (scale : ℤ) :
    PhaseScalar :=
  let weight := selfDualScaleWeight scale
  phaseMk
    (1 / (1 + weight ^ 2))
    (-weight / (1 + weight ^ 2))

@[simp]
theorem forwardScalePhase_coordinates
    (scale : ℤ) :
    forwardScalePhase scale =
      phaseMk 1
        (selfDualScaleWeight scale) := by
  rw [forwardScalePhase, decayingScalePhase,
    ← phaseMk_one, phaseMk_add]
  simp

@[simp]
theorem inverseScalePhase_coordinates
    (scale : ℤ) :
    inverseScalePhase scale =
      phaseMk
        (1 /
          (1 + selfDualScaleWeight scale ^ 2))
        (-selfDualScaleWeight scale /
          (1 + selfDualScaleWeight scale ^ 2)) := by
  rfl

/-- The local inverse denominator is strictly positive. -/
theorem inverseScaleDenominator_pos
    (scale : ℤ) :
    0 <
      1 + selfDualScaleWeight scale ^ 2 :=
  add_pos_of_pos_of_nonneg
    zero_lt_one
    (sq_nonneg _)

/-- The forward block followed by the displayed inverse is the native unit. -/
theorem forwardScalePhase_mul_inverseScalePhase
    (scale : ℤ) :
    forwardScalePhase scale *
        inverseScalePhase scale =
      1 := by
  rw [forwardScalePhase_coordinates,
    inverseScalePhase_coordinates,
    phaseMk_mul, ← phaseMk_one]
  apply congrArg₂ phaseMk
  · field_simp
    ring
  · field_simp
    ring

/-- The inverse also composes on the other side. -/
theorem inverseScalePhase_mul_forwardScalePhase
    (scale : ℤ) :
    inverseScalePhase scale *
        forwardScalePhase scale =
      1 := by
  rw [mul_comm]
  exact
    forwardScalePhase_mul_inverseScalePhase scale

/-! ## Uniform boundedness of the forward and inverse block families -/

/-- Every native self-dual scale weight lies in `[0, 1]`. -/
theorem selfDualScaleWeight_le_one
    (scale : ℤ) :
    selfDualScaleWeight scale ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- A uniform norm bound for the forward local block. -/
theorem norm_forwardScalePhaseOperator_le_two
    (scale : ℤ) :
    ‖phaseMultiplicationOperator
        (forwardScalePhase scale)‖ ≤ 2 := by
  refine
    (norm_phaseMultiplicationOperator_le
      (forwardScalePhase scale)).trans ?_
  rw [forwardScalePhase_coordinates]
  simp only [phaseRe_mk, phaseIm_mk,
    abs_one,
    abs_of_nonneg
      (selfDualScaleWeight_nonneg scale)]
  linarith [selfDualScaleWeight_le_one scale]

/-- A uniform norm bound for the displayed inverse block. -/
theorem norm_inverseScalePhaseOperator_le_two
    (scale : ℤ) :
    ‖phaseMultiplicationOperator
        (inverseScalePhase scale)‖ ≤ 2 := by
  refine
    (norm_phaseMultiplicationOperator_le
      (inverseScalePhase scale)).trans ?_
  rw [inverseScalePhase_coordinates]
  simp only [phaseRe_mk, phaseIm_mk,
    abs_div, abs_one, abs_neg]
  have hweight_nonneg :=
    selfDualScaleWeight_nonneg scale
  have hweight_le :=
    selfDualScaleWeight_le_one scale
  have hdenom_pos :=
    inverseScaleDenominator_pos scale
  rw [abs_of_nonneg hweight_nonneg,
    abs_of_pos hdenom_pos]
  have hone :
      1 /
          (1 + selfDualScaleWeight scale ^ 2) ≤
        1 := by
    exact
      (div_le_one hdenom_pos).mpr
        (le_add_of_nonneg_right
          (sq_nonneg
            (selfDualScaleWeight scale)))
  have hweight :
      selfDualScaleWeight scale /
          (1 + selfDualScaleWeight scale ^ 2) ≤
        1 := by
    exact
      (div_le_one hdenom_pos).mpr
        (hweight_le.trans
          (le_add_of_nonneg_right
            (sq_nonneg
              (selfDualScaleWeight scale))))
  linarith

/-! ## Global diagonal operators -/

/-- Uniformly bounded diagonal realization of the forward local blocks. -/
def nativeForwardDiagonal :
    NativeMarkedScalePhaseCarrier →L[ℝ]
      NativeMarkedScalePhaseCarrier :=
  lp.mapCLM 2
    (fun scale : ℤ =>
      phaseMultiplicationOperator
        (forwardScalePhase scale))
    (by norm_num)
    norm_forwardScalePhaseOperator_le_two

/-- Uniformly bounded diagonal realization of the inverse local blocks. -/
def nativeInverseDiagonal :
    NativeMarkedScalePhaseCarrier →L[ℝ]
      NativeMarkedScalePhaseCarrier :=
  lp.mapCLM 2
    (fun scale : ℤ =>
      phaseMultiplicationOperator
        (inverseScalePhase scale))
    (by norm_num)
    norm_inverseScalePhaseOperator_le_two

@[simp]
theorem nativeForwardDiagonal_apply_at
    (state : NativeMarkedScalePhaseCarrier)
    (scale : ℤ) :
    nativeForwardDiagonal state scale =
      phaseMultiplicationOperator
        (forwardScalePhase scale)
        (state scale) :=
  rfl

@[simp]
theorem nativeInverseDiagonal_apply_at
    (state : NativeMarkedScalePhaseCarrier)
    (scale : ℤ) :
    nativeInverseDiagonal state scale =
      phaseMultiplicationOperator
        (inverseScalePhase scale)
        (state scale) :=
  rfl

/-! ## Identification with the previously constructed operator -/

/--
Evaluation of a bounded marked-scale operator at one fixed state, bundled
with the elementary operator-norm bound.  This small specialized map avoids
unfolding the more general bilinear-evaluation construction.
-/
def applyMarkedScaleOperatorAt
    (state : NativeMarkedScalePhaseCarrier) :
    (NativeMarkedScalePhaseCarrier →L[ℝ]
        NativeMarkedScalePhaseCarrier) →L[ℝ]
      NativeMarkedScalePhaseCarrier :=
  LinearMap.mkContinuous
    { toFun := fun operator => operator state
      map_add' := by
        intro left right
        rfl
      map_smul' := by
        intro scalar operator
        rfl }
    ‖state‖
    (fun operator => by
      simpa [mul_comm] using
        operator.le_opNorm state)

@[simp]
theorem applyMarkedScaleOperatorAt_apply
    (state : NativeMarkedScalePhaseCarrier)
    (operator :
      NativeMarkedScalePhaseCarrier →L[ℝ]
        NativeMarkedScalePhaseCarrier) :
    applyMarkedScaleOperatorAt state operator =
      operator state :=
  rfl

set_option maxHeartbeats 1000000 in
/--
At every marked scale, the infinite compact transfer is exactly its local
pure-phase multiplication block.
-/
theorem nativeScaleDecayingTransfer_apply_at
    (state : NativeMarkedScalePhaseCarrier)
    (scale : ℤ) :
    nativeScaleDecayingTransfer state scale =
      phaseMultiplicationOperator
        (decayingScalePhase scale)
        (state scale) := by
  have hop :
      HasSum
        (fun index : ℤ =>
          coordinateScaleTransfer index state)
        (nativeScaleDecayingTransfer state) :=
    ContinuousLinearMap.hasSum
      (applyMarkedScaleOperatorAt state)
      hasSum_coordinateScaleTransfer
  have heval :
      HasSum
        (fun index : ℤ =>
          nativeMarkedScaleAt scale
            (coordinateScaleTransfer index state))
        (nativeMarkedScaleAt scale
          (nativeScaleDecayingTransfer state)) :=
    (nativeMarkedScaleAt scale).hasSum hop
  have hterms :
      (fun index : ℤ =>
        nativeMarkedScaleAt scale
          (coordinateScaleTransfer index state)) =
      (fun index : ℤ =>
        if index = scale then
          phaseMultiplicationOperator
            (decayingScalePhase scale)
            (state scale)
        else 0) := by
    funext index
    by_cases hindex : index = scale
    · subst index
      rw [if_pos rfl,
        coordinateScaleTransfer_apply]
      change
        (lp.single 2 scale
          (phaseMultiplicationOperator
            (decayingScalePhase scale)
            (state scale)) :
          NativeMarkedScalePhaseCarrier) scale =
        phaseMultiplicationOperator
          (decayingScalePhase scale)
          (state scale)
      exact lp.single_apply_self 2 scale _
    · rw [if_neg hindex,
        coordinateScaleTransfer_apply]
      change
        (lp.single 2 index
          (phaseMultiplicationOperator
            (decayingScalePhase index)
            (state index)) :
          NativeMarkedScalePhaseCarrier) scale = 0
      exact
        lp.single_apply_ne 2 index _
          (Ne.symm hindex)
  rw [hterms] at heval
  have hresult :=
    heval.unique
      (hasSum_ite_eq scale
        (phaseMultiplicationOperator
          (decayingScalePhase scale)
          (state scale)))
  exact hresult

/--
The existing identity-plus-compact transfer is the uniformly bounded
coordinatewise forward diagonal.
-/
theorem nativeIdentityPlusScaleDecayingTransfer_eq_forwardDiagonal :
    nativeIdentityPlusScaleDecayingTransfer =
      nativeForwardDiagonal := by
  apply ContinuousLinearMap.ext
  intro state
  apply lp.ext
  funext scale
  rw [nativeForwardDiagonal_apply_at]
  change
    state scale +
        nativeScaleDecayingTransfer state scale =
      phaseMultiplicationOperator
        (forwardScalePhase scale)
        (state scale)
  rw [nativeScaleDecayingTransfer_apply_at]
  apply phaseHilbert_ext <;>
    simp [phaseMultiplicationOperator,
      forwardScalePhase] <;>
    ring

/-! ## Exact global inverse and bounded equivalence -/

/-- The displayed inverse is a left inverse of the infinite native operator. -/
theorem nativeInverseDiagonal_comp_forwardDiagonal :
    nativeInverseDiagonal.comp
        nativeForwardDiagonal =
      ContinuousLinearMap.id ℝ
        NativeMarkedScalePhaseCarrier := by
  apply ContinuousLinearMap.ext
  intro state
  apply lp.ext
  funext scale
  simp only [ContinuousLinearMap.comp_apply,
    nativeInverseDiagonal_apply_at,
    nativeForwardDiagonal_apply_at]
  rw [phaseMultiplicationOperator_mul,
    inverseScalePhase_mul_forwardScalePhase]
  exact
    DFunLike.congr_fun
      phaseMultiplicationOperator_one
      (state scale)

/-- The displayed inverse is a right inverse of the infinite native operator. -/
theorem nativeForwardDiagonal_comp_inverseDiagonal :
    nativeForwardDiagonal.comp
        nativeInverseDiagonal =
      ContinuousLinearMap.id ℝ
        NativeMarkedScalePhaseCarrier := by
  apply ContinuousLinearMap.ext
  intro state
  apply lp.ext
  funext scale
  simp only [ContinuousLinearMap.comp_apply,
    nativeForwardDiagonal_apply_at,
    nativeInverseDiagonal_apply_at]
  rw [phaseMultiplicationOperator_mul,
    forwardScalePhase_mul_inverseScalePhase]
  exact
    DFunLike.congr_fun
      phaseMultiplicationOperator_one
      (state scale)

/-- The original infinite identity-plus-compact operator is boundedly invertible. -/
def nativeIdentityPlusScaleDecayingEquiv :
    NativeMarkedScalePhaseCarrier ≃L[ℝ]
      NativeMarkedScalePhaseCarrier :=
  ContinuousLinearEquiv.mk
    { toFun :=
        nativeIdentityPlusScaleDecayingTransfer
      invFun := nativeInverseDiagonal
      left_inv := by
        intro state
        have heq :=
          DFunLike.congr_fun
            nativeInverseDiagonal_comp_forwardDiagonal
            state
        rw [←
          nativeIdentityPlusScaleDecayingTransfer_eq_forwardDiagonal]
          at heq
        simpa using heq
      right_inv := by
        intro state
        have heq :=
          DFunLike.congr_fun
            nativeForwardDiagonal_comp_inverseDiagonal
            state
        rw [←
          nativeIdentityPlusScaleDecayingTransfer_eq_forwardDiagonal]
          at heq
        simpa using heq
      map_add' :=
        nativeIdentityPlusScaleDecayingTransfer.map_add
      map_smul' :=
        nativeIdentityPlusScaleDecayingTransfer.map_smul }
    nativeIdentityPlusScaleDecayingTransfer.continuous
    nativeInverseDiagonal.continuous

@[simp]
theorem nativeIdentityPlusScaleDecayingEquiv_apply
    (state : NativeMarkedScalePhaseCarrier) :
    nativeIdentityPlusScaleDecayingEquiv state =
      nativeIdentityPlusScaleDecayingTransfer state :=
  rfl

@[simp]
theorem nativeIdentityPlusScaleDecayingEquiv_symm_apply
    (state : NativeMarkedScalePhaseCarrier) :
    nativeIdentityPlusScaleDecayingEquiv.symm state =
      nativeInverseDiagonal state :=
  rfl

/-- The infinite identity-plus-compact operator is bijective. -/
theorem nativeIdentityPlusScaleDecayingTransfer_bijective :
    Function.Bijective
      nativeIdentityPlusScaleDecayingTransfer :=
  nativeIdentityPlusScaleDecayingEquiv.bijective

/-- Therefore the infinite identity-plus-compact operator is a unit. -/
theorem nativeIdentityPlusScaleDecayingTransfer_isUnit :
    IsUnit nativeIdentityPlusScaleDecayingTransfer :=
  ContinuousLinearMap.isUnit_iff_bijective.mpr
    nativeIdentityPlusScaleDecayingTransfer_bijective

/-! ## Fredholm consequence -/

/-- Exact invertibility implies Fredholmness (with zero kernel and cokernel). -/
theorem isFredholm_nativeIdentityPlusScaleDecayingTransfer :
    ContinuousLinearMap.IsFredholm
      nativeIdentityPlusScaleDecayingTransfer := by
  have hforward :
      nativeIdentityPlusScaleDecayingEquiv.toLinearEquiv.toLinearMap =
        nativeIdentityPlusScaleDecayingTransfer.toLinearMap := by
    ext state
    rfl
  have hinverse :
      nativeIdentityPlusScaleDecayingEquiv.toLinearEquiv.symm.toLinearMap =
        nativeInverseDiagonal.toLinearMap := by
    ext state
    rfl
  have hquasi :
      nativeInverseDiagonal.toLinearMap.IsQuasiInverse
        nativeIdentityPlusScaleDecayingTransfer.toLinearMap := by
    rw [← hinverse, ← hforward]
    exact
      LinearEquiv.isQuasiInverse
        nativeIdentityPlusScaleDecayingEquiv.toLinearEquiv
  exact
    ContinuousLinearMap.IsFredholm.of_isQuasiInverse
      hquasi

end

end NativeScaleDecayingInvertibility
end AnalyticEEP
end HatHull
end EEPRH
