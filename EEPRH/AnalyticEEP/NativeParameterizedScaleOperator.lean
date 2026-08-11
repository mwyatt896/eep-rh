import EEPRH.AnalyticEEP.NativeParameterizedDeterminantFamily

/-!
# Native parameterized compact scale operator

This module realizes the scalar determinant factors

`1 + x ^ 2 * selfDualScaleWeight scale ^ 2`

as the determinants of an actual real-parameter family of compact diagonal
perturbations on the infinite native marked-scale phase carrier.

For a real native parameter `x`, the perturbation is `x` times the compact
scale-decaying reflected-phase transfer.  We prove operator-norm continuity,
an explicit contractive coordinatewise inverse for identity plus the
perturbation, and exact agreement of every canonical finite block determinant
with the parameterized scalar product.

No complex, Gamma, zeta, Xi, or Riemann-hypothesis object is used here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeParameterizedScaleOperator

open scoped BigOperators Classical lp Topology RealInnerProductSpace
open NativeSpectralEulerHalfPlane
open NativeSpectralEulerOperator
open NativeScaleDecayingTransferLimit
open NativeFredholmDeterminantBridge
open NativeParameterizedDeterminantFamily

noncomputable section

/-! ## The compact real-parameter family -/

/-- Compact diagonal native perturbation with real amplitude `x`. -/
def parameterizedNativeScaleTransfer
    (x : ℝ) :
    NativeMarkedScalePhaseCarrier →L[ℝ]
      NativeMarkedScalePhaseCarrier :=
  x • nativeScaleDecayingTransfer

/-- Identity plus the parameterized compact perturbation. -/
def parameterizedIdentityPlusScaleTransfer
    (x : ℝ) :
    NativeMarkedScalePhaseCarrier →L[ℝ]
      NativeMarkedScalePhaseCarrier :=
  ContinuousLinearMap.id ℝ
      NativeMarkedScalePhaseCarrier +
    parameterizedNativeScaleTransfer x

theorem isCompactOperator_parameterizedNativeScaleTransfer
    (x : ℝ) :
    IsCompactOperator
      (parameterizedNativeScaleTransfer x) :=
  isCompactOperator_nativeScaleDecayingTransfer.smul x

/-- Exact global Lipschitz estimate in operator norm. -/
theorem norm_parameterizedNativeScaleTransfer_sub_le
    (x y : ℝ) :
    ‖parameterizedNativeScaleTransfer x -
        parameterizedNativeScaleTransfer y‖ ≤
      ‖nativeScaleDecayingTransfer‖ * |x - y| := by
  rw [parameterizedNativeScaleTransfer,
    parameterizedNativeScaleTransfer,
    ← sub_smul]
  rw [norm_smul, Real.norm_eq_abs]
  exact le_of_eq (mul_comm _ _)

/-- The compact family is globally Lipschitz in operator norm. -/
theorem lipschitzWith_parameterizedNativeScaleTransfer :
    LipschitzWith
      ⟨‖nativeScaleDecayingTransfer‖,
        norm_nonneg _⟩
      parameterizedNativeScaleTransfer := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change
    dist
        (parameterizedNativeScaleTransfer x)
        (parameterizedNativeScaleTransfer y) ≤
      ‖nativeScaleDecayingTransfer‖ *
        dist x y
  simpa [dist_eq_norm, Real.norm_eq_abs] using
    norm_parameterizedNativeScaleTransfer_sub_le x y

/-- The parameterized compact family is continuous in operator norm. -/
theorem continuous_parameterizedNativeScaleTransfer :
    Continuous parameterizedNativeScaleTransfer := by
  change Continuous
    (fun x : ℝ =>
      x • nativeScaleDecayingTransfer)
  exact continuous_id.smul continuous_const

/-- Identity plus the compact family is continuous in operator norm. -/
theorem continuous_parameterizedIdentityPlusScaleTransfer :
    Continuous parameterizedIdentityPlusScaleTransfer := by
  change Continuous
    (fun x : ℝ =>
      ContinuousLinearMap.id ℝ
          NativeMarkedScalePhaseCarrier +
        parameterizedNativeScaleTransfer x)
  exact continuous_const.add
    continuous_parameterizedNativeScaleTransfer

/-- The residual of identity plus the family is exactly the compact part. -/
theorem parameterizedIdentityPlusScaleTransfer_sub_id
    (x : ℝ) :
    parameterizedIdentityPlusScaleTransfer x -
        ContinuousLinearMap.id ℝ
          NativeMarkedScalePhaseCarrier =
      parameterizedNativeScaleTransfer x := by
  simp [parameterizedIdentityPlusScaleTransfer]

/-- Every parameterized identity-plus transfer has compact residual. -/
theorem isCompactOperator_parameterizedIdentityPlusScaleTransfer_residual
    (x : ℝ) :
    IsCompactOperator
      (parameterizedIdentityPlusScaleTransfer x -
        ContinuousLinearMap.id ℝ
          NativeMarkedScalePhaseCarrier) := by
  rw [parameterizedIdentityPlusScaleTransfer_sub_id]
  exact
    isCompactOperator_parameterizedNativeScaleTransfer x

/-! ## Exact coordinate action -/

/--
The infinite native transfer is diagonal: at coordinate `scale`, it is
multiplication by the decaying reflected phase at that same marked scale.
-/
theorem nativeScaleDecayingTransfer_apply_at
    (scale : ℤ)
    (state : NativeMarkedScalePhaseCarrier) :
    nativeScaleDecayingTransfer state scale =
      phaseMultiplicationOperator
        (decayingScalePhase scale)
        (state scale) := by
  have hs :
      HasSum
        (fun sourceScale : ℤ =>
          coordinateScaleTransfer sourceScale state)
        (nativeScaleDecayingTransfer state) :=
    hasSum_coordinateScaleTransfer.map
      ((ContinuousLinearMap.apply ℝ
        NativeMarkedScalePhaseCarrier) state)
      ((ContinuousLinearMap.apply ℝ
        NativeMarkedScalePhaseCarrier) state).continuous
  have hseval :
      HasSum
        (fun sourceScale : ℤ =>
          (coordinateScaleTransfer sourceScale state) scale)
        ((nativeScaleDecayingTransfer state) scale) :=
    hs.map
      (nativeMarkedScaleAt scale)
      (nativeMarkedScaleAt scale).continuous
  rw [← hseval.tsum_eq, tsum_eq_single scale]
  · simp [coordinateScaleTransfer_apply,
      lp.single_apply]
  · intro sourceScale hne
    simp [coordinateScaleTransfer_apply,
      lp.single_apply, hne]

@[simp]
theorem parameterizedNativeScaleTransfer_apply_at
    (scale : ℤ)
    (x : ℝ)
    (state : NativeMarkedScalePhaseCarrier) :
    parameterizedNativeScaleTransfer x state scale =
      phaseMultiplicationOperator
        (parameterizedDecayingScalePhase scale x)
        (state scale) := by
  simp only [parameterizedNativeScaleTransfer,
    smul_apply, lp.coeFn_smul, Pi.smul_apply]
  rw [
    nativeScaleDecayingTransfer_apply_at]
  apply phaseHilbert_ext <;>
    simp [parameterizedDecayingScalePhase,
      decayingScalePhase,
      phaseMultiplicationOperator]
  <;> ring

@[simp]
theorem parameterizedIdentityPlusScaleTransfer_apply_at
    (scale : ℤ)
    (x : ℝ)
    (state : NativeMarkedScalePhaseCarrier) :
    parameterizedIdentityPlusScaleTransfer x state scale =
      phaseMultiplicationOperator
        (1 +
          parameterizedDecayingScalePhase scale x)
        (state scale) := by
  rw [parameterizedIdentityPlusScaleTransfer,
    add_apply,
    ContinuousLinearMap.id_apply,
    lp.coeFn_add, Pi.add_apply,
    parameterizedNativeScaleTransfer_apply_at]
  apply phaseHilbert_ext <;>
    simp [parameterizedDecayingScalePhase,
      phaseMultiplicationOperator]
  <;> ring

/-! ## Explicit bounded inverse -/

/-- Positive local denominator of the inverse phase block. -/
def parameterizedInverseDenominator
    (scale : ℤ)
    (x : ℝ) :
    ℝ :=
  1 +
    (x * selfDualScaleWeight scale) ^ 2

theorem parameterizedInverseDenominator_pos
    (scale : ℤ)
    (x : ℝ) :
    0 <
      parameterizedInverseDenominator scale x := by
  exact add_pos_of_pos_of_nonneg
    zero_lt_one (sq_nonneg _)

/-- Explicit inverse of the local phase `1 + x * weight * ι`. -/
def parameterizedInverseScalePhase
    (scale : ℤ)
    (x : ℝ) :
    PhaseScalar :=
  phaseMk
    (1 / parameterizedInverseDenominator scale x)
    (-(x * selfDualScaleWeight scale) /
      parameterizedInverseDenominator scale x)

theorem identityPhase_mul_parameterizedInverseScalePhase
    (scale : ℤ)
    (x : ℝ) :
    (1 + parameterizedDecayingScalePhase scale x) *
      parameterizedInverseScalePhase scale x =
      1 := by
  let amplitude :=
    x * selfDualScaleWeight scale
  have hid :
      1 +
          parameterizedDecayingScalePhase scale x =
        phaseMk 1 amplitude := by
    calc
      1 +
          parameterizedDecayingScalePhase scale x =
        phaseMk 1 0 +
          phaseMk 0 amplitude := by
            rw [phaseMk_one]
            rfl
      _ = phaseMk 1 amplitude := by
        rw [phaseMk_add]
        simp
  rw [hid, parameterizedInverseScalePhase,
    phaseMk_mul]
  conv_rhs => rw [← phaseMk_one]
  apply phaseToRaw.injective
  apply QuadraticAlgebra.ext
  · change
      1 *
            (1 /
              parameterizedInverseDenominator scale x) -
          amplitude *
            (-(x * selfDualScaleWeight scale) /
              parameterizedInverseDenominator scale x) =
        1
    dsimp [amplitude]
    rw [parameterizedInverseDenominator]
    field_simp
    ring
  · change
      1 *
            (-(x * selfDualScaleWeight scale) /
              parameterizedInverseDenominator scale x) +
          amplitude *
            (1 /
              parameterizedInverseDenominator scale x) =
        0
    dsimp [amplitude]
    ring

theorem parameterizedInverseScalePhase_mul_identityPhase
    (scale : ℤ)
    (x : ℝ) :
    parameterizedInverseScalePhase scale x *
        (1 + parameterizedDecayingScalePhase scale x) =
      1 := by
  rw [mul_comm,
    identityPhase_mul_parameterizedInverseScalePhase]

/-- Every local inverse block has Euclidean operator modulus at most one. -/
theorem phaseEuclideanModulus_parameterizedInverseScalePhase_le_one
    (scale : ℤ)
    (x : ℝ) :
    phaseEuclideanModulus
        (parameterizedInverseScalePhase scale x) ≤
      1 := by
  rw [phaseEuclideanModulus]
  have hden :
      0 <
        parameterizedInverseDenominator scale x :=
    parameterizedInverseDenominator_pos scale x
  have hinside :
      (phaseRe
            (parameterizedInverseScalePhase scale x)) ^ 2 +
          (phaseIm
            (parameterizedInverseScalePhase scale x)) ^ 2 =
        1 /
          parameterizedInverseDenominator scale x := by
    rw [parameterizedInverseDenominator]
    simp [parameterizedInverseScalePhase,
      parameterizedInverseDenominator]
    field_simp [ne_of_gt hden]
  rw [hinside, Real.sqrt_le_one]
  have hone :
      1 ≤ parameterizedInverseDenominator scale x := by
    exact le_add_of_nonneg_right (sq_nonneg _)
  apply (div_le_iff₀ hden).2
  simpa [parameterizedInverseDenominator] using hone

/-- Coordinatewise inverse action on the infinite marked-scale carrier. -/
def parameterizedInverseAction
    (x : ℝ)
    (state : NativeMarkedScalePhaseCarrier) :
    NativeMarkedScalePhaseCarrier :=
  ⟨fun scale =>
      phaseMultiplicationOperator
        (parameterizedInverseScalePhase scale x)
        (state scale),
    (lp.memℓp state).mono'
      (fun scale => by
        rw [norm_phaseMultiplicationOperator_apply]
        exact
          (mul_le_of_le_one_left
            (norm_nonneg (state scale))
            (phaseEuclideanModulus_parameterizedInverseScalePhase_le_one
              scale x)))⟩

@[simp]
theorem parameterizedInverseAction_apply
    (scale : ℤ)
    (x : ℝ)
    (state : NativeMarkedScalePhaseCarrier) :
    parameterizedInverseAction x state scale =
      phaseMultiplicationOperator
        (parameterizedInverseScalePhase scale x)
        (state scale) :=
  rfl

/-- The explicit inverse action as a real-linear map. -/
def parameterizedInverseLinear
    (x : ℝ) :
    NativeMarkedScalePhaseCarrier →ₗ[ℝ]
      NativeMarkedScalePhaseCarrier where
  toFun := parameterizedInverseAction x
  map_add' left right := by
    apply Subtype.ext
    funext scale
    exact map_add
      (phaseMultiplicationOperator
        (parameterizedInverseScalePhase scale x))
      (left scale) (right scale)
  map_smul' scalar state := by
    apply Subtype.ext
    funext scale
    exact map_smul
      (phaseMultiplicationOperator
        (parameterizedInverseScalePhase scale x))
      scalar (state scale)

theorem norm_parameterizedInverseLinear_apply_le
    (x : ℝ)
    (state : NativeMarkedScalePhaseCarrier) :
    ‖parameterizedInverseLinear x state‖ ≤ ‖state‖ := by
  apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
  intro scale
  change
    ‖phaseMultiplicationOperator
        (parameterizedInverseScalePhase scale x)
        (state scale)‖ ≤
      ‖state scale‖
  rw [norm_phaseMultiplicationOperator_apply]
  exact
    mul_le_of_le_one_left
      (norm_nonneg (state scale))
      (phaseEuclideanModulus_parameterizedInverseScalePhase_le_one
        scale x)

/-- Explicit contractive bounded inverse operator. -/
def parameterizedInverseOperator
    (x : ℝ) :
    NativeMarkedScalePhaseCarrier →L[ℝ]
      NativeMarkedScalePhaseCarrier :=
  (parameterizedInverseLinear x).mkContinuous 1
    (fun state => by
      simpa using
        norm_parameterizedInverseLinear_apply_le x state)

/-- The explicit inverse has operator norm at most one for every parameter. -/
theorem norm_parameterizedInverseOperator_le_one
    (x : ℝ) :
    ‖parameterizedInverseOperator x‖ ≤ 1 := by
  apply
    (parameterizedInverseOperator x).opNorm_le_bound
      zero_le_one
  intro state
  simpa [parameterizedInverseOperator] using
    norm_parameterizedInverseLinear_apply_le x state

@[simp]
theorem parameterizedInverseOperator_apply
    (x : ℝ)
    (state : NativeMarkedScalePhaseCarrier) :
    parameterizedInverseOperator x state =
      parameterizedInverseAction x state :=
  rfl

theorem parameterizedIdentityPlusScaleTransfer_comp_inverse
    (x : ℝ) :
    (parameterizedIdentityPlusScaleTransfer x).comp
        (parameterizedInverseOperator x) =
      ContinuousLinearMap.id ℝ
        NativeMarkedScalePhaseCarrier := by
  apply ContinuousLinearMap.ext
  intro state
  apply Subtype.ext
  funext scale
  rw [ContinuousLinearMap.comp_apply,
    parameterizedIdentityPlusScaleTransfer_apply_at,
    parameterizedInverseOperator_apply,
    parameterizedInverseAction_apply,
    phaseMultiplicationOperator_mul,
    identityPhase_mul_parameterizedInverseScalePhase]
  simpa using
    DFunLike.congr_fun
      phaseMultiplicationOperator_one
      (state scale)

theorem parameterizedInverse_comp_identityPlusScaleTransfer
    (x : ℝ) :
    (parameterizedInverseOperator x).comp
        (parameterizedIdentityPlusScaleTransfer x) =
      ContinuousLinearMap.id ℝ
        NativeMarkedScalePhaseCarrier := by
  apply ContinuousLinearMap.ext
  intro state
  apply Subtype.ext
  funext scale
  rw [ContinuousLinearMap.comp_apply,
    parameterizedInverseOperator_apply,
    parameterizedInverseAction_apply,
    parameterizedIdentityPlusScaleTransfer_apply_at,
    phaseMultiplicationOperator_mul,
    parameterizedInverseScalePhase_mul_identityPhase]
  simpa using
    DFunLike.congr_fun
      phaseMultiplicationOperator_one
      (state scale)

/-- Every identity-plus-parameterized transfer is boundedly invertible. -/
def parameterizedIdentityPlusScaleTransferEquiv
    (x : ℝ) :
    NativeMarkedScalePhaseCarrier ≃L[ℝ]
      NativeMarkedScalePhaseCarrier :=
  ContinuousLinearEquiv.mk
    { toFun := parameterizedIdentityPlusScaleTransfer x
      invFun := parameterizedInverseOperator x
      left_inv := by
        intro state
        have h :=
          DFunLike.congr_fun
            (parameterizedInverse_comp_identityPlusScaleTransfer x)
            state
        simpa using h
      right_inv := by
        intro state
        have h :=
          DFunLike.congr_fun
            (parameterizedIdentityPlusScaleTransfer_comp_inverse x)
            state
        simpa using h
      map_add' :=
        (parameterizedIdentityPlusScaleTransfer x).map_add
      map_smul' :=
        (parameterizedIdentityPlusScaleTransfer x).map_smul }
    (parameterizedIdentityPlusScaleTransfer x).continuous
    (parameterizedInverseOperator x).continuous

/-! ## Finite determinant agreement -/

/--
Every canonical finite block determinant of the operator family is exactly
the existing scalar parameterized determinant product.
-/
theorem det_finiteBlock_eq_parameterizedProduct
    (radius : ℕ)
    (x : ℝ) :
    Matrix.det
        (finiteSymmetricParameterizedBlockMatrix radius x) =
      ∏ scale ∈ symmetricScaleWindow radius,
        (1 +
          x ^ 2 *
            selfDualScaleWeight scale ^ 2) := by
  rw [det_finiteSymmetricParameterizedBlockMatrix]
  rfl

end

end NativeParameterizedScaleOperator
end AnalyticEEP
end HatHull
end EEPRH
