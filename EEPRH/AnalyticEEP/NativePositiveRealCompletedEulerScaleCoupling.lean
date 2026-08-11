import EEPRH.AnalyticEEP.NativePositiveRealCompletedEulerEEP
import EEPRH.AnalyticEEP.NativeScaleCompatibility

/-!
# The full positive-real completed Euler Fold on the native Hat Hilbert carrier

This module lets the complete three-factor EEP cell

`pole reservoir · native Gamma(σ/2) · all-prime Euler(σ)`

act on finite Hat cylinders, their PF direct limit, and the native Hilbert
completion.  The action is exactly fixed-carrier scalar-line Hat Fold.  For
every `σ > 1` it is positive, self-adjoint, boundedly invertible, and commutes
with native PF scale transport.

This closes the operator construction on the proved convergence half-plane.
It does not extend the completed cell across `σ = 1`, prove a functional
equation, construct a non-scalar spectral determinant, or imply RH.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePositiveRealCompletedEulerScaleCoupling

open scoped Topology QuadraticAlgebra

noncomputable section

open NativePositiveRealCompletedEuler

/-- Real scalar carried by the full native completed Euler cell. -/
def completedEulerScaleScalar (σ : ℝ) : ℝ :=
  (positiveRealCompletedEulerEEP σ).re

/-- The full native completed Euler cell itself. -/
def completedEulerScaleCell
    (σ : ℝ) :
    NativeAnalyticEuler.AnalyticCarrier :=
  positiveRealCompletedEulerEEP σ

/-- The full completed cell lies exactly on its scalar line. -/
theorem completedEulerScaleCell_eq_scalar
    (σ : ℝ) :
    completedEulerScaleCell σ =
      NativeAnalyticEuler.analyticScalar
        (completedEulerScaleScalar σ) := by
  ext
  · rfl
  · exact positiveRealCompletedEulerEEP_hat σ

/-- Strict positivity of the completed scalar on its proved domain. -/
theorem completedEulerScaleScalar_pos
    {σ : ℝ}
    (hσ : 1 < σ) :
    0 < completedEulerScaleScalar σ :=
  positiveRealCompletedEulerEEP_re_pos hσ

/-- Nonvanishing of the completed scalar on its proved domain. -/
theorem completedEulerScaleScalar_ne_zero
    {σ : ℝ}
    (hσ : 1 < σ) :
    completedEulerScaleScalar σ ≠ 0 :=
  ne_of_gt (completedEulerScaleScalar_pos hσ)

/-- Hat Fold by the completed cell is ordinary scalar action internally. -/
theorem analyticFold_completedEulerScaleCell_scalar
    (σ amplitude : ℝ) :
    NativeAnalyticEuler.analyticFold
        (completedEulerScaleCell σ)
        (NativeAnalyticEuler.analyticScalar amplitude) =
      NativeAnalyticEuler.analyticScalar
        (completedEulerScaleScalar σ * amplitude) := by
  rw [completedEulerScaleCell_eq_scalar]
  exact
    (NativeAnalyticEuler.analyticScalar_mul
      (completedEulerScaleScalar σ) amplitude).symm

/-! ## Finite cylinders and the algebraic direct limit -/

/-- Full completed Euler Fold on one finite legal Hat cylinder. -/
def finiteCompletedEulerScaleOperator
    (σ : ℝ)
    (level : ℕ) :
    AnalyticTowerObject level →L[ℝ]
      AnalyticTowerObject level :=
  completedEulerScaleScalar σ •
    ContinuousLinearMap.id ℝ (AnalyticTowerObject level)

@[simp]
theorem finiteCompletedEulerScaleOperator_apply
    (σ : ℝ)
    (level : ℕ)
    (state : AnalyticTowerObject level) :
    finiteCompletedEulerScaleOperator σ level state =
      completedEulerScaleScalar σ • state :=
  rfl

/-- The finite completed action commutes with every PF refinement. -/
theorem finiteCompletedEulerScaleOperator_refine
    (σ : ℝ)
    {source target : ℕ}
    (h : source ≤ target)
    (state : AnalyticTowerObject source) :
    finiteCompletedEulerScaleOperator σ target
        (finiteNativeScaleOperator h state) =
      finiteNativeScaleOperator h
        (finiteCompletedEulerScaleOperator σ source state) := by
  simp

/-- Full completed Euler action on the algebraic PF direct limit. -/
def algebraicCompletedEulerScaleOperator
    (σ : ℝ) :
    AnalyticLinearDirectLimit →ₗ[ℝ]
      AnalyticLinearDirectLimit :=
  completedEulerScaleScalar σ • LinearMap.id

@[simp]
theorem algebraicCompletedEulerScaleOperator_apply
    (σ : ℝ)
    (state : AnalyticLinearDirectLimit) :
    algebraicCompletedEulerScaleOperator σ state =
      completedEulerScaleScalar σ • state :=
  rfl

/-- The algebraic action descends from every finite cylinder. -/
theorem algebraicCompletedEulerScaleOperator_finite
    (σ : ℝ)
    (level : ℕ)
    (state : AnalyticTowerObject level) :
    algebraicCompletedEulerScaleOperator σ
        (cylinderToAnalyticLinearLimit level state) =
      cylinderToAnalyticLinearLimit level
        (finiteCompletedEulerScaleOperator σ level state) := by
  simp

/-- The algebraic completed action commutes with PF scale transport. -/
theorem algebraicCompletedEulerScaleOperator_commutes_scale
    (σ : ℝ) :
    (algebraicCompletedEulerScaleOperator σ).comp
        algebraicNativeScaleOperator.toLinearMap =
      algebraicNativeScaleOperator.toLinearMap.comp
        (algebraicCompletedEulerScaleOperator σ) := by
  apply LinearMap.ext
  intro state
  simp

/-! ## The native Hilbert completion -/

/-- Bounded full completed Euler action on the native Hilbert completion. -/
def completedEulerScaleOperator
    (σ : ℝ) :
    AnalyticHilbertCompletion →L[ℝ]
      AnalyticHilbertCompletion :=
  completedEulerScaleScalar σ •
    ContinuousLinearMap.id ℝ AnalyticHilbertCompletion

@[simp]
theorem completedEulerScaleOperator_apply
    (σ : ℝ)
    (state : AnalyticHilbertCompletion) :
    completedEulerScaleOperator σ state =
      completedEulerScaleScalar σ • state :=
  rfl

/-- Exact norm scaling on the native Hilbert completion. -/
@[simp]
theorem norm_completedEulerScaleOperator
    (σ : ℝ)
    (state : AnalyticHilbertCompletion) :
    ‖completedEulerScaleOperator σ state‖ =
      ‖completedEulerScaleScalar σ‖ * ‖state‖ := by
  rw [completedEulerScaleOperator_apply, norm_smul]

/-- The completed action extends the algebraic action. -/
theorem completedEulerScaleOperator_algebraic
    (σ : ℝ)
    (state : AnalyticLinearDirectLimit) :
    completedEulerScaleOperator σ
        (analyticLinearLimitToCompletion state) =
      analyticLinearLimitToCompletion
        (algebraicCompletedEulerScaleOperator σ state) := by
  simp

/-- The completed action extends every finite-cylinder action. -/
theorem completedEulerScaleOperator_finite
    (σ : ℝ)
    (level : ℕ)
    (state : AnalyticTowerObject level) :
    completedEulerScaleOperator σ
        (cylinderToAnalyticHilbertCompletion level state) =
      cylinderToAnalyticHilbertCompletion level
        (finiteCompletedEulerScaleOperator σ level state) := by
  simp

/-- The full completed action commutes with induced PF scale transport. -/
theorem completedEulerScaleOperator_commutes_scale
    (σ : ℝ) :
    (completedEulerScaleOperator σ).comp
        completedNativeScaleOperator =
      completedNativeScaleOperator.comp
        (completedEulerScaleOperator σ) := by
  apply ContinuousLinearMap.ext
  intro state
  simp

/-- The full completed scalar action is symmetric. -/
theorem completedEulerScaleOperator_isSymmetric
    (σ : ℝ) :
    (completedEulerScaleOperator σ :
      AnalyticHilbertCompletion →ₗ[ℝ]
        AnalyticHilbertCompletion).IsSymmetric := by
  intro left right
  simp [inner_smul_left, inner_smul_right]

/-- The full completed scalar action is self-adjoint. -/
theorem completedEulerScaleOperator_isSelfAdjoint
    (σ : ℝ) :
    IsSelfAdjoint (completedEulerScaleOperator σ) :=
  (completedEulerScaleOperator_isSymmetric σ).isSelfAdjoint

/-- Its quadratic form is strictly nonnegative on the proved domain. -/
theorem completedEulerScaleOperator_inner_nonneg
    {σ : ℝ}
    (hσ : 1 < σ)
    (state : AnalyticHilbertCompletion) :
    0 ≤ inner ℝ (completedEulerScaleOperator σ state) state := by
  rw [completedEulerScaleOperator_apply, inner_smul_left]
  exact mul_nonneg
    (le_of_lt (completedEulerScaleScalar_pos hσ))
    real_inner_self_nonneg

/-! ## Exact bounded inverse -/

/-- Explicit inverse of the completed Euler action. -/
def completedEulerScaleInverse
    (σ : ℝ) :
    AnalyticHilbertCompletion →L[ℝ]
      AnalyticHilbertCompletion :=
  (completedEulerScaleScalar σ)⁻¹ •
    ContinuousLinearMap.id ℝ AnalyticHilbertCompletion

@[simp]
theorem completedEulerScaleInverse_apply
    (σ : ℝ)
    (state : AnalyticHilbertCompletion) :
    completedEulerScaleInverse σ state =
      (completedEulerScaleScalar σ)⁻¹ • state :=
  rfl

/-- The explicit inverse is a left inverse for every `σ > 1`. -/
theorem completedEulerScaleInverse_comp
    {σ : ℝ}
    (hσ : 1 < σ) :
    (completedEulerScaleInverse σ).comp
        (completedEulerScaleOperator σ) =
      ContinuousLinearMap.id ℝ AnalyticHilbertCompletion := by
  apply ContinuousLinearMap.ext
  intro state
  simp [completedEulerScaleScalar_ne_zero hσ]

/-- The explicit inverse is a right inverse for every `σ > 1`. -/
theorem completedEulerScaleOperator_comp_inverse
    {σ : ℝ}
    (hσ : 1 < σ) :
    (completedEulerScaleOperator σ).comp
        (completedEulerScaleInverse σ) =
      ContinuousLinearMap.id ℝ AnalyticHilbertCompletion := by
  apply ContinuousLinearMap.ext
  intro state
  simp [completedEulerScaleScalar_ne_zero hσ]

/-- The completed action is bijective throughout the proved domain. -/
theorem completedEulerScaleOperator_bijective
    {σ : ℝ}
    (hσ : 1 < σ) :
    Function.Bijective (completedEulerScaleOperator σ) := by
  constructor
  · intro left right heq
    have h := congrArg (completedEulerScaleInverse σ) heq
    simpa [completedEulerScaleScalar_ne_zero hσ] using h
  · intro state
    refine ⟨completedEulerScaleInverse σ state, ?_⟩
    have h := congrArg
      (fun operator :
        AnalyticHilbertCompletion →L[ℝ] AnalyticHilbertCompletion =>
          operator state)
      (completedEulerScaleOperator_comp_inverse hσ)
    simpa using h

/-! ## Integral agreement and achieved boundary -/

/-- The full scalar agrees exactly with the earlier integral completion. -/
theorem completedEulerScaleScalar_natCast
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    completedEulerScaleScalar (k.1 : ℝ) =
      (NativeCompletedEuler.nativeCompletedEulerEEP k).re := by
  unfold completedEulerScaleScalar
  exact congrArg QuadraticAlgebra.re
    (positiveRealCompletedEulerEEP_natCast k hk)

/-- Summary of the complete operator theorem on the convergence ray. -/
theorem nativeCompletedEulerScaleCouplingBoundary
    {σ : ℝ}
    (hσ : 1 < σ) :
    (∀ state : AnalyticHilbertCompletion,
        0 ≤ inner ℝ (completedEulerScaleOperator σ state) state) ∧
      IsSelfAdjoint (completedEulerScaleOperator σ) ∧
      Function.Bijective (completedEulerScaleOperator σ) ∧
      (completedEulerScaleOperator σ).comp
          completedNativeScaleOperator =
        completedNativeScaleOperator.comp
          (completedEulerScaleOperator σ) :=
  ⟨completedEulerScaleOperator_inner_nonneg hσ,
    completedEulerScaleOperator_isSelfAdjoint σ,
    completedEulerScaleOperator_bijective hσ,
    completedEulerScaleOperator_commutes_scale σ⟩

end

end NativePositiveRealCompletedEulerScaleCoupling
end AnalyticEEP
end HatHull
end EEPRH
