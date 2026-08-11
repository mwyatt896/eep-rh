import EEPRH.AnalyticEEP.NativeOuterReflectionCompletionEEP
import EEPRH.AnalyticEEP.NativeScaleCompatibility

/-!
# The reflected outer-domain completed Euler operator

`NativeOuterReflectionCompletionEEP` constructs an exact completed EEP cell
on the two real rays `σ < 0` and `σ > 1`.  This module lets that cell act on
the native Hat Hilbert completion.  The resulting bounded operator is
positive, self-adjoint, bijective, commutes with PF scale transport, and is
exactly invariant under `σ ↦ 1 - σ`.

The action is still a scalar-line Fold.  Nothing here fills the closed strip
`0 ≤ σ ≤ 1` or creates a non-scalar spectral determinant.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeOuterCompletedEulerScaleCoupling

open scoped QuadraticAlgebra

noncomputable section

open NativeOuterReflectionCompletion

/-- Scalar carried by the reflected outer-domain completed EEP cell. -/
def outerCompletedEulerScaleScalar (σ : ℝ) : ℝ :=
  (outerCompletedEulerEEP σ).re

/-- Strict positivity on the two reflected outer rays. -/
theorem outerCompletedEulerScaleScalar_pos
    {σ : ℝ}
    (hσ : OuterEulerDomain σ) :
    0 < outerCompletedEulerScaleScalar σ :=
  outerCompletedEulerEEP_re_pos hσ

/-- Nonvanishing on the two reflected outer rays. -/
theorem outerCompletedEulerScaleScalar_ne_zero
    {σ : ℝ}
    (hσ : OuterEulerDomain σ) :
    outerCompletedEulerScaleScalar σ ≠ 0 :=
  ne_of_gt (outerCompletedEulerScaleScalar_pos hσ)

/-- The scalar itself satisfies exact critical reflection. -/
theorem outerCompletedEulerScaleScalar_reflect
    {σ : ℝ}
    (hσ : OuterEulerDomain σ) :
    outerCompletedEulerScaleScalar (1 - σ) =
      outerCompletedEulerScaleScalar σ := by
  unfold outerCompletedEulerScaleScalar
  exact congrArg QuadraticAlgebra.re
    (outerCompletedEulerEEP_reflect hσ)

/-- Bounded reflected completed-Euler action on the native Hilbert carrier. -/
def outerCompletedEulerScaleOperator
    (σ : ℝ) :
    AnalyticHilbertCompletion →L[ℝ]
      AnalyticHilbertCompletion :=
  outerCompletedEulerScaleScalar σ •
    ContinuousLinearMap.id ℝ AnalyticHilbertCompletion

@[simp]
theorem outerCompletedEulerScaleOperator_apply
    (σ : ℝ)
    (state : AnalyticHilbertCompletion) :
    outerCompletedEulerScaleOperator σ state =
      outerCompletedEulerScaleScalar σ • state :=
  rfl

/-- The reflected completed operator itself satisfies the critical reflection. -/
theorem outerCompletedEulerScaleOperator_reflect
    {σ : ℝ}
    (hσ : OuterEulerDomain σ) :
    outerCompletedEulerScaleOperator (1 - σ) =
      outerCompletedEulerScaleOperator σ := by
  apply ContinuousLinearMap.ext
  intro state
  simp [outerCompletedEulerScaleScalar_reflect hσ]

/-- Exact norm scaling by the reflected completed scalar. -/
@[simp]
theorem norm_outerCompletedEulerScaleOperator
    (σ : ℝ)
    (state : AnalyticHilbertCompletion) :
    ‖outerCompletedEulerScaleOperator σ state‖ =
      ‖outerCompletedEulerScaleScalar σ‖ * ‖state‖ := by
  rw [outerCompletedEulerScaleOperator_apply, norm_smul]

/-- The reflected completed action commutes with PF scale transport. -/
theorem outerCompletedEulerScaleOperator_commutes_scale
    (σ : ℝ) :
    (outerCompletedEulerScaleOperator σ).comp
        completedNativeScaleOperator =
      completedNativeScaleOperator.comp
        (outerCompletedEulerScaleOperator σ) := by
  apply ContinuousLinearMap.ext
  intro state
  simp

/-- The reflected completed action is symmetric. -/
theorem outerCompletedEulerScaleOperator_isSymmetric
    (σ : ℝ) :
    (outerCompletedEulerScaleOperator σ :
      AnalyticHilbertCompletion →ₗ[ℝ]
        AnalyticHilbertCompletion).IsSymmetric := by
  intro left right
  simp [inner_smul_left, inner_smul_right]

/-- The reflected completed action is self-adjoint. -/
theorem outerCompletedEulerScaleOperator_isSelfAdjoint
    (σ : ℝ) :
    IsSelfAdjoint (outerCompletedEulerScaleOperator σ) :=
  (outerCompletedEulerScaleOperator_isSymmetric σ).isSelfAdjoint

/-- Its quadratic form is nonnegative everywhere on the two outer rays. -/
theorem outerCompletedEulerScaleOperator_inner_nonneg
    {σ : ℝ}
    (hσ : OuterEulerDomain σ)
    (state : AnalyticHilbertCompletion) :
    0 ≤ inner ℝ
      (outerCompletedEulerScaleOperator σ state) state := by
  rw [outerCompletedEulerScaleOperator_apply, inner_smul_left]
  exact mul_nonneg
    (le_of_lt (outerCompletedEulerScaleScalar_pos hσ))
    real_inner_self_nonneg

/-- Explicit inverse of the reflected completed action. -/
def outerCompletedEulerScaleInverse
    (σ : ℝ) :
    AnalyticHilbertCompletion →L[ℝ]
      AnalyticHilbertCompletion :=
  (outerCompletedEulerScaleScalar σ)⁻¹ •
    ContinuousLinearMap.id ℝ AnalyticHilbertCompletion

/-- The inverse is two-sided throughout the outer domain. -/
theorem outerCompletedEulerScaleOperator_comp_inverse
    {σ : ℝ}
    (hσ : OuterEulerDomain σ) :
    (outerCompletedEulerScaleOperator σ).comp
        (outerCompletedEulerScaleInverse σ) =
      ContinuousLinearMap.id ℝ AnalyticHilbertCompletion := by
  apply ContinuousLinearMap.ext
  intro state
  simp [outerCompletedEulerScaleInverse,
    outerCompletedEulerScaleScalar_ne_zero hσ]

/-- Bijectivity throughout the outer domain. -/
theorem outerCompletedEulerScaleOperator_bijective
    {σ : ℝ}
    (hσ : OuterEulerDomain σ) :
    Function.Bijective
      (outerCompletedEulerScaleOperator σ) := by
  constructor
  · intro left right heq
    have h := congrArg
      (outerCompletedEulerScaleInverse σ) heq
    simpa [outerCompletedEulerScaleInverse,
      outerCompletedEulerScaleScalar_ne_zero hσ] using h
  · intro state
    refine ⟨outerCompletedEulerScaleInverse σ state, ?_⟩
    have h := congrArg
      (fun operator :
        AnalyticHilbertCompletion →L[ℝ] AnalyticHilbertCompletion =>
          operator state)
      (outerCompletedEulerScaleOperator_comp_inverse hσ)
    simpa using h

/-- Complete theorem package on the reflected outer-domain operator. -/
theorem nativeOuterCompletedEulerScaleCoupling_characterization
    {σ : ℝ}
    (hσ : OuterEulerDomain σ) :
    outerCompletedEulerScaleOperator (1 - σ) =
        outerCompletedEulerScaleOperator σ ∧
      IsSelfAdjoint (outerCompletedEulerScaleOperator σ) ∧
      (∀ state : AnalyticHilbertCompletion,
        0 ≤ inner ℝ
          (outerCompletedEulerScaleOperator σ state) state) ∧
      Function.Bijective
        (outerCompletedEulerScaleOperator σ) ∧
      (outerCompletedEulerScaleOperator σ).comp
          completedNativeScaleOperator =
        completedNativeScaleOperator.comp
          (outerCompletedEulerScaleOperator σ) :=
  ⟨outerCompletedEulerScaleOperator_reflect hσ,
    outerCompletedEulerScaleOperator_isSelfAdjoint σ,
    outerCompletedEulerScaleOperator_inner_nonneg hσ,
    outerCompletedEulerScaleOperator_bijective hσ,
    outerCompletedEulerScaleOperator_commutes_scale σ⟩

end

end NativeOuterCompletedEulerScaleCoupling
end AnalyticEEP
end HatHull
end EEPRH
