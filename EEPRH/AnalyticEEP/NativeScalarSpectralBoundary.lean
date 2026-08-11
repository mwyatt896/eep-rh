import EEPRH.AnalyticEEP.NativePositiveRealCompletedEulerScaleCoupling
import EEPRH.AnalyticEEP.NativeOuterCompletedEulerScaleCoupling

/-!
# The exact spectral boundary of the current completed-Euler action

The native completed-Euler operators constructed so far are scalar Fold
actions on the Hat Hilbert completion.  This file records the precise
consequence: every nonzero eigenvector has the same eigenvalue, and on the
proved positive/outer domains the kernel is trivial.

This is useful positive information and a sharp boundary.  It prevents a
scalar-line action from being mistaken for the still-missing non-scalar Euler
operator whose spectral determinant could encode nontrivial zeros.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeScalarSpectralBoundary

open scoped QuadraticAlgebra

noncomputable section

open NativePositiveRealCompletedEulerScaleCoupling
open NativeOuterCompletedEulerScaleCoupling

/-- A nonzero eigenvector of the positive-real completed action can carry only
its defining scalar as eigenvalue. -/
theorem completedEulerScaleOperator_eigenvalue_unique
    (σ μ : ℝ)
    (state : AnalyticHilbertCompletion)
    (hstate : state ≠ 0)
    (heigen :
      completedEulerScaleOperator σ state = μ • state) :
    μ = completedEulerScaleScalar σ := by
  have hzero :
      (completedEulerScaleScalar σ - μ) • state = 0 := by
    rw [sub_smul, ← heigen]
    simp
  have hcoeff :
      completedEulerScaleScalar σ - μ = 0 :=
    (smul_eq_zero.mp hzero).resolve_right hstate
  exact (sub_eq_zero.mp hcoeff).symm

/-- Exact eigen-equation characterization away from the zero vector. -/
theorem completedEulerScaleOperator_eigen_iff
    (σ μ : ℝ)
    (state : AnalyticHilbertCompletion)
    (hstate : state ≠ 0) :
    completedEulerScaleOperator σ state = μ • state ↔
      μ = completedEulerScaleScalar σ := by
  constructor
  · exact completedEulerScaleOperator_eigenvalue_unique σ μ state hstate
  · intro hμ
    simp [hμ]

/-- On the proved convergence ray, the completed scalar action has no
nontrivial kernel. -/
theorem completedEulerScaleOperator_apply_eq_zero_iff
    {σ : ℝ}
    (hσ : 1 < σ)
    (state : AnalyticHilbertCompletion) :
    completedEulerScaleOperator σ state = 0 ↔ state = 0 := by
  constructor
  · intro hzero
    apply (completedEulerScaleOperator_bijective hσ).1
    simpa using hzero
  · intro hstate
    simp [hstate]

/-- The same eigenvalue rigidity holds for the reflected outer-ray action. -/
theorem outerCompletedEulerScaleOperator_eigenvalue_unique
    (σ μ : ℝ)
    (state : AnalyticHilbertCompletion)
    (hstate : state ≠ 0)
    (heigen :
      outerCompletedEulerScaleOperator σ state = μ • state) :
    μ = outerCompletedEulerScaleScalar σ := by
  have hzero :
      (outerCompletedEulerScaleScalar σ - μ) • state = 0 := by
    rw [sub_smul, ← heigen]
    simp
  have hcoeff :
      outerCompletedEulerScaleScalar σ - μ = 0 :=
    (smul_eq_zero.mp hzero).resolve_right hstate
  exact (sub_eq_zero.mp hcoeff).symm

/-- Exact outer-ray eigen-equation characterization away from zero. -/
theorem outerCompletedEulerScaleOperator_eigen_iff
    (σ μ : ℝ)
    (state : AnalyticHilbertCompletion)
    (hstate : state ≠ 0) :
    outerCompletedEulerScaleOperator σ state = μ • state ↔
      μ = outerCompletedEulerScaleScalar σ := by
  constructor
  · exact
      outerCompletedEulerScaleOperator_eigenvalue_unique
        σ μ state hstate
  · intro hμ
    simp [hμ]

/-- The reflected outer-domain operator also has no nontrivial kernel. -/
theorem outerCompletedEulerScaleOperator_apply_eq_zero_iff
    {σ : ℝ}
    (hσ : NativeOuterReflectionCompletion.OuterEulerDomain σ)
    (state : AnalyticHilbertCompletion) :
    outerCompletedEulerScaleOperator σ state = 0 ↔ state = 0 := by
  constructor
  · intro hzero
    apply (outerCompletedEulerScaleOperator_bijective hσ).1
    simpa using hzero
  · intro hstate
    simp [hstate]

/-- Sharp summary: the current completed action is invertible on its proved
domain and its entire nonzero eigenvalue data is one scalar. -/
theorem currentCompletedEulerAction_scalar_boundary
    {σ : ℝ}
    (hσ : 1 < σ) :
    (∀ state : AnalyticHilbertCompletion,
      completedEulerScaleOperator σ state = 0 ↔ state = 0) ∧
    (∀ (μ : ℝ) (state : AnalyticHilbertCompletion),
      state ≠ 0 →
      (completedEulerScaleOperator σ state = μ • state ↔
        μ = completedEulerScaleScalar σ)) :=
  ⟨completedEulerScaleOperator_apply_eq_zero_iff hσ,
    fun μ state hstate =>
      completedEulerScaleOperator_eigen_iff σ μ state hstate⟩

end

end NativeScalarSpectralBoundary
end AnalyticEEP
end HatHull
end EEPRH
