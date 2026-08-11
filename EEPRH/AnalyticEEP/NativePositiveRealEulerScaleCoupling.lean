import EEPRH.AnalyticEEP.NativePositiveRealEulerEEP
import EEPRH.AnalyticEEP.NativeEulerScaleCoupling

/-!
# Positive-real native Euler coupling on the analytic Hat tower

`NativePositiveRealEulerEEP` proves convergence and strict positivity of the
native all-prime EEP Euler value for every real exponent `σ > 1`.  This file
acts by that scalar-line Hat value on:

* every finite legal Hat cylinder;
* the algebraic PF direct limit; and
* the completed native analytic Hilbert carrier.

The operators commute with PF refinement and induced native scale transport.
On the completed carrier they are bounded, self-adjoint, have nonnegative
quadratic form, and possess an explicit bounded inverse.  At positive natural
exponents `k ≥ 2`, every definition agrees exactly with
`NativeEulerScaleCoupling`.

This is still scalar coupling on the proved convergence half-plane.  It does
not construct analytic continuation, a functional equation, a non-scalar
Euler spectral sector, a spectral determinant, a critical-line theorem, or
an RH implication.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePositiveRealEulerScaleCoupling

open scoped BigOperators Topology QuadraticAlgebra

noncomputable section

/-- The proved positive-real EEP Euler scalar. -/
abbrev positiveRealEulerScaleScalar (σ : ℝ) : ℝ :=
  NativePositiveRealEuler.realAllPrimeEulerValue σ

/-- The same value as a native quadratic Hat scalar-line cell. -/
abbrev positiveRealEulerScaleCell
    (σ : ℝ) :
    NativeAnalyticEuler.AnalyticCarrier :=
  NativePositiveRealEuler.analyticAllPrimeEulerValue σ

/-- Scalar-line Hat `Fold` realizes multiplication by the Euler value. -/
theorem analyticFold_positiveRealEulerScaleCell_scalar
    (σ amplitude : ℝ) :
    NativeAnalyticEuler.analyticFold
        (positiveRealEulerScaleCell σ)
        (NativeAnalyticEuler.analyticScalar amplitude) =
      NativeAnalyticEuler.analyticScalar
        (positiveRealEulerScaleScalar σ * amplitude) := by
  change
    NativeAnalyticEuler.analyticFold
        (NativeAnalyticEuler.analyticScalar
          (NativePositiveRealEuler.realAllPrimeEulerValue σ))
        (NativeAnalyticEuler.analyticScalar amplitude) =
      NativeAnalyticEuler.analyticScalar
        (NativePositiveRealEuler.realAllPrimeEulerValue σ * amplitude)
  exact
    (NativeAnalyticEuler.analyticScalar_mul
      (NativePositiveRealEuler.realAllPrimeEulerValue σ)
      amplitude).symm

/-! ## Finite-cylinder action -/

/-- Positive-real Euler scalar-line Fold on one finite Hat cylinder. -/
def positiveRealFiniteEulerScaleOperator
    (σ : ℝ)
    (level : ℕ) :
    AnalyticTowerObject level →L[ℝ]
      AnalyticTowerObject level :=
  positiveRealEulerScaleScalar σ •
    ContinuousLinearMap.id ℝ (AnalyticTowerObject level)

@[simp]
theorem positiveRealFiniteEulerScaleOperator_apply
    (σ : ℝ)
    (level : ℕ)
    (state : AnalyticTowerObject level) :
    positiveRealFiniteEulerScaleOperator σ level state =
      positiveRealEulerScaleScalar σ • state :=
  rfl

/-- The finite action commutes with every PF refinement. -/
theorem positiveRealFiniteEulerScaleOperator_refine
    (σ : ℝ)
    {source target : ℕ}
    (h : source ≤ target)
    (state : AnalyticTowerObject source) :
    positiveRealFiniteEulerScaleOperator σ target
        (finiteNativeScaleOperator h state) =
      finiteNativeScaleOperator h
        (positiveRealFiniteEulerScaleOperator σ source state) := by
  simp

/-- Operator form of finite-scale commutation. -/
theorem positiveRealFiniteEulerScaleOperator_commutes_scale
    (σ : ℝ)
    {source target : ℕ}
    (h : source ≤ target) :
    (positiveRealFiniteEulerScaleOperator σ target).comp
        (finiteNativeScaleOperator h).toContinuousLinearMap =
      (finiteNativeScaleOperator h).toContinuousLinearMap.comp
        (positiveRealFiniteEulerScaleOperator σ source) := by
  apply ContinuousLinearMap.ext
  intro state
  change
    positiveRealFiniteEulerScaleOperator σ target
        (finiteNativeScaleOperator h state) =
      finiteNativeScaleOperator h
        (positiveRealFiniteEulerScaleOperator σ source state)
  exact positiveRealFiniteEulerScaleOperator_refine σ h state

/-- Exact finite-cylinder norm scaling. -/
@[simp]
theorem norm_positiveRealFiniteEulerScaleOperator
    (σ : ℝ)
    (level : ℕ)
    (state : AnalyticTowerObject level) :
    ‖positiveRealFiniteEulerScaleOperator σ level state‖ =
      ‖positiveRealEulerScaleScalar σ‖ * ‖state‖ := by
  rw [positiveRealFiniteEulerScaleOperator_apply, norm_smul]

/-! ## Algebraic direct-limit action -/

/-- Positive-real Euler scalar action on the algebraic PF direct limit. -/
def positiveRealAlgebraicEulerScaleOperator
    (σ : ℝ) :
    AnalyticLinearDirectLimit →ₗ[ℝ]
      AnalyticLinearDirectLimit :=
  positiveRealEulerScaleScalar σ • LinearMap.id

@[simp]
theorem positiveRealAlgebraicEulerScaleOperator_apply
    (σ : ℝ)
    (state : AnalyticLinearDirectLimit) :
    positiveRealAlgebraicEulerScaleOperator σ state =
      positiveRealEulerScaleScalar σ • state :=
  rfl

/-- The algebraic action descends from every finite cylinder. -/
theorem positiveRealAlgebraicEulerScaleOperator_finite
    (σ : ℝ)
    (level : ℕ)
    (state : AnalyticTowerObject level) :
    positiveRealAlgebraicEulerScaleOperator σ
        (cylinderToAnalyticLinearLimit level state) =
      cylinderToAnalyticLinearLimit level
        (positiveRealFiniteEulerScaleOperator σ level state) := by
  simp

/-- The algebraic action commutes with induced PF scale transport. -/
theorem positiveRealAlgebraicEulerScaleOperator_commutes_scale
    (σ : ℝ) :
    (positiveRealAlgebraicEulerScaleOperator σ).comp
        algebraicNativeScaleOperator.toLinearMap =
      algebraicNativeScaleOperator.toLinearMap.comp
        (positiveRealAlgebraicEulerScaleOperator σ) := by
  apply LinearMap.ext
  intro state
  simp

/-! ## Hilbert-completion action -/

/-- Bounded positive-real Euler scalar action on the Hilbert completion. -/
def positiveRealCompletedEulerScaleOperator
    (σ : ℝ) :
    AnalyticHilbertCompletion →L[ℝ]
      AnalyticHilbertCompletion :=
  positiveRealEulerScaleScalar σ •
    ContinuousLinearMap.id ℝ AnalyticHilbertCompletion

@[simp]
theorem positiveRealCompletedEulerScaleOperator_apply
    (σ : ℝ)
    (state : AnalyticHilbertCompletion) :
    positiveRealCompletedEulerScaleOperator σ state =
      positiveRealEulerScaleScalar σ • state :=
  rfl

/-- Exact norm scaling on the completion. -/
@[simp]
theorem norm_positiveRealCompletedEulerScaleOperator
    (σ : ℝ)
    (state : AnalyticHilbertCompletion) :
    ‖positiveRealCompletedEulerScaleOperator σ state‖ =
      ‖positiveRealEulerScaleScalar σ‖ * ‖state‖ := by
  rw [positiveRealCompletedEulerScaleOperator_apply, norm_smul]

/-- The completed action extends the algebraic direct-limit action. -/
theorem positiveRealCompletedEulerScaleOperator_algebraic
    (σ : ℝ)
    (state : AnalyticLinearDirectLimit) :
    positiveRealCompletedEulerScaleOperator σ
        (analyticLinearLimitToCompletion state) =
      analyticLinearLimitToCompletion
        (positiveRealAlgebraicEulerScaleOperator σ state) := by
  simp

/-- The completed action extends every finite-cylinder action. -/
theorem positiveRealCompletedEulerScaleOperator_finite
    (σ : ℝ)
    (level : ℕ)
    (state : AnalyticTowerObject level) :
    positiveRealCompletedEulerScaleOperator σ
        (cylinderToAnalyticHilbertCompletion level state) =
      cylinderToAnalyticHilbertCompletion level
        (positiveRealFiniteEulerScaleOperator σ level state) := by
  simp

/-- The completed action commutes with induced PF scale transport. -/
theorem positiveRealCompletedEulerScaleOperator_commutes_scale
    (σ : ℝ) :
    (positiveRealCompletedEulerScaleOperator σ).comp
        completedNativeScaleOperator =
      completedNativeScaleOperator.comp
        (positiveRealCompletedEulerScaleOperator σ) := by
  apply ContinuousLinearMap.ext
  intro state
  simp

/-- The positive-real scalar action is symmetric. -/
theorem positiveRealCompletedEulerScaleOperator_isSymmetric
    (σ : ℝ) :
    (positiveRealCompletedEulerScaleOperator σ :
      AnalyticHilbertCompletion →ₗ[ℝ]
        AnalyticHilbertCompletion).IsSymmetric := by
  intro left right
  simp [inner_smul_left, inner_smul_right]

/-- The positive-real scalar action is self-adjoint. -/
theorem positiveRealCompletedEulerScaleOperator_isSelfAdjoint
    (σ : ℝ) :
    IsSelfAdjoint
      (positiveRealCompletedEulerScaleOperator σ) :=
  (positiveRealCompletedEulerScaleOperator_isSymmetric σ).isSelfAdjoint

/-- Its quadratic form is nonnegative throughout the proved domain. -/
theorem positiveRealCompletedEulerScaleOperator_inner_nonneg
    {σ : ℝ}
    (hσ : 1 < σ)
    (state : AnalyticHilbertCompletion) :
    0 ≤ inner ℝ
      (positiveRealCompletedEulerScaleOperator σ state)
      state := by
  rw [positiveRealCompletedEulerScaleOperator_apply,
    inner_smul_left]
  exact mul_nonneg
    (le_of_lt
      (NativePositiveRealEuler.realAllPrimeEulerValue_pos hσ))
    real_inner_self_nonneg

/-- Explicit bounded inverse of the positive-real completed action. -/
def positiveRealCompletedEulerScaleInverse
    (σ : ℝ) :
    AnalyticHilbertCompletion →L[ℝ]
      AnalyticHilbertCompletion :=
  (positiveRealEulerScaleScalar σ)⁻¹ •
    ContinuousLinearMap.id ℝ AnalyticHilbertCompletion

@[simp]
theorem positiveRealCompletedEulerScaleInverse_apply
    (σ : ℝ)
    (state : AnalyticHilbertCompletion) :
    positiveRealCompletedEulerScaleInverse σ state =
      (positiveRealEulerScaleScalar σ)⁻¹ • state :=
  rfl

/-- The explicit inverse is a left inverse for `σ > 1`. -/
theorem positiveRealCompletedEulerScaleInverse_comp
    {σ : ℝ}
    (hσ : 1 < σ) :
    (positiveRealCompletedEulerScaleInverse σ).comp
        (positiveRealCompletedEulerScaleOperator σ) =
      ContinuousLinearMap.id ℝ AnalyticHilbertCompletion := by
  apply ContinuousLinearMap.ext
  intro state
  simp
    [NativePositiveRealEuler.realAllPrimeEulerValue_ne_zero hσ]

/-- The explicit inverse is a right inverse for `σ > 1`. -/
theorem positiveRealCompletedEulerScaleOperator_comp_inverse
    {σ : ℝ}
    (hσ : 1 < σ) :
    (positiveRealCompletedEulerScaleOperator σ).comp
        (positiveRealCompletedEulerScaleInverse σ) =
      ContinuousLinearMap.id ℝ AnalyticHilbertCompletion := by
  apply ContinuousLinearMap.ext
  intro state
  simp
    [NativePositiveRealEuler.realAllPrimeEulerValue_ne_zero hσ]

/-- Injectivity of the completed positive-real action. -/
theorem positiveRealCompletedEulerScaleOperator_injective
    {σ : ℝ}
    (hσ : 1 < σ) :
    Function.Injective
      (positiveRealCompletedEulerScaleOperator σ) := by
  intro left right heq
  have h :=
    congrArg
      (positiveRealCompletedEulerScaleInverse σ)
      heq
  simpa
    [NativePositiveRealEuler.realAllPrimeEulerValue_ne_zero hσ]
    using h

/-- Surjectivity of the completed positive-real action. -/
theorem positiveRealCompletedEulerScaleOperator_surjective
    {σ : ℝ}
    (hσ : 1 < σ) :
    Function.Surjective
      (positiveRealCompletedEulerScaleOperator σ) := by
  intro state
  refine
    ⟨positiveRealCompletedEulerScaleInverse σ state, ?_⟩
  have h :=
    congrArg
      (fun operator :
        AnalyticHilbertCompletion →L[ℝ]
          AnalyticHilbertCompletion =>
        operator state)
      (positiveRealCompletedEulerScaleOperator_comp_inverse hσ)
  simpa using h

/-! ## Agreement with the integral construction -/

/-- Scalar agreement at every positive natural exponent `k ≥ 2`. -/
theorem positiveRealEulerScaleScalar_natCast
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    positiveRealEulerScaleScalar (k.1 : ℝ) =
      NativeEulerScaleCoupling.eulerScaleScalar k :=
  NativePositiveRealEuler.realAllPrimeEulerValue_natCast k hk

/-- Hat-cell agreement at every positive natural exponent `k ≥ 2`. -/
theorem positiveRealEulerScaleCell_natCast
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    positiveRealEulerScaleCell (k.1 : ℝ) =
      NativeEulerScaleCoupling.eulerScaleCell k :=
  NativePositiveRealEuler.analyticAllPrimeEulerValue_natCast k hk

/-- Finite-cylinder operators recover the integral construction. -/
theorem positiveRealFiniteEulerScaleOperator_natCast
    (k : ℕ+)
    (hk : 2 ≤ k.1)
    (level : ℕ) :
    positiveRealFiniteEulerScaleOperator (k.1 : ℝ) level =
      NativeEulerScaleCoupling.finiteEulerScaleOperator k level := by
  apply ContinuousLinearMap.ext
  intro state
  simp [positiveRealEulerScaleScalar_natCast k hk]

/-- Algebraic direct-limit operators recover the integral construction. -/
theorem positiveRealAlgebraicEulerScaleOperator_natCast
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    positiveRealAlgebraicEulerScaleOperator (k.1 : ℝ) =
      NativeEulerScaleCoupling.algebraicEulerScaleOperator k := by
  apply LinearMap.ext
  intro state
  simp [positiveRealEulerScaleScalar_natCast k hk]

/-- Completed operators recover the integral construction. -/
theorem positiveRealCompletedEulerScaleOperator_natCast
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    positiveRealCompletedEulerScaleOperator (k.1 : ℝ) =
      NativeEulerScaleCoupling.completedEulerScaleOperator k := by
  apply ContinuousLinearMap.ext
  intro state
  simp [positiveRealEulerScaleScalar_natCast k hk]

/-- Explicit inverses also recover the integral construction. -/
theorem positiveRealCompletedEulerScaleInverse_natCast
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    positiveRealCompletedEulerScaleInverse (k.1 : ℝ) =
      NativeEulerScaleCoupling.completedEulerScaleInverse k := by
  apply ContinuousLinearMap.ext
  intro state
  simp [positiveRealEulerScaleScalar_natCast k hk]

/--
Exact theorem boundary on the positive-real convergence half-plane.
-/
theorem nativePositiveRealEulerScalarCouplingBoundary
    {σ : ℝ}
    (hσ : 1 < σ) :
    (∀ state : AnalyticHilbertCompletion,
        0 ≤ inner ℝ
          (positiveRealCompletedEulerScaleOperator σ state)
          state) ∧
      IsSelfAdjoint
        (positiveRealCompletedEulerScaleOperator σ) ∧
      Function.Bijective
        (positiveRealCompletedEulerScaleOperator σ) ∧
      (positiveRealCompletedEulerScaleOperator σ).comp
          completedNativeScaleOperator =
        completedNativeScaleOperator.comp
          (positiveRealCompletedEulerScaleOperator σ) :=
  ⟨positiveRealCompletedEulerScaleOperator_inner_nonneg hσ,
    positiveRealCompletedEulerScaleOperator_isSelfAdjoint σ,
    ⟨positiveRealCompletedEulerScaleOperator_injective hσ,
      positiveRealCompletedEulerScaleOperator_surjective hσ⟩,
    positiveRealCompletedEulerScaleOperator_commutes_scale σ⟩

end

end NativePositiveRealEulerScaleCoupling
end AnalyticEEP
end HatHull
end EEPRH
