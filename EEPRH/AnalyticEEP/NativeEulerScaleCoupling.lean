import EEPRH.AnalyticEEP.NativeAnalyticEulerEEP
import EEPRH.AnalyticEEP.AnalyticHilbertDirectLimit
import EEPRH.AnalyticEEP.NativeScaleCompatibility

/-!
# Native scalar Euler coupling on the analytic Hat tower

`NativeAnalyticEulerEEP` proves that, for every positive integral exponent
`k ≥ 2`, the all-prime EEP Euler object has a strictly positive real
scalar-line value.  This file couples precisely that proved value to the
finite Hat cylinders, their algebraic direct limit, and its Hilbert
completion.

The coupling is deliberately canonical and modest: it is scalar-line Hat
`Fold`, hence ordinary real scalar multiplication on every real Hilbert
amplitude.  It commutes with every PF refinement and with the induced native
scale operator.  On the completed carrier it is bounded, self-adjoint,
positive, and has an explicit bounded inverse.

This construction does **not** manufacture a non-scalar Euler cyclic vector,
a spectral determinant, analytic continuation, a functional equation, a
critical-line theorem, or an RH implication.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerScaleCoupling

open scoped BigOperators Topology QuadraticAlgebra
open NativeAnalyticEuler

noncomputable section

/-- The proved positive real EEP Euler scalar at exponent `k`. -/
abbrev eulerScaleScalar (k : ℕ+) : ℝ :=
  realAllPrimeEulerValue k

/-- The same scalar as a native quadratic Hat carrier cell. -/
abbrev eulerScaleCell (k : ℕ+) :
    NativeAnalyticEuler.AnalyticCarrier :=
  analyticAllPrimeEulerValue k

/--
Multiplying a scalar-line Hat cell by the completed Euler cell is exactly
multiplication of the underlying real amplitude.  This is the native `Fold`
realized by the operators below.
-/
theorem analyticFold_eulerScaleCell_scalar
    (k : ℕ+)
    (amplitude : ℝ) :
    analyticFold
        (eulerScaleCell k)
        (analyticScalar amplitude) =
      analyticScalar
        (eulerScaleScalar k * amplitude) := by
  change
    analyticFold
        (analyticScalar (realAllPrimeEulerValue k))
        (analyticScalar amplitude) =
      analyticScalar
        (realAllPrimeEulerValue k * amplitude)
  exact
    (analyticScalar_mul
      (realAllPrimeEulerValue k) amplitude).symm

/-! ## Finite-cylinder coupling -/

/-- Euler scalar-line Fold acting on one finite native Hat cylinder. -/
def finiteEulerScaleOperator
    (k : ℕ+)
    (level : ℕ) :
    AnalyticTowerObject level →L[ℝ]
      AnalyticTowerObject level :=
  eulerScaleScalar k •
    ContinuousLinearMap.id ℝ (AnalyticTowerObject level)

@[simp]
theorem finiteEulerScaleOperator_apply
    (k : ℕ+)
    (level : ℕ)
    (state : AnalyticTowerObject level) :
    finiteEulerScaleOperator k level state =
      eulerScaleScalar k • state := by
  rfl

/-- The finite Euler coupling commutes with every PF refinement. -/
theorem finiteEulerScaleOperator_refine
    (k : ℕ+)
    {source target : ℕ}
    (h : source ≤ target)
    (state : AnalyticTowerObject source) :
    finiteEulerScaleOperator k target
        (finiteNativeScaleOperator h state) =
      finiteNativeScaleOperator h
        (finiteEulerScaleOperator k source state) := by
  simp

/-- Finite Euler couplings commute with finite native scale transport. -/
theorem finiteEulerScaleOperator_commutes_scale
    (k : ℕ+)
    {source target : ℕ}
    (h : source ≤ target) :
    (finiteEulerScaleOperator k target).comp
        (finiteNativeScaleOperator h).toContinuousLinearMap =
      (finiteNativeScaleOperator h).toContinuousLinearMap.comp
        (finiteEulerScaleOperator k source) := by
  apply ContinuousLinearMap.ext
  intro state
  change
    finiteEulerScaleOperator k target
        (finiteNativeScaleOperator h state) =
      finiteNativeScaleOperator h
        (finiteEulerScaleOperator k source state)
  exact finiteEulerScaleOperator_refine k h state

/-- Exact finite-cylinder norm scaling. -/
@[simp]
theorem norm_finiteEulerScaleOperator
    (k : ℕ+)
    (level : ℕ)
    (state : AnalyticTowerObject level) :
    ‖finiteEulerScaleOperator k level state‖ =
      ‖eulerScaleScalar k‖ * ‖state‖ := by
  rw [finiteEulerScaleOperator_apply, norm_smul]

/-! ## Algebraic direct-limit coupling -/

/-- Euler scalar-line Fold on the algebraic native Hat direct limit. -/
def algebraicEulerScaleOperator
    (k : ℕ+) :
    AnalyticLinearDirectLimit →ₗ[ℝ]
      AnalyticLinearDirectLimit :=
  eulerScaleScalar k • LinearMap.id

@[simp]
theorem algebraicEulerScaleOperator_apply
    (k : ℕ+)
    (state : AnalyticLinearDirectLimit) :
    algebraicEulerScaleOperator k state =
      eulerScaleScalar k • state := by
  rfl

/--
The algebraic coupling descends from the compatible finite-cylinder family.
-/
theorem algebraicEulerScaleOperator_finite
    (k : ℕ+)
    (level : ℕ)
    (state : AnalyticTowerObject level) :
    algebraicEulerScaleOperator k
        (cylinderToAnalyticLinearLimit level state) =
      cylinderToAnalyticLinearLimit level
        (finiteEulerScaleOperator k level state) := by
  simp

/-- The descended Euler coupling commutes with induced PF scale transport. -/
theorem algebraicEulerScaleOperator_commutes_scale
    (k : ℕ+) :
    (algebraicEulerScaleOperator k).comp
        algebraicNativeScaleOperator.toLinearMap =
      algebraicNativeScaleOperator.toLinearMap.comp
        (algebraicEulerScaleOperator k) := by
  apply LinearMap.ext
  intro state
  simp

/-! ## Hilbert-completion coupling -/

/-- Bounded Euler scalar-line Fold on the completed native analytic carrier. -/
def completedEulerScaleOperator
    (k : ℕ+) :
    AnalyticHilbertCompletion →L[ℝ]
      AnalyticHilbertCompletion :=
  eulerScaleScalar k •
    ContinuousLinearMap.id ℝ AnalyticHilbertCompletion

@[simp]
theorem completedEulerScaleOperator_apply
    (k : ℕ+)
    (state : AnalyticHilbertCompletion) :
    completedEulerScaleOperator k state =
      eulerScaleScalar k • state := by
  rfl

/-- Exact completed-carrier norm scaling. -/
@[simp]
theorem norm_completedEulerScaleOperator
    (k : ℕ+)
    (state : AnalyticHilbertCompletion) :
    ‖completedEulerScaleOperator k state‖ =
      ‖eulerScaleScalar k‖ * ‖state‖ := by
  rw [completedEulerScaleOperator_apply, norm_smul]

/-- The completed coupling extends the algebraic direct-limit coupling. -/
theorem completedEulerScaleOperator_algebraic
    (k : ℕ+)
    (state : AnalyticLinearDirectLimit) :
    completedEulerScaleOperator k
        (analyticLinearLimitToCompletion state) =
      analyticLinearLimitToCompletion
        (algebraicEulerScaleOperator k state) := by
  simp

/-- The completed coupling extends every finite-cylinder coupling. -/
theorem completedEulerScaleOperator_finite
    (k : ℕ+)
    (level : ℕ)
    (state : AnalyticTowerObject level) :
    completedEulerScaleOperator k
        (cylinderToAnalyticHilbertCompletion level state) =
      cylinderToAnalyticHilbertCompletion level
        (finiteEulerScaleOperator k level state) := by
  simp

/-- The completed Euler coupling commutes with induced PF scale transport. -/
theorem completedEulerScaleOperator_commutes_scale
    (k : ℕ+) :
    (completedEulerScaleOperator k).comp
        completedNativeScaleOperator =
      completedNativeScaleOperator.comp
        (completedEulerScaleOperator k) := by
  ext state
  simp

/-- The completed Euler scalar coupling is symmetric. -/
theorem completedEulerScaleOperator_isSymmetric
    (k : ℕ+) :
    (completedEulerScaleOperator k :
      AnalyticHilbertCompletion →ₗ[ℝ]
        AnalyticHilbertCompletion).IsSymmetric := by
  intro left right
  simp [inner_smul_left, inner_smul_right]

/-- The completed Euler scalar coupling is self-adjoint. -/
theorem completedEulerScaleOperator_isSelfAdjoint
    (k : ℕ+) :
    IsSelfAdjoint (completedEulerScaleOperator k) :=
  (completedEulerScaleOperator_isSymmetric k).isSelfAdjoint

/--
In the proved domain `k ≥ 2`, the completed coupling has a nonnegative
quadratic form.  Together with symmetry this is the native real-Hilbert
positivity statement.
-/
theorem completedEulerScaleOperator_inner_nonneg
    (k : ℕ+)
    (hk : 2 ≤ k.1)
    (state : AnalyticHilbertCompletion) :
    0 ≤ inner ℝ
      (completedEulerScaleOperator k state) state := by
  rw [completedEulerScaleOperator_apply, inner_smul_left]
  exact mul_nonneg
    (le_of_lt (realAllPrimeEulerValue_pos k hk))
    (real_inner_self_nonneg)

/-- Explicit bounded inverse of the completed coupling. -/
def completedEulerScaleInverse
    (k : ℕ+) :
    AnalyticHilbertCompletion →L[ℝ]
      AnalyticHilbertCompletion :=
  (eulerScaleScalar k)⁻¹ •
    ContinuousLinearMap.id ℝ AnalyticHilbertCompletion

@[simp]
theorem completedEulerScaleInverse_apply
    (k : ℕ+)
    (state : AnalyticHilbertCompletion) :
    completedEulerScaleInverse k state =
      (eulerScaleScalar k)⁻¹ • state := by
  rfl

/-- The explicit inverse is a left inverse in the proved positive domain. -/
theorem completedEulerScaleInverse_comp
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    (completedEulerScaleInverse k).comp
        (completedEulerScaleOperator k) =
      ContinuousLinearMap.id ℝ AnalyticHilbertCompletion := by
  ext state
  simp [realAllPrimeEulerValue_ne_zero k hk]

/-- The explicit inverse is also a right inverse. -/
theorem completedEulerScaleOperator_comp_inverse
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    (completedEulerScaleOperator k).comp
        (completedEulerScaleInverse k) =
      ContinuousLinearMap.id ℝ AnalyticHilbertCompletion := by
  ext state
  simp [realAllPrimeEulerValue_ne_zero k hk]

/-- The completed Euler scalar coupling is injective for `k ≥ 2`. -/
theorem completedEulerScaleOperator_injective
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    Function.Injective (completedEulerScaleOperator k) := by
  intro left right heq
  have :=
    congrArg (completedEulerScaleInverse k) heq
  simpa [realAllPrimeEulerValue_ne_zero k hk] using this

/-- The completed Euler scalar coupling is surjective for `k ≥ 2`. -/
theorem completedEulerScaleOperator_surjective
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    Function.Surjective (completedEulerScaleOperator k) := by
  intro state
  refine ⟨completedEulerScaleInverse k state, ?_⟩
  have h :=
    congrArg
      (fun operator :
        AnalyticHilbertCompletion →L[ℝ]
          AnalyticHilbertCompletion =>
        operator state)
      (completedEulerScaleOperator_comp_inverse k hk)
  simpa using h

/-! ## Cyclic-sector boundary -/

/--
The closed scalar cyclic sector generated by a chosen completed Hat state.

There is no canonical Euler seed in the present scalar coupling: the Euler
operator is a positive scalar multiple of the identity.  Accordingly this
sector is explicitly parameterized by a seed rather than advertised as a
distinguished Euler spectral sector.
-/
def EulerScalarCyclicSector
    (seed : AnalyticHilbertCompletion) :
    Submodule ℝ AnalyticHilbertCompletion :=
  (Submodule.span ℝ ({seed} : Set AnalyticHilbertCompletion)).topologicalClosure

/-- The scalar Euler coupling preserves every seed-generated closed line. -/
theorem completedEulerScaleOperator_mem_cyclicSector
    (k : ℕ+)
    (seed state : AnalyticHilbertCompletion)
    (hstate : state ∈ EulerScalarCyclicSector seed) :
    completedEulerScaleOperator k state ∈
      EulerScalarCyclicSector seed := by
  rw [completedEulerScaleOperator_apply]
  exact (EulerScalarCyclicSector seed).smul_mem _ hstate

/--
Exact theorem boundary for the present coupling: positive, invertible native
scalar action is obtained, but no non-scalar spectral object is produced.
-/
theorem nativeEulerScalarCouplingBoundary
    (k : ℕ+)
    (hk : 2 ≤ k.1) :
    (∀ state : AnalyticHilbertCompletion,
        0 ≤ inner ℝ
          (completedEulerScaleOperator k state) state) ∧
      IsSelfAdjoint (completedEulerScaleOperator k) ∧
      Function.Bijective (completedEulerScaleOperator k) ∧
      (completedEulerScaleOperator k).comp
          completedNativeScaleOperator =
        completedNativeScaleOperator.comp
          (completedEulerScaleOperator k) :=
  ⟨completedEulerScaleOperator_inner_nonneg k hk,
    completedEulerScaleOperator_isSelfAdjoint k,
    ⟨completedEulerScaleOperator_injective k hk,
      completedEulerScaleOperator_surjective k hk⟩,
    completedEulerScaleOperator_commutes_scale k⟩

end

end NativeEulerScaleCoupling
end AnalyticEEP
end HatHull
end EEPRH
