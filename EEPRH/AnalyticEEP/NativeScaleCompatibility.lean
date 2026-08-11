import EEPRH.AnalyticEEP.AnalyticHilbertDirectLimit
import EEPRH.AnalyticEEP.NativeScaleOperator
import EEPRH.AnalyticEEP.NativeScaleCyclicSector
import EEPRH.AnalyticEEP.NativeEulerProduct

/-!
# PF-compatible native scale transport

This module records the exact relationship between the two native scale
constructions already present in the analytic EEP development.

* The finite PF-normalized cylinder maps form a compatible family of
  real-linear isometries.
* The algebraic direct limit identifies a cylinder state with every one of
  its PF refinements.  Consequently PF scale transport induces the identity,
  first on the algebraic direct limit and then on its Hilbert completion.
* The genuinely nontrivial discrete scale translation lives instead on the
  two-sided hierarchy Hilbert space.  Its symmetric part is the bounded
  self-adjoint `nativeScaleAdjacency`; its antisymmetric part is skew with
  respect to the native real inner product.
* The adjacency restricts to a bounded operator on the closed native scale
  cyclic sector.

Thus a nontrivial self-adjoint infinitesimal generator is not manufactured
from the discrete PF shift.  On the direct-limit completion that shift has
already become the identity, while on the two-sided real Hilbert space the
canonical exact self-adjoint object is its symmetric adjacency.  The native
Euler product remains in its quadratic `3`-adic carrier; no unproved scalar
coupling from it to either real Hilbert space is introduced here.

No complex scalar, Gamma function, zeta function, Xi function, or spectral
determinant is imported or used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

noncomputable section

/-! ## Finite PF-compatible scale transport -/

/--
Finite native scale transport from one nonempty Hat cylinder level to a
refined level.
-/
def finiteNativeScaleOperator
    {source target : ℕ}
    (h : source ≤ target) :
    AnalyticTowerObject source →ₗ[ℝ]
      AnalyticTowerObject target :=
  analyticTowerMap h

@[simp]
theorem finiteNativeScaleOperator_refl
    (level : ℕ) :
    finiteNativeScaleOperator (le_refl level) =
      LinearMap.id :=
  analyticTowerMap_refl level

/-- Finite native scale transports compose across every PF refinement. -/
theorem finiteNativeScaleOperator_comp
    {source middle target : ℕ}
    (hsm : source ≤ middle)
    (hmt : middle ≤ target) :
    (finiteNativeScaleOperator hmt).comp
        (finiteNativeScaleOperator hsm) =
      finiteNativeScaleOperator (hsm.trans hmt) :=
  analyticTowerMap_comp hsm hmt

/-- Every finite native scale transport is an exact real-linear isometry. -/
@[simp]
theorem norm_finiteNativeScaleOperator
    {source target : ℕ}
    (h : source ≤ target)
    (state : AnalyticTowerObject source) :
    ‖finiteNativeScaleOperator h state‖ = ‖state‖ :=
  norm_analyticTowerMap h state

/-- Bundled finite PF scale transport as a real-linear isometry. -/
def finiteNativeScaleIsometry
    {source target : ℕ}
    (h : source ≤ target) :
    AnalyticTowerObject source →ₗᵢ[ℝ]
      AnalyticTowerObject target :=
  analyticTowerIsometry h

/--
The algebraic direct limit identifies every finite state with each of its
finite PF scale transports.
-/
theorem cylinderToAnalyticLinearLimit_finiteNativeScaleOperator
    {source target : ℕ}
    (h : source ≤ target)
    (state : AnalyticTowerObject source) :
    cylinderToAnalyticLinearLimit target
        (finiteNativeScaleOperator h state) =
      cylinderToAnalyticLinearLimit source state := by
  exact
    DirectLimit.Module.of_f
      (R := ℝ)
      (f := fun _ _ h => analyticTowerMap h)

/-! ## The induced algebraic and completed operators -/

/--
PF scale transport induced on the algebraic direct limit.

This is the identity because PF refinement is precisely the relation by
which the direct limit is formed.
-/
def algebraicNativeScaleOperator :
    AnalyticLinearDirectLimit →L[ℝ]
      AnalyticLinearDirectLimit :=
  ContinuousLinearMap.id ℝ AnalyticLinearDirectLimit

@[simp]
theorem algebraicNativeScaleOperator_apply
    (state : AnalyticLinearDirectLimit) :
    algebraicNativeScaleOperator state = state :=
  rfl

/-- The induced algebraic PF scale operator preserves the norm exactly. -/
@[simp]
theorem norm_algebraicNativeScaleOperator
    (state : AnalyticLinearDirectLimit) :
    ‖algebraicNativeScaleOperator state‖ = ‖state‖ :=
  rfl

/--
The induced algebraic operator agrees with every finite PF transport under
the canonical embeddings.
-/
theorem algebraicNativeScaleOperator_finite
    {source target : ℕ}
    (h : source ≤ target)
    (state : AnalyticTowerObject source) :
    algebraicNativeScaleOperator
        (cylinderToAnalyticLinearLimit target
          (finiteNativeScaleOperator h state)) =
      cylinderToAnalyticLinearLimit source state := by
  rw [algebraicNativeScaleOperator_apply]
  exact
    cylinderToAnalyticLinearLimit_finiteNativeScaleOperator
      h state

/--
Any algebraic real-linear operator which fixes all finite cylinder
embeddings is the induced PF scale operator.
-/
theorem algebraicNativeScaleOperator_unique
    (operator :
      AnalyticLinearDirectLimit →ₗ[ℝ]
        AnalyticLinearDirectLimit)
    (hoperator :
      ∀ (level : ℕ) (state : AnalyticTowerObject level),
        operator
            (cylinderToAnalyticLinearLimit level state) =
          cylinderToAnalyticLinearLimit level state) :
    operator =
      algebraicNativeScaleOperator.toLinearMap := by
  apply LinearMap.ext
  intro state
  induction state using DirectLimit.induction with
  | _ level state =>
      exact hoperator level state

/--
The bounded PF scale operator on the completed native analytic carrier.
Again it is exactly the identity, not a new translation degree of freedom.
-/
def completedNativeScaleOperator :
    AnalyticHilbertCompletion →L[ℝ]
      AnalyticHilbertCompletion :=
  ContinuousLinearMap.id ℝ AnalyticHilbertCompletion

@[simp]
theorem completedNativeScaleOperator_apply
    (state : AnalyticHilbertCompletion) :
    completedNativeScaleOperator state = state :=
  rfl

/-- The completed PF scale operator is an exact isometry. -/
@[simp]
theorem norm_completedNativeScaleOperator
    (state : AnalyticHilbertCompletion) :
    ‖completedNativeScaleOperator state‖ = ‖state‖ :=
  rfl

/--
Continuity and density force uniqueness of the completed PF scale operator:
there is no additional bounded action hidden away from the finite cylinders.
-/
theorem completedNativeScaleOperator_unique
    (operator :
      AnalyticHilbertCompletion →L[ℝ]
        AnalyticHilbertCompletion)
    (hoperator :
      ∀ state : AnalyticLinearDirectLimit,
        operator
            (analyticLinearLimitToCompletion state) =
          analyticLinearLimitToCompletion state) :
    operator = completedNativeScaleOperator := by
  apply ContinuousLinearMap.ext
  intro state
  have hequal :
      (operator :
          AnalyticHilbertCompletion →
            AnalyticHilbertCompletion) =
        completedNativeScaleOperator :=
    analyticLinearLimit_dense_in_hilbertCompletion.equalizer
      operator.continuous
      completedNativeScaleOperator.continuous
      (by
        funext finiteState
        exact hoperator finiteState)
  exact congrFun hequal state

/-- The completed PF scale operator is self-adjoint. -/
theorem completedNativeScaleOperator_isSelfAdjoint :
    IsSelfAdjoint completedNativeScaleOperator := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro left right
  rfl

/--
Finite PF scale transport has the same image in the Hilbert completion at
every representative level.
-/
theorem cylinderToAnalyticHilbertCompletion_finiteNativeScaleOperator
    {source target : ℕ}
    (h : source ≤ target)
    (state : AnalyticTowerObject source) :
    completedNativeScaleOperator
        (cylinderToAnalyticHilbertCompletion target
          (finiteNativeScaleOperator h state)) =
      cylinderToAnalyticHilbertCompletion source state := by
  rw [completedNativeScaleOperator_apply]
  exact congrArg analyticLinearLimitToCompletion
    (cylinderToAnalyticLinearLimit_finiteNativeScaleOperator
      h state)

/--
The bounded increment of PF scale transport on the completion vanishes.
This is the exact direct-limit replacement for an infinitesimal-generator
claim.
-/
theorem completedNativeScaleOperator_sub_id :
    completedNativeScaleOperator -
        ContinuousLinearMap.id ℝ AnalyticHilbertCompletion =
      0 := by
  ext state
  simp

/-! ## The nontrivial two-sided discrete shift -/

/--
The antisymmetric part of the native two-sided discrete scale translation.
-/
def nativeScaleSkewPart :
    TwoSidedScaleHilbert →L[ℝ]
      TwoSidedScaleHilbert :=
  (2 : ℝ)⁻¹ • (scaleShiftCLM - scaleUnshiftCLM)

@[simp]
theorem nativeScaleSkewPart_apply
    (state : TwoSidedScaleHilbert) :
    nativeScaleSkewPart state =
      (2 : ℝ)⁻¹ •
        (scaleShiftCLM state -
          scaleUnshiftCLM state) :=
  rfl

/--
The antisymmetric scale part is skew with respect to the native real inner
product.
-/
theorem inner_nativeScaleSkewPart
    (left right : TwoSidedScaleHilbert) :
    inner ℝ (nativeScaleSkewPart left) right =
      -inner ℝ left (nativeScaleSkewPart right) := by
  rw [nativeScaleSkewPart_apply,
    nativeScaleSkewPart_apply,
    inner_smul_left, inner_sub_left,
    inner_smul_right, inner_sub_right]
  simp only [RCLike.conj_to_real]
  rw [inner_scaleShiftCLM, inner_scaleUnshiftCLM]
  ring

/-- Deflation is exactly the Hilbert-space adjoint of discrete inflation. -/
theorem scaleShiftCLM_adjoint :
    ContinuousLinearMap.adjoint scaleShiftCLM =
      scaleUnshiftCLM := by
  apply ContinuousLinearMap.ext
  intro right
  apply ext_inner_right ℝ
  intro left
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (inner_scaleUnshiftCLM right left).symm

/--
The discrete inflation shift itself is self-adjoint exactly in the
involutive case where inflation and deflation coincide.
-/
theorem scaleShiftCLM_isSelfAdjoint_iff :
    IsSelfAdjoint scaleShiftCLM ↔
      scaleShiftCLM = scaleUnshiftCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff',
    scaleShiftCLM_adjoint]
  exact eq_comm

/--
The discrete unitary shift splits exactly into its self-adjoint symmetric
adjacency and its skew part.
-/
theorem scaleShiftCLM_eq_adjacency_add_skew :
    scaleShiftCLM =
      nativeScaleAdjacency + nativeScaleSkewPart := by
  apply ContinuousLinearMap.ext
  intro state
  rw [add_apply,
    nativeScaleAdjacency_apply,
    nativeScaleSkewPart_apply]
  rw [smul_add, smul_sub]
  have hhalf :
      (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by
    norm_num
  module

/-! ## Restriction to the native cyclic sector -/

/-- The native adjacency bundled as an operator on its invariant sector. -/
def nativeScaleCyclicAdjacency :
    NativeScaleCyclicSector →L[ℝ]
      NativeScaleCyclicSector :=
  (nativeScaleAdjacency.domRestrict
      NativeScaleCyclicSector).codRestrict
    NativeScaleCyclicSector
    (fun state =>
      nativeScaleAdjacency_mem_cyclicSector
        state.property)

@[simp]
theorem nativeScaleCyclicAdjacency_apply
    (state : NativeScaleCyclicSector) :
    (nativeScaleCyclicAdjacency state :
      TwoSidedScaleHilbert) =
      nativeScaleAdjacency state :=
  rfl

/-- The restricted native adjacency is pointwise contractive. -/
theorem norm_nativeScaleCyclicAdjacency_le
    (state : NativeScaleCyclicSector) :
    ‖nativeScaleCyclicAdjacency state‖ ≤ ‖state‖ := by
  exact norm_nativeScaleAdjacency_le state

/--
The restricted adjacency is symmetric on the native cyclic sector.
-/
theorem nativeScaleCyclicAdjacency_isSymmetric :
    (nativeScaleCyclicAdjacency :
      NativeScaleCyclicSector →ₗ[ℝ]
        NativeScaleCyclicSector).IsSymmetric := by
  intro left right
  exact nativeScaleAdjacency_isSymmetric left right

/-- The closed native cyclic sector is complete in its inherited norm. -/
noncomputable instance nativeScaleCyclicSectorCompleteSpace :
    CompleteSpace NativeScaleCyclicSector :=
  (Submodule.isClosed_topologicalClosure
    nativeScaleCyclicSpan).completeSpace_coe

/-- The restricted native adjacency remains self-adjoint. -/
theorem nativeScaleCyclicAdjacency_isSelfAdjoint :
    IsSelfAdjoint nativeScaleCyclicAdjacency :=
  nativeScaleCyclicAdjacency_isSymmetric.isSelfAdjoint

/-! ## Exact generator boundary -/

/--
The exact native replacement for an unsupported infinitesimal-generator
claim.

PF refinement has zero increment after passage to its Hilbert direct limit.
The separate two-sided discrete translation is norm preserving, its adjoint
is deflation, its symmetric adjacency is self-adjoint, and its complementary
part is skew.  This theorem does not assert a continuous one-parameter group
or a self-adjoint logarithm of the discrete shift.
-/
theorem nativeScaleGeneratorBoundary :
    completedNativeScaleOperator -
          ContinuousLinearMap.id ℝ AnalyticHilbertCompletion =
        0 ∧
      (∀ state : TwoSidedScaleHilbert,
        ‖scaleShiftCLM state‖ = ‖state‖) ∧
      ContinuousLinearMap.adjoint scaleShiftCLM =
        scaleUnshiftCLM ∧
      IsSelfAdjoint nativeScaleAdjacency ∧
      (∀ left right : TwoSidedScaleHilbert,
        inner ℝ (nativeScaleSkewPart left) right =
          -inner ℝ left (nativeScaleSkewPart right)) := by
  exact
    ⟨completedNativeScaleOperator_sub_id,
      norm_scaleShiftCLM,
      scaleShiftCLM_adjoint,
      nativeScaleAdjacency_isSelfAdjoint,
      inner_nativeScaleSkewPart⟩

end

end AnalyticEEP
end HatHull
end EEPRH
