import EEPRH.AnalyticEEP.ConservativeClassicalEmbedding
import EEPRH.AnalyticEEP.NativeEulerLegalHierarchyState

/-!
# Classical values as completed legal Hat hierarchy states

This module closes the conservative value-realization direction

`classical value → native phase value → legal Hat hierarchy`.

No native EEP state is projected to classical coordinates.  A classical
complex number is first inserted faithfully into the native two-coordinate
phase subring.  The existing legal-hierarchy constructor then places its two
real coordinates on genuine root Hat cylinders, refines them by the
PF-normalized legal hierarchy maps at every depth, and identifies all finite
representatives with one state in the Hilbert completion.

The construction is pointwise, so it applies to every complex-valued
function, including an analytic function on any chosen domain.  What is
proved here is faithful value realization, exact legal refinement, and exact
completed-state realization.  Pointwise realization by itself does not
transport holomorphic differentiation, analytic continuation, a functional
equation, `Xi`, or RH.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace ClassicalAnalyticLegalHierarchyState

open NativeSpectralEulerHalfPlane
open NativeEulerLegalHierarchyState

noncomputable section

/-! ## Classical complex values enter the native phase carrier -/

/--
Faithful insertion of a classical complex value into the native phase
subring.  This direction retains the value as two intrinsic real phase
coordinates; it does not extract coordinates from a general EEP state.
-/
def complexToNativePhase :
    ℂ →+* PhaseScalar where
  toFun value := phaseMk value.re value.im
  map_zero' := by
    simp
  map_one' := by
    simp
  map_add' left right := by
    rw [phaseMk_add]
    congr
  map_mul' left right := by
    rw [phaseMk_mul]
    congr

@[simp]
theorem complexToNativePhase_apply
    (value : ℂ) :
    complexToNativePhase value =
      phaseMk value.re value.im :=
  rfl

@[simp]
theorem phaseRe_complexToNativePhase
    (value : ℂ) :
    phaseRe (complexToNativePhase value) = value.re :=
  rfl

@[simp]
theorem phaseIm_complexToNativePhase
    (value : ℂ) :
    phaseIm (complexToNativePhase value) = value.im :=
  rfl

/-- No classical complex value is lost on entry into the phase carrier. -/
theorem complexToNativePhase_injective :
    Function.Injective complexToNativePhase := by
  intro left right heq
  apply Complex.ext
  · exact congrArg phaseRe heq
  · exact congrArg phaseIm heq

/--
The scalar-line complex extension and the native phase insertion begin with
the same classical value.  They retain different EEP structure: the former
adjoins complex scalars to the Hat quadratic plane, while the latter supplies
the two real channels used by the legal hierarchy carrier.
-/
theorem conservative_complex_entry_coordinates
    (value : ℂ) :
    (complexScalarEmbedding value).re = value ∧
      phaseRe (complexToNativePhase value) = value.re ∧
      phaseIm (complexToNativePhase value) = value.im := by
  simp [complexScalarEmbedding]

/-! ## One value at every finite legal Hat level -/

/-- Finite legal Hat hierarchy representative of one classical value. -/
def classicalValueAtLevel
    (level : ℕ)
    (value : ℂ) :
    FinitePhaseHierarchyState level :=
  phaseStateAtLevel level (complexToNativePhase value)

/-- Completed legal Hat hierarchy representative of one classical value. -/
def completedClassicalValue
    (value : ℂ) :
    CompletedPhaseHierarchyState :=
  phaseCompletedState (complexToNativePhase value)

/--
One classical value packaged at every finite legal scale and in the common
Hilbert completion.
-/
def classicalValueLegalHierarchy
    (value : ℂ) :
    CompletedLegalPhaseHierarchy :=
  phaseLegalHierarchy (complexToNativePhase value)

@[simp]
theorem classicalValueLegalHierarchy_finite
    (value : ℂ)
    (level : ℕ) :
    (classicalValueLegalHierarchy value).finite level =
      classicalValueAtLevel level value :=
  rfl

@[simp]
theorem classicalValueLegalHierarchy_completed
    (value : ℂ) :
    (classicalValueLegalHierarchy value).completed =
      completedClassicalValue value :=
  rfl

/-- Root evaluation returns the embedded native phase value exactly. -/
@[simp]
theorem evaluateRootPhase_classicalValue
    (value : ℂ) :
    evaluateRootPhase (classicalValueAtLevel 0 value) =
      complexToNativePhase value := by
  simp [classicalValueAtLevel]

/-- Every finite representative is obtained by exact legal PF refinement. -/
theorem classicalValueAtLevel_refine
    {source target : ℕ}
    (h : source ≤ target)
    (value : ℂ) :
    finitePhaseRefine h
        (classicalValueAtLevel source value) =
      classicalValueAtLevel target value :=
  phaseStateAtLevel_refine h _

/-- Every finite representative has the same completed-state image. -/
theorem finitePhaseToCompletion_classicalValue
    (level : ℕ)
    (value : ℂ) :
    finitePhaseToCompletion level
        (classicalValueAtLevel level value) =
      completedClassicalValue value :=
  finitePhaseToCompletion_phaseStateAtLevel level _

/-- The completed legal Hat representation of classical values is faithful. -/
theorem completedClassicalValue_injective :
    Function.Injective completedClassicalValue :=
  phaseCompletedState_injective.comp
    complexToNativePhase_injective

/-- Distinct classical values give distinct full legal hierarchy packages. -/
theorem classicalValueLegalHierarchy_injective :
    Function.Injective classicalValueLegalHierarchy := by
  intro left right heq
  apply completedClassicalValue_injective
  simpa only [classicalValueLegalHierarchy_completed] using
    congrArg CompletedLegalPhaseHierarchy.completed heq

/-! ## Pointwise realization of arbitrary classical functions -/

/-- A classical complex-valued function as a family of finite Hat states. -/
def classicalFunctionAtLevel
    {Domain : Type*}
    (function : Domain → ℂ)
    (level : ℕ) :
    Domain → FinitePhaseHierarchyState level :=
  fun point => classicalValueAtLevel level (function point)

/-- A classical complex-valued function as completed legal Hat states. -/
def completedClassicalFunction
    {Domain : Type*}
    (function : Domain → ℂ) :
    Domain → CompletedPhaseHierarchyState :=
  fun point => completedClassicalValue (function point)

/-- Full all-level legal hierarchy realization of a classical function. -/
def classicalFunctionLegalHierarchy
    {Domain : Type*}
    (function : Domain → ℂ) :
    Domain → CompletedLegalPhaseHierarchy :=
  fun point => classicalValueLegalHierarchy (function point)

/-- Pointwise root evaluation gives the embedded function value exactly. -/
@[simp]
theorem evaluateRootPhase_classicalFunction
    {Domain : Type*}
    (function : Domain → ℂ)
    (point : Domain) :
    evaluateRootPhase
        (classicalFunctionAtLevel function 0 point) =
      complexToNativePhase (function point) :=
  evaluateRootPhase_classicalValue _

/-- Function values refine exactly at every point and every legal scale. -/
theorem classicalFunctionAtLevel_refine
    {Domain : Type*}
    (function : Domain → ℂ)
    {source target : ℕ}
    (h : source ≤ target) :
    finitePhaseRefine h ∘
        classicalFunctionAtLevel function source =
      classicalFunctionAtLevel function target := by
  funext point
  exact classicalValueAtLevel_refine h _

/-- Every pointwise finite function representative has one common completion. -/
theorem finitePhaseToCompletion_classicalFunction
    {Domain : Type*}
    (function : Domain → ℂ)
    (level : ℕ) :
    finitePhaseToCompletion level ∘
        classicalFunctionAtLevel function level =
      completedClassicalFunction function := by
  funext point
  exact finitePhaseToCompletion_classicalValue level _

/-- Pointwise completed-state realization is injective on whole functions. -/
theorem completedClassicalFunction_injective
    {Domain : Type*} :
    Function.Injective
      (completedClassicalFunction :
        (Domain → ℂ) →
          Domain → CompletedPhaseHierarchyState) := by
  intro left right heq
  funext point
  apply completedClassicalValue_injective
  exact congrFun heq point

/-- Full legal-hierarchy realization is likewise injective on functions. -/
theorem classicalFunctionLegalHierarchy_injective
    {Domain : Type*} :
    Function.Injective
      (classicalFunctionLegalHierarchy :
        (Domain → ℂ) →
          Domain → CompletedLegalPhaseHierarchy) := by
  intro left right heq
  funext point
  apply classicalValueLegalHierarchy_injective
  exact congrFun heq point

/--
Summary theorem for the conservative bridge.  Every pointwise classical
value has exact root evaluation, exact legal refinement, and one common
completed-state image.
-/
theorem classicalFunction_realized_as_legal_hierarchy
    {Domain : Type*}
    (function : Domain → ℂ)
    (point : Domain) :
    evaluateRootPhase
        (classicalFunctionAtLevel function 0 point) =
          complexToNativePhase (function point) ∧
      (∀ {source target : ℕ}
        (h : source ≤ target),
        finitePhaseRefine h
            (classicalFunctionAtLevel function source point) =
          classicalFunctionAtLevel function target point) ∧
      (∀ level : ℕ,
        finitePhaseToCompletion level
            (classicalFunctionAtLevel function level point) =
          completedClassicalFunction function point) := by
  exact
    ⟨evaluateRootPhase_classicalFunction function point,
      fun h => classicalValueAtLevel_refine h _,
      fun level =>
        finitePhaseToCompletion_classicalValue level _⟩

end

end ClassicalAnalyticLegalHierarchyState
end AnalyticEEP
end HatHull
end EEPRH
