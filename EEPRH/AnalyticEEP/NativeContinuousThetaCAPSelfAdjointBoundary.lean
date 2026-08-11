import EEPRH.AnalyticEEP.NativeContinuousThetaCAPUnboundedPencil

/-!
# The maximal-domain boundary for the continuous theta/CAP operator

`NativeContinuousThetaCAPUnboundedPencil` constructs the positive Hilbert
carrier, its dense Schwartz core, the differential-plus-CAP operator on that
core, and the minimal closed graph realization.  This file separates the
last operator-theoretic issue cleanly:

* graph closure does not alter the Hilbert adjoint;
* the adjoint of the core is therefore the canonical maximal realization;
* the minimal closed realization is self-adjoint exactly when the maximal
  realization has no additional vectors in its domain.

No spectral or Riemann-hypothesis assumption is used in this reduction.  It
is the precise formal statement of the remaining analytic task: prove that
every weak maximal-domain solution can be approximated in graph norm by the
native Schwartz theta/CAP core.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaCAPSelfAdjointBoundary

open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCAPUnboundedPencil

noncomputable section

open scoped LinearPMap

/-! ## General graph-closure/adjoint facts -/

section General

variable {H : Type*}
  [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Taking the Hilbert adjoint of a graph only depends on the graph's
topological closure.  The proof is the elementary continuity argument behind
the usual equality `(closure A)† = A†`: the Green boundary functional is
continuous, hence vanishing on a graph is equivalent to vanishing on its
closure. -/
theorem submodule_adjoint_topologicalClosure
    (graph : Submodule ℂ (H × H)) :
    graph.topologicalClosure.adjoint = graph.adjoint := by
  ext state
  simp only [Submodule.mem_adjoint_iff]
  constructor
  · intro h a b hab
    exact h a b (graph.le_topologicalClosure hab)
  · intro h a b hab
    let green : H × H → ℂ := fun edge =>
      inner ℂ edge.2 state.1 - inner ℂ edge.1 state.2
    have hgreen : Continuous green :=
      (continuous_snd.inner continuous_const).sub
        (continuous_fst.inner continuous_const)
    have hclosed : IsClosed {edge : H × H | green edge = 0} :=
      isClosed_eq hgreen continuous_const
    have hgraph : (graph : Set (H × H)) ⊆ {edge : H × H | green edge = 0} := by
      rintro ⟨x, y⟩ hxy
      exact h x y hxy
    have hclosure :
        closure (graph : Set (H × H)) ⊆
          {edge : H × H | green edge = 0} :=
      closure_minimal hgraph hclosed
    change green (a, b) = 0
    apply hclosure
    rw [← graph.topologicalClosure_coe]
    exact hab

/-- The graph closure of a closable densely-defined operator has the same
Hilbert adjoint as the original operator. -/
theorem adjoint_closure_eq_adjoint
    (operator : H →ₗ.[ℂ] H)
    (hclosable : operator.IsClosable)
    (hdense : Dense (operator.domain : Set H)) :
    operator.closure.adjoint = operator.adjoint := by
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint
      (hdense.mono operator.le_closure.1),
    LinearPMap.adjoint_graph_eq_graph_adjoint hdense,
    ← hclosable.graph_closure_eq_closure_graph]
  exact submodule_adjoint_topologicalClosure operator.graph

/-- A symmetric closable operator is contained in its maximal adjoint
realization after graph closure. -/
theorem closure_le_adjoint_of_formalSymmetric
    (operator : H →ₗ.[ℂ] H)
    (hclosable : operator.IsClosable)
    (hdense : Dense (operator.domain : Set H))
    (hsymmetric : operator.IsFormalAdjoint operator) :
    operator.closure ≤ operator.adjoint := by
  apply LinearPMap.le_of_le_graph
  rw [← hclosable.graph_closure_eq_closure_graph]
  exact Submodule.topologicalClosure_minimal operator.graph
    (LinearPMap.le_graph_of_le
      (LinearPMap.IsFormalAdjoint.le_adjoint hdense hsymmetric))
    (LinearPMap.adjoint_isClosed hdense)

/-- Exact essential-self-adjointness criterion.  Once the maximal adjoint is
contained in the minimal graph closure, the closure is self-adjoint. -/
theorem closure_isSelfAdjoint_of_adjoint_le
    (operator : H →ₗ.[ℂ] H)
    (hclosable : operator.IsClosable)
    (hdense : Dense (operator.domain : Set H))
    (hsymmetric : operator.IsFormalAdjoint operator)
    (hmaximal : operator.adjoint ≤ operator.closure) :
    IsSelfAdjoint operator.closure := by
  rw [LinearPMap.isSelfAdjoint_def,
    adjoint_closure_eq_adjoint operator hclosable hdense]
  exact le_antisymm hmaximal
    (closure_le_adjoint_of_formalSymmetric
      operator hclosable hdense hsymmetric)

end General

/-! ## Native theta/CAP maximal realization -/

/-- The canonical maximal Hilbert realization of the continuous theta/CAP
operator.  Its domain is defined by boundedness of the Green pairing against
the full native Schwartz core. -/
def continuousThetaCAPMaximalOperator :
    ContinuousThetaCAPEmbeddedPositiveHilbert →ₗ.[ℂ]
      ContinuousThetaCAPEmbeddedPositiveHilbert :=
  continuousThetaCAPEmbeddedCoreOperator.adjoint

/-- The minimal closed graph realization is contained in the canonical
maximal realization. -/
theorem continuousThetaCAPMinimalClosedOperator_le_maximal :
    continuousThetaCAPMinimalClosedOperator ≤
      continuousThetaCAPMaximalOperator :=
  closure_le_adjoint_of_formalSymmetric
    continuousThetaCAPEmbeddedCoreOperator
    continuousThetaCAPEmbeddedCoreOperator_isClosable
    dense_continuousThetaCAPEmbeddedCoreOperator_domain
    continuousThetaCAPEmbeddedCoreOperator_formalSymmetric

/-- The maximal theta/CAP operator is closed. -/
theorem continuousThetaCAPMaximalOperator_isClosed :
    continuousThetaCAPMaximalOperator.IsClosed :=
  LinearPMap.adjoint_isClosed
    dense_continuousThetaCAPEmbeddedCoreOperator_domain

/-- The adjoint of the minimal closed realization is exactly the maximal
theta/CAP operator. -/
theorem continuousThetaCAPMinimalClosedOperator_adjoint :
    continuousThetaCAPMinimalClosedOperator.adjoint =
      continuousThetaCAPMaximalOperator :=
  adjoint_closure_eq_adjoint
    continuousThetaCAPEmbeddedCoreOperator
    continuousThetaCAPEmbeddedCoreOperator_isClosable
    dense_continuousThetaCAPEmbeddedCoreOperator_domain

/-- Exact maximal-domain statement still needed for essential
self-adjointness: every vector whose Green pairing against the native core is
bounded already belongs to the graph closure of that core. -/
def ContinuousThetaCAPHasMaximalDomain : Prop :=
  continuousThetaCAPMaximalOperator ≤
    continuousThetaCAPMinimalClosedOperator

/-- The native continuous theta/CAP operator is self-adjoint once—and only
once in the direction needed here—the maximal-domain inclusion has been
proved. -/
theorem continuousThetaCAPMinimalClosedOperator_isSelfAdjoint
    (hmaximal : ContinuousThetaCAPHasMaximalDomain) :
    IsSelfAdjoint continuousThetaCAPMinimalClosedOperator :=
  closure_isSelfAdjoint_of_adjoint_le
    continuousThetaCAPEmbeddedCoreOperator
    continuousThetaCAPEmbeddedCoreOperator_isClosable
    dense_continuousThetaCAPEmbeddedCoreOperator_domain
    continuousThetaCAPEmbeddedCoreOperator_formalSymmetric
    hmaximal

/-- The maximal-domain condition is equivalent to equality of the minimal
and maximal realizations because the reverse inclusion has already been
proved from the Green identity. -/
theorem continuousThetaCAPHasMaximalDomain_iff_eq :
    ContinuousThetaCAPHasMaximalDomain ↔
      continuousThetaCAPMinimalClosedOperator =
        continuousThetaCAPMaximalOperator := by
  constructor
  · intro hmaximal
    exact le_antisymm
      continuousThetaCAPMinimalClosedOperator_le_maximal
      hmaximal
  · intro heq
    unfold ContinuousThetaCAPHasMaximalDomain
    rw [heq]

/-! ## Equivalent graph-core formulation -/

/-- The original Schwartz operator is contained in the maximal realization.
This is the operator-theoretic form of the finite Green identity. -/
theorem continuousThetaCAPEmbeddedCoreOperator_le_maximal :
    continuousThetaCAPEmbeddedCoreOperator ≤
      continuousThetaCAPMaximalOperator :=
  le_trans continuousThetaCAPEmbeddedCoreOperator.le_closure
    continuousThetaCAPMinimalClosedOperator_le_maximal

/-- Restricting the maximal realization back to the native Schwartz domain
recovers the original differential-plus-CAP operator exactly. -/
theorem continuousThetaCAPMaximalOperator_domRestrict_core :
    continuousThetaCAPMaximalOperator.domRestrict
        continuousThetaCAPEmbeddedCoreDomain =
      continuousThetaCAPEmbeddedCoreOperator := by
  apply LinearPMap.ext
  · rw [LinearPMap.domRestrict_domain]
    exact inf_eq_left.mpr
      continuousThetaCAPEmbeddedCoreOperator_le_maximal.1
  · intro state hrestrict hcore
    have hmaximal : state ∈ continuousThetaCAPMaximalOperator.domain :=
      continuousThetaCAPEmbeddedCoreOperator_le_maximal.1 hcore
    calc
      continuousThetaCAPMaximalOperator.domRestrict
          continuousThetaCAPEmbeddedCoreDomain ⟨state, hrestrict⟩ =
        continuousThetaCAPMaximalOperator ⟨state, hmaximal⟩ :=
          LinearPMap.domRestrict_apply rfl
      _ = continuousThetaCAPEmbeddedCoreOperator ⟨state, hcore⟩ :=
        (continuousThetaCAPEmbeddedCoreOperator_le_maximal.2
          (x := ⟨state, hcore⟩) (y := ⟨state, hmaximal⟩) rfl).symm

/-- Concrete analytic form of the last domain theorem: the native Schwartz
submodule is a graph core for the maximal theta/CAP realization. -/
def ContinuousThetaCAPSchwartzIsMaximalCore : Prop :=
  continuousThetaCAPMaximalOperator.HasCore
    continuousThetaCAPEmbeddedCoreDomain

/-- The graph-core theorem is exactly the maximal-domain theorem.  This
turns the remaining task into a standard approximation statement: every
maximal-domain vector must be approximable by native Schwartz profiles in
the graph norm. -/
theorem continuousThetaCAPSchwartzIsMaximalCore_iff :
    ContinuousThetaCAPSchwartzIsMaximalCore ↔
      ContinuousThetaCAPHasMaximalDomain := by
  constructor
  · intro hcore
    rw [continuousThetaCAPHasMaximalDomain_iff_eq]
    rw [← LinearPMap.hasCore_def hcore,
      continuousThetaCAPMaximalOperator_domRestrict_core]
    rfl
  · intro hmaximal
    constructor
    · exact continuousThetaCAPEmbeddedCoreOperator_le_maximal.1
    · rw [continuousThetaCAPMaximalOperator_domRestrict_core]
      exact continuousThetaCAPHasMaximalDomain_iff_eq.mp hmaximal

/-- A proof that the native Schwartz profiles are a graph core immediately
produces the desired self-adjoint closed logarithmic-scale operator. -/
theorem continuousThetaCAPMinimalClosedOperator_isSelfAdjoint_of_schwartzCore
    (hcore : ContinuousThetaCAPSchwartzIsMaximalCore) :
    IsSelfAdjoint continuousThetaCAPMinimalClosedOperator :=
  continuousThetaCAPMinimalClosedOperator_isSelfAdjoint
    (continuousThetaCAPSchwartzIsMaximalCore_iff.mp hcore)

end

end NativeContinuousThetaCAPSelfAdjointBoundary
end AnalyticEEP
end HatHull
end EEPRH
