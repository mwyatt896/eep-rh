import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaCoreApproximation
import EEPRH.AnalyticEEP.NativeFaithfulHatThetaCompletedGraphLimit

/-!
# The concrete profile-faithful Hat--theta graph approximation

The preceding construction supplies, unconditionally, Schwartz-core states
whose profile-faithful Hat readouts converge in norm to the canonical
Xi-zero theta current.  This file states the remaining graph-norm condition
on that same concrete sequence and transports it to the already audited
closed-graph endpoint.

The distinction is deliberate:

* `CanonicalThetaCoreNormApproximation` is constructed from density;
* `CanonicalThetaCoreGraphApproximation` additionally requires the actual
  logarithmic-scale pencil residual to converge to zero.

Thus the remaining theorem is not hidden in a generic serializer or an
existential limit state.  It is the explicit residual statement for genuine
Schwartz profiles carried by genuine finite Hat cylinders.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaCoreGraphApproximation

open Filter
open NativeHedenmalmThetaGaugeCandidate
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCAPUnboundedPencil
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeFaithfulHatThetaCompletedGraphLimit
open NativeProfileFaithfulHatThetaCoreApproximation
open NativeCompletedXiEEP
open NativeCenteredThetaGaugePencil
open NativeFullScaleEulerThetaPencil

noncomputable section

/-- A named Schwartz profile regarded as an element of the original partial
operator domain. -/
def coreOperatorDomainState
    (state : ContinuousThetaCAPSchwartzCore) :
    continuousThetaCAPEmbeddedCoreOperator.domain :=
  ⟨continuousThetaCAPEmbeddedCoreInclusion state, by
    change continuousThetaCAPEmbeddedCoreInclusion state ∈
      continuousThetaCAPEmbeddedCoreDomain
    exact ⟨state, rfl⟩⟩

/-- A Schwartz-core state regarded as a state in the domain of the minimal
closed theta/CAP operator.  This uses only the canonical inclusion of an
operator into its graph closure. -/
def coreMinimalClosedDomainState
    (state : ContinuousThetaCAPSchwartzCore) :
    continuousThetaCAPMinimalClosedOperator.domain :=
  Submodule.inclusion
    continuousThetaCAPEmbeddedCoreOperator.le_closure.1
    (coreOperatorDomainState state)

@[simp] theorem coreMinimalClosedDomainState_coe
    (state : ContinuousThetaCAPSchwartzCore) :
    (coreMinimalClosedDomainState state :
      ContinuousThetaCAPEmbeddedPositiveHilbert) =
      continuousThetaCAPEmbeddedCoreInclusion state :=
  rfl

/-- On an included Schwartz state, the minimal closed operator agrees with
the original differential-plus-CAP core generator. -/
theorem continuousThetaCAPMinimalClosedOperator_core
    (state : ContinuousThetaCAPSchwartzCore) :
    continuousThetaCAPMinimalClosedOperator
        (coreMinimalClosedDomainState state) =
      continuousThetaCAPEmbeddedCoreGenerator state := by
  calc
    continuousThetaCAPMinimalClosedOperator
        (coreMinimalClosedDomainState state) =
      continuousThetaCAPEmbeddedCoreOperator
        (coreOperatorDomainState state) :=
          (LinearPMap.apply_comp_inclusion
            continuousThetaCAPEmbeddedCoreOperator.le_closure
            (coreOperatorDomainState state)).symm
    _ = continuousThetaCAPEmbeddedCoreOperator
        (continuousThetaCAPEmbeddedCoreRangeEquiv state) := by
          apply congrArg continuousThetaCAPEmbeddedCoreOperator
          apply Subtype.ext
          rfl
    _ = continuousThetaCAPEmbeddedCoreGenerator state :=
      continuousThetaCAPEmbeddedCoreOperator_apply state

/-- The concrete missing half of the approximation.  The states are not
arbitrary domain vectors: they are the same Schwartz profiles whose complete
analytic information is transported through the profile-faithful Hat tower.
-/
structure CanonicalThetaCoreGraphApproximation
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) extends
      CanonicalThetaCoreNormApproximation alpha hzero where
  residual_tendsto :
    Tendsto
      (fun n =>
        continuousThetaCAPEmbeddedCoreGenerator (core n) +
          alpha • continuousThetaCAPEmbeddedCoreInclusion (core n))
      atTop (nhds 0)

/-- Forgetting residual convergence recovers the unconditional norm
approximation and therefore its finite profile-faithful Hat realization. -/
def CanonicalThetaCoreGraphApproximation.toNormApproximation
    {alpha : ℂ} {hzero : centeredXiEEP alpha = 0}
    (approximation : CanonicalThetaCoreGraphApproximation alpha hzero) :
    CanonicalThetaCoreNormApproximation alpha hzero :=
  approximation.toCanonicalThetaCoreNormApproximation

/-- A concrete core graph approximation supplies the generic completed
approximation used by the closed-graph theorem. -/
def CanonicalThetaCoreGraphApproximation.toCompletedApproximation
    {alpha : ℂ} {hzero : centeredXiEEP alpha = 0}
    (approximation : CanonicalThetaCoreGraphApproximation alpha hzero) :
    CanonicalEulerCompletedApproximation alpha hzero where
  state n := coreMinimalClosedDomainState (approximation.core n)
  state_tendsto := by
    simpa using approximation.state_tendsto
  residual_tendsto := by
    simpa [continuousThetaCAPMinimalClosedOperator_core] using
      approximation.residual_tendsto

/-- Conversely, an admitted canonical graph edge can be approximated by
actual Schwartz-core graph edges.  This is the defining topological content
of the minimal operator being the graph closure of the authenticated core.
It proves that restricting the final approximation to profile-faithful core
states introduces no extra mathematical assumption beyond canonical graph
admission itself. -/
theorem nonempty_coreGraphApproximation_of_graphAdmission
    {alpha : ℂ} {hzero : centeredXiEEP alpha = 0}
    (hadmission : CanonicalClosedThetaGraphAdmission alpha hzero
      NativeContinuousThetaPositiveSpectralRelation.continuousThetaCAPPositiveSpectralRelation) :
    Nonempty (CanonicalThetaCoreGraphApproximation alpha hzero) := by
  let target := canonicalClosedThetaPositiveState alpha hzero
  let targetEdge :
      ContinuousThetaCAPEmbeddedPositiveHilbert ×
        ContinuousThetaCAPEmbeddedPositiveHilbert :=
    (target, (-alpha) • target)
  have hedgeClosure : targetEdge ∈
      continuousThetaCAPEmbeddedCoreOperator.graph.topologicalClosure := by
    rw [continuousThetaCAPEmbeddedCoreOperator_isClosable.graph_closure_eq_closure_graph]
    exact hadmission
  have hedgeSet : targetEdge ∈ closure
      (continuousThetaCAPEmbeddedCoreOperator.graph : Set
        (ContinuousThetaCAPEmbeddedPositiveHilbert ×
          ContinuousThetaCAPEmbeddedPositiveHilbert)) := by
    rw [← continuousThetaCAPEmbeddedCoreOperator.graph.topologicalClosure_coe]
    exact hedgeClosure
  rcases mem_closure_iff_seq_limit.mp hedgeSet with
    ⟨edges, hedges, hedges_tendsto⟩
  have hedges_graph : ∀ n, edges n ∈
      continuousThetaCAPEmbeddedCoreOperator.graph := fun n => hedges n
  choose domainState hdomainState hoperatorState using
    fun n => (LinearPMap.mem_graph_iff
      continuousThetaCAPEmbeddedCoreOperator).mp (hedges_graph n)
  let embeddedDomainState : ℕ → continuousThetaCAPEmbeddedCoreDomain :=
    fun n =>
      ⟨domainState n, by
        simpa [continuousThetaCAPEmbeddedCoreOperator] using
          (domainState n).property⟩
  let core : ℕ → ContinuousThetaCAPSchwartzCore := fun n =>
    continuousThetaCAPEmbeddedCoreRangeEquiv.symm (embeddedDomainState n)
  have hcore_state (n : ℕ) :
      continuousThetaCAPEmbeddedCoreInclusion (core n) =
        (domainState n : ContinuousThetaCAPEmbeddedPositiveHilbert) := by
    change ((continuousThetaCAPEmbeddedCoreRangeEquiv
      (continuousThetaCAPEmbeddedCoreRangeEquiv.symm (embeddedDomainState n)) :
        continuousThetaCAPEmbeddedCoreDomain) :
          ContinuousThetaCAPEmbeddedPositiveHilbert) = _
    rw [LinearEquiv.apply_symm_apply]
  have hcore_generator (n : ℕ) :
      continuousThetaCAPEmbeddedCoreGenerator (core n) =
        continuousThetaCAPEmbeddedCoreOperator (domainState n) := by
    rw [← continuousThetaCAPEmbeddedCoreOperator_apply]
    apply congrArg continuousThetaCAPEmbeddedCoreOperator
    apply Subtype.ext
    exact hcore_state n
  have hedges_eq (n : ℕ) :
      (continuousThetaCAPEmbeddedCoreInclusion (core n),
        continuousThetaCAPEmbeddedCoreGenerator (core n)) = edges n := by
    apply Prod.ext
    · exact (hcore_state n).trans (hdomainState n)
    · exact (hcore_generator n).trans (hoperatorState n)
  have hstate : Tendsto
      (fun n => continuousThetaCAPEmbeddedCoreInclusion (core n))
      atTop (nhds target) := by
    have hfst :=
      (continuous_fst.tendsto targetEdge).comp hedges_tendsto
    change Tendsto (fun n => (edges n).1) atTop
      (nhds targetEdge.1) at hfst
    have hfunctions :
        (fun n => continuousThetaCAPEmbeddedCoreInclusion (core n)) =
          (fun n => (edges n).1) := by
      funext n
      exact congrArg Prod.fst (hedges_eq n)
    rw [hfunctions]
    simpa only [targetEdge, Prod.fst] using hfst
  have hgenerator : Tendsto
      (fun n => continuousThetaCAPEmbeddedCoreGenerator (core n))
      atTop (nhds ((-alpha) • target)) := by
    have hsnd :=
      (continuous_snd.tendsto targetEdge).comp hedges_tendsto
    change Tendsto (fun n => (edges n).2) atTop
      (nhds targetEdge.2) at hsnd
    have hfunctions :
        (fun n => continuousThetaCAPEmbeddedCoreGenerator (core n)) =
          (fun n => (edges n).2) := by
      funext n
      exact congrArg Prod.snd (hedges_eq n)
    rw [hfunctions]
    simpa only [targetEdge, Prod.snd] using hsnd
  refine ⟨{
    core := core
    state_tendsto := hstate
    residual_tendsto := ?_
  }⟩
  have hscaled := hstate.const_smul alpha
  have hadd := hgenerator.add hscaled
  simpa using hadd

/-- For the canonical state, concrete profile-faithful core graph
approximation is equivalent to admission in the fixed positive graph. -/
theorem nonempty_coreGraphApproximation_iff_graphAdmission
    {alpha : ℂ} {hzero : centeredXiEEP alpha = 0} :
    Nonempty (CanonicalThetaCoreGraphApproximation alpha hzero) ↔
      CanonicalClosedThetaGraphAdmission alpha hzero
        NativeContinuousThetaPositiveSpectralRelation.continuousThetaCAPPositiveSpectralRelation := by
  constructor
  · rintro ⟨approximation⟩
    exact canonicalClosedThetaGraphAdmission_of_completedApproximation
      approximation.toCompletedApproximation
  · exact nonempty_coreGraphApproximation_of_graphAdmission

/-- Universal existence of the concrete profile-faithful core graph
approximations for native Xi zeros. -/
def HasCanonicalThetaCoreGraphApproximations : Prop :=
  ∀ sigma tau : ℝ, ∀ hzero : nativeXiEEP sigma tau = 0,
    Nonempty
      (CanonicalThetaCoreGraphApproximation
        (centeredSpectralParameter sigma tau)
        (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero))

/-- The concrete core approximations imply the completed approximations. -/
theorem hasCanonicalEulerCompletedApproximations_of_coreGraphApproximations
    (happrox : HasCanonicalThetaCoreGraphApproximations) :
    HasCanonicalEulerCompletedApproximations := by
  intro sigma tau hzero
  exact ⟨(Classical.choice (happrox sigma tau hzero)).toCompletedApproximation⟩

/-- Exact downstream endpoint: residual convergence for these concrete
profile-faithful Hat-carried Schwartz states is sufficient for Mathlib's
Riemann-hypothesis proposition. -/
theorem riemannHypothesis_of_canonicalThetaCoreGraphApproximations
    (happrox : HasCanonicalThetaCoreGraphApproximations) :
    RiemannHypothesis :=
  riemannHypothesis_of_canonicalEulerCompletedApproximations
    (hasCanonicalEulerCompletedApproximations_of_coreGraphApproximations
      happrox)

end

end NativeProfileFaithfulHatThetaCoreGraphApproximation
end AnalyticEEP
end HatHull
end EEPRH
