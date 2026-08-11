import EEPRH.AnalyticEEP.NativeContinuousThetaXiZeroCanonicalCarrier
import EEPRH.AnalyticEEP.NativeContinuousThetaPositiveSpectralRelation
import EEPRH.AnalyticEEP.NativeContinuousThetaThreeRoleAssembly

/-!
# Completed graph limit for the faithful Hat--theta current

The finite faithful Hat carrier retains every authenticated occurrence, but
the final Euler operator is the unbounded continuous logarithmic-scale CAP
operator.  Exact admission at a finite cutoff is therefore not the correct
completion statement: finite cutoffs retain an exterior source/tail
residual.  The correct endpoint is a closed-graph argument.

This file formalizes that endpoint without assuming graph admission.  A
`CanonicalEulerCompletedApproximation` consists of actual domain vectors of
the already constructed parameter-independent operator, convergence to the
specific canonical Xi-zero theta state, and convergence of the pencil
residual to zero.  Closedness then supplies the desired graph edge.

The final section records the existing source-return obstruction.  The raw
three-role differential assembly has a nonzero visible return at the central
scale, so it cannot instantiate the approximation merely by erasing the
source coordinate.  A valid finite Green theorem must route that return to a
boundary port before the residual limit can be proved.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeFaithfulHatThetaCompletedGraphLimit

open Filter
open MeasureTheory
open NativeCenteredThetaGaugePencil
open NativeHedenmalmThetaGaugeCandidate
open NativeCompletedXiEEP
open NativeContinuousThetaCAPUnboundedPencil
open NativeContinuousThetaPositiveSpectralRelation
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeContinuousThetaThreeRoleAssembly
open NativeContinuousThetaBilateralSourcePort
open NativeFullScaleEulerThetaPencil

noncomputable section

/-! ## A general closed-graph residual lemma -/

section General

variable {H : Type*}
  [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Domain approximants for a fixed closed operator pencil.  The residual is
written as `A x_n + alpha x_n`; no eigenvalue or graph-membership statement
is stored in the structure. -/
structure ClosedPencilApproximation
    (operator : H →ₗ.[ℂ] H) (alpha : ℂ) (limit : H) where
  state : ℕ → operator.domain
  state_tendsto :
    Tendsto (fun n => (state n : H)) atTop (nhds limit)
  residual_tendsto :
    Tendsto
      (fun n => operator (state n) + alpha • (state n : H))
      atTop (nhds 0)

/-- Vanishing pencil residual and convergence of the states force convergence
of the operator images to `-alpha` times the limiting state. -/
theorem ClosedPencilApproximation.operator_tendsto
    {operator : H →ₗ.[ℂ] H} {alpha : ℂ} {limit : H}
    (approximation : ClosedPencilApproximation operator alpha limit) :
    Tendsto (fun n => operator (approximation.state n)) atTop
      (nhds ((-alpha) • limit)) := by
  have hscaled :
      Tendsto (fun n => alpha • (approximation.state n : H)) atTop
        (nhds (alpha • limit)) :=
    approximation.state_tendsto.const_smul alpha
  have hdifference := approximation.residual_tendsto.sub hscaled
  convert hdifference using 1 <;> simp

/-- Closedness converts an approximate eigen-equation into an actual graph
edge.  This is the operator-topology step needed by the EEP completion. -/
theorem ClosedPencilApproximation.mem_graph
    {operator : H →ₗ.[ℂ] H} {alpha : ℂ} {limit : H}
    (approximation : ClosedPencilApproximation operator alpha limit)
    (hclosed : operator.IsClosed) :
    (limit, (-alpha) • limit) ∈ operator.graph := by
  apply hclosed.mem_of_tendsto
    (approximation.state_tendsto.prodMk_nhds
      approximation.operator_tendsto)
  exact Eventually.of_forall fun n =>
    (LinearPMap.mem_graph_iff operator).2
      ⟨approximation.state n, rfl, rfl⟩

end General

/-! ## The canonical Xi-zero specialization -/

/-- The exact completed approximation that the faithful Hat-to-theta finite
Green identity must construct.  Its limit is not existentially chosen: it is
the already constructed nonzero canonical Xi-zero theta state. -/
abbrev CanonicalEulerCompletedApproximation
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :=
  ClosedPencilApproximation
    continuousThetaCAPMinimalClosedOperator alpha
    (canonicalClosedThetaPositiveState alpha hzero)

/-- Any independently constructed completed approximation supplies canonical
graph admission into the fixed positive self-adjoint relation. -/
theorem canonicalClosedThetaGraphAdmission_of_completedApproximation
    {alpha : ℂ} {hzero : centeredXiEEP alpha = 0}
    (approximation : CanonicalEulerCompletedApproximation alpha hzero) :
    CanonicalClosedThetaGraphAdmission alpha hzero
      continuousThetaCAPPositiveSpectralRelation := by
  exact approximation.mem_graph
    continuousThetaCAPMinimalClosedOperator_isClosed

/-- A completed approximation of the specific canonical current already has
the independently proved nonzero limit needed by spectral reality. -/
theorem canonicalCompletedApproximation_limit_ne_zero
    {alpha : ℂ} {hzero : centeredXiEEP alpha = 0}
    (_approximation : CanonicalEulerCompletedApproximation alpha hzero) :
    canonicalClosedThetaPositiveState alpha hzero ≠ 0 :=
  canonicalClosedThetaPositiveState_ne_zero alpha hzero

/-- Completed-graph version of universal canonical admission.  This is the
correct limit statement for a finite Hat/CAP approximation: finite residuals
need not vanish exactly, but they must converge to zero while the states
converge to the fixed canonical theta current. -/
def HasCanonicalEulerCompletedApproximations : Prop :=
  ∀ sigma tau : ℝ, ∀ hzero : nativeXiEEP sigma tau = 0,
    Nonempty
      (CanonicalEulerCompletedApproximation
        (centeredSpectralParameter sigma tau)
        (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero))

/-- Completed approximations promote to the already audited canonical graph
admissions by closedness of the fixed positive operator. -/
theorem canonicalPositiveAdmissions_of_completedApproximations
    (happrox : HasCanonicalEulerCompletedApproximations) :
    HasCanonicalPositiveAdmissionsForAllNativeXiZeros := by
  intro sigma tau hzero
  exact canonicalClosedThetaGraphAdmission_of_completedApproximation
    (Classical.choice (happrox sigma tau hzero))

/-- Downstream endpoint of the completed-graph route.  This theorem does not
construct the approximations; it proves that the finite residual/convergence
statement is sufficient for Mathlib's exact RH proposition. -/
theorem riemannHypothesis_of_canonicalEulerCompletedApproximations
    (happrox : HasCanonicalEulerCompletedApproximations) :
    RiemannHypothesis :=
  riemannHypothesis_of_canonicalPositiveAdmissions
    (canonicalPositiveAdmissions_of_completedApproximations happrox)

/-! ## Regression boundary: the affine source may not be erased -/

/-- The natural source-retaining theta jet does not have zero ordinary
three-role residual at the central scale.  Consequently the completed
approximation cannot be obtained by declaring the source-erased theta state
an eigenvector of the raw three-role assembly. -/
theorem rawThreeRoleThetaResidual_cannot_close
    (alpha : ℂ) :
    primitiveThreeRolePencilResidualJet 0 alpha
        (lowerCoupledThetaSourceState alpha 0)
        (lowerCoupledThetaSourceStateFirst alpha 0) ≠ 0 :=
  lowerPrimitiveThreeRolePencilResidual_zero_ne alpha

end

end NativeFaithfulHatThetaCompletedGraphLimit
end AnalyticEEP
end HatHull
end EEPRH
