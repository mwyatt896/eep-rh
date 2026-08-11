import EEPRH.AnalyticEEP.NativeContinuousThetaPositivePortBoundaryMaps
import EEPRH.AnalyticEEP.NativeContinuousThetaPositiveSpectralRelation
import EEPRH.AnalyticEEP.NativeFullScaleEulerThetaPencil
import EEPRH.AnalyticEEP.NativeRiemannReduction

/-!
# Exact positive-lift boundary for closed Xi-zero theta modes

The source-return seam and the positive self-adjoint spectral relation are
now separately concrete.  This file states the one remaining cross-carrier
construction as data rather than hiding it inside an admission predicate:
a closed Euler--theta port must lift to a nonzero edge of the fixed positive
spectral relation.

It also proves the complete downstream implication.  Once such lifts are
constructed for every native Xi zero, spectral reality gives the centered
critical-line law and hence Mathlib's `RiemannHypothesis`.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaXiZeroPositiveLift

open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaPositivePortBoundaryMaps
open NativeContinuousThetaPositiveSpectralRelation
open NativeContinuousThetaSeamCompression
open NativeHedenmalmThetaGaugeCandidate
open NativeFullScaleEulerThetaPencil
open NativeRiemannReduction

noncomputable section

/-- A nonzero Hilbert realization of one centered Euler--theta spectral
parameter in the fixed positive CAP graph.  The graph and its domain were
defined without this parameter. -/
structure PositiveThetaSpectralLift (alpha : ℂ) where
  state : ContinuousThetaCAPEmbeddedPositiveHilbert
  nonzero : state ≠ 0
  graphEdge : (state, (-alpha) • state) ∈
    continuousThetaCAPPositiveSpectralRelation

/-- Every positive lift has real centered spectral parameter. -/
theorem PositiveThetaSpectralLift.parameter_im_eq_zero
    {alpha : ℂ}
    (lift : PositiveThetaSpectralLift alpha) :
    alpha.im = 0 :=
  alpha_im_eq_zero_of_mem_positiveSpectralRelation
    lift.graphEdge lift.nonzero

/-- Exact remaining cross-carrier realization property.

The antecedent is the already constructed native Xi boundary.  The output
is a mode of the independently fixed positive self-adjoint relation. -/
def HasPositiveLiftsForAllNativeXiZeros : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      Nonempty
        (PositiveThetaSpectralLift
          (centeredSpectralParameter sigma tau))

/-- Positive lifts for all native Xi zeros force the native critical line. -/
theorem nativeXiCriticalLine_of_positiveThetaSpectralLifts
    (hlifts : HasPositiveLiftsForAllNativeXiZeros) :
    NativeXiCriticalLineLaw := by
  intro sigma tau hzero
  let lift := Classical.choice (hlifts sigma tau hzero)
  have himag :
      (centeredSpectralParameter sigma tau).im = 0 :=
    lift.parameter_im_eq_zero
  exact
    (centeredSpectralParameter_im_eq_zero_iff sigma tau).mp himag

/-- The same concrete positive-lift construction closes the formal RH
reduction. -/
theorem riemannHypothesis_of_positiveThetaSpectralLifts
    (hlifts : HasPositiveLiftsForAllNativeXiZeros) :
    RiemannHypothesis :=
  riemannHypothesis_of_nativeXiCriticalLine
    (nativeXiCriticalLine_of_positiveThetaSpectralLifts hlifts)

/-- Independently of any positive lift, a native Xi zero already closes the
actual source-return traces at every logarithmic cut.  Thus the remaining
lift theorem does not need to reconstruct or assume seam closure. -/
theorem nativeXiZero_closes_fixedSourceTraceDomain
    (pairDerivative : ℝ)
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0)
    (x : ℝ) :
    bilateralThetaSourceCoefficientState
        (centeredSpectralParameter sigma tau) x ∈
      closedThetaSourceTraceDomain pairDerivative := by
  apply bilateralThetaSourceState_mem_closedTraceDomain_of_centeredXi
  exact centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero

/-- Pointwise seam closure and a positive spectral lift are logically
separate outputs.  This bundled theorem records both when the remaining lift
property is supplied. -/
theorem closedTrace_and_positiveLift_of_nativeXiZero
    (hlifts : HasPositiveLiftsForAllNativeXiZeros)
    (pairDerivative : ℝ)
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    (∀ x : ℝ,
      bilateralThetaSourceCoefficientState
          (centeredSpectralParameter sigma tau) x ∈
        closedThetaSourceTraceDomain pairDerivative) ∧
      Nonempty
        (PositiveThetaSpectralLift
          (centeredSpectralParameter sigma tau)) := by
  exact ⟨fun x =>
    nativeXiZero_closes_fixedSourceTraceDomain
      pairDerivative hzero x,
    hlifts sigma tau hzero⟩

end

end NativeContinuousThetaXiZeroPositiveLift
end AnalyticEEP
end HatHull
end EEPRH
