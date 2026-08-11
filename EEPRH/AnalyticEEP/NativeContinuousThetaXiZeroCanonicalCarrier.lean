import EEPRH.AnalyticEEP.NativeContinuousThetaXiZeroL2Mode
import EEPRH.AnalyticEEP.NativeContinuousThetaXiZeroPositiveLift

/-!
# Canonical positive carrier of a closed Xi-zero theta mode

The earlier positive-lift interface asked only for the existence of some
nonzero eigen-edge at the centered parameter.  That is too weak as a
cross-carrier statement: it does not require the edge to be the theta mode
constructed from the Xi zero.

This file removes that ambiguity.  It embeds the concrete `L²` theta mode in
the visible/reservoir diagonal of both closed CAP channels and then in the
positive chiral Hilbert carrier.  The source coordinate is deliberately left
zero here: this is the canonical *energy carrier*, not yet the
source-extended operator graph.  The embedding is proved faithful, so the
resulting positive state is nonzero.

No spectral admission, critical-line law, or RH statement is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaXiZeroCanonicalCarrier

open MeasureTheory
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaSeamCompression
open NativeContinuousThetaXiZeroL2Mode
open NativeContinuousThetaXiZeroPositiveLift
open NativeContinuousThetaPositiveSpectralRelation
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeFullScaleEulerThetaPencil
open NativeHedenmalmThetaGaugeCandidate

noncomputable section

/-- Put a scalar amplitude in the visible and reservoir roles, retaining the
arithmetic-source role as an external port. -/
def closedThetaEnergyRoleFiber :
    ℂ →ₗ[ℂ] ContinuousThetaRoleFiber where
  toFun := fun value => WithLp.toLp 2 ![value, 0, value]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro role
    fin_cases role <;> simp
  map_smul' := by
    intro scalar value
    apply PiLp.ext
    intro role
    fin_cases role <;> simp

/-- The same energy amplitude in both chiral CAP channels. -/
def closedThetaEnergyCoefficientFiber :
    ℂ →ₗ[ℂ] ContinuousThetaCAPCoefficientFiber :=
  closedCAPSeamEmbedding.comp closedThetaEnergyRoleFiber

/-- Read the visible coordinate of the lower CAP channel. -/
def closedThetaEnergyCoefficientProjection :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ] ℂ where
  toFun := fun state => WithLp.ofLp (WithLp.ofLp state 0) 0
  map_add' := by intro left right; simp
  map_smul' := by intro scalar state; simp

@[simp] theorem closedThetaEnergyCoefficientProjection_embedding
    (value : ℂ) :
    closedThetaEnergyCoefficientProjection
        (closedThetaEnergyCoefficientFiber value) = value := by
  rfl

/-- The finite carrier embedding is faithful. -/
theorem closedThetaEnergyCoefficientFiber_injective :
    Function.Injective closedThetaEnergyCoefficientFiber := by
  intro left right heq
  have := congrArg closedThetaEnergyCoefficientProjection heq
  simpa using this

/-- Continuous finite-fibre carrier embedding. -/
def closedThetaEnergyCoefficientFiberCLM :
    ℂ →L[ℂ] ContinuousThetaCAPCoefficientFiber :=
  LinearMap.toContinuousLinearMap closedThetaEnergyCoefficientFiber

/-- Continuous finite-fibre coordinate projection. -/
def closedThetaEnergyCoefficientProjectionCLM :
    ContinuousThetaCAPCoefficientFiber →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap closedThetaEnergyCoefficientProjection

/-- Pointwise embedding of scalar `L²` modes into the closed CAP coefficient
carrier. -/
def closedThetaEnergyCoefficientHilbert :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  closedThetaEnergyCoefficientFiberCLM.compLpL 2 volume

/-- Pointwise recovery of the scalar amplitude. -/
def closedThetaEnergyCoefficientHilbertProjection :
    ContinuousThetaCAPCoefficientHilbert →L[ℂ]
      Lp ℂ 2 (volume : Measure ℝ) :=
  closedThetaEnergyCoefficientProjectionCLM.compLpL 2 volume

/-- The completed projection is a left inverse of the completed carrier
embedding. -/
theorem closedThetaEnergyCoefficientHilbert_leftInverse :
    Function.LeftInverse closedThetaEnergyCoefficientHilbertProjection
      closedThetaEnergyCoefficientHilbert := by
  intro state
  apply Lp.ext (μ := volume)
  filter_upwards [
      ContinuousLinearMap.coeFn_compLpL
        closedThetaEnergyCoefficientFiberCLM state,
      ContinuousLinearMap.coeFn_compLpL
        closedThetaEnergyCoefficientProjectionCLM
          (closedThetaEnergyCoefficientHilbert state)]
      with x hembed hproject
  change
    (closedThetaEnergyCoefficientProjectionCLM.compLpL 2 volume)
        ((closedThetaEnergyCoefficientFiberCLM.compLpL 2 volume) state) x =
      state x
  have hproject' :
      (closedThetaEnergyCoefficientProjectionCLM.compLpL 2 volume)
          ((closedThetaEnergyCoefficientFiberCLM.compLpL 2 volume) state) x =
        closedThetaEnergyCoefficientProjectionCLM
          ((closedThetaEnergyCoefficientFiberCLM.compLpL 2 volume) state x) := by
    simpa [closedThetaEnergyCoefficientHilbert] using hproject
  rw [hproject', hembed]
  exact closedThetaEnergyCoefficientProjection_embedding (state x)

/-- The completed energy-carrier embedding is faithful. -/
theorem closedThetaEnergyCoefficientHilbert_injective :
    Function.Injective closedThetaEnergyCoefficientHilbert :=
  closedThetaEnergyCoefficientHilbert_leftInverse.injective

/-- Canonical positive Hilbert state associated to one closed Xi-zero mode. -/
def canonicalClosedThetaPositiveState
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    ContinuousThetaCAPEmbeddedPositiveHilbert :=
  continuousThetaCAPEmbeddedPositiveEquiv
    (closedThetaEnergyCoefficientHilbert
      (centeredThetaModeLp alpha hzero))

/-- The canonical positive state is nonzero. -/
theorem canonicalClosedThetaPositiveState_ne_zero
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    canonicalClosedThetaPositiveState alpha hzero ≠ 0 := by
  intro hstate
  have hcoefficient :
      closedThetaEnergyCoefficientHilbert
          (centeredThetaModeLp alpha hzero) = 0 := by
    apply continuousThetaCAPEmbeddedPositiveEquiv.injective
    simpa [canonicalClosedThetaPositiveState] using hstate
  have hmode : centeredThetaModeLp alpha hzero = 0 := by
    apply closedThetaEnergyCoefficientHilbert_injective
    simpa using hcoefficient
  exact centeredThetaModeLp_ne_zero alpha hzero hmode

/-- Exact graph-membership statement for the *specific* theta mode.  Unlike
the earlier existential lift interface, this proposition cannot be
satisfied by an unrelated eigenvector at the same parameter. -/
def CanonicalClosedThetaGraphAdmission
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0)
    (relation : Submodule ℂ
      (ContinuousThetaCAPEmbeddedPositiveHilbert ×
        ContinuousThetaCAPEmbeddedPositiveHilbert)) : Prop :=
  (canonicalClosedThetaPositiveState alpha hzero,
      (-alpha) • canonicalClosedThetaPositiveState alpha hzero) ∈ relation

/-- Canonical admission into the presently fixed positive CAP relation gives
an ordinary positive spectral lift, now with a state that is visibly tied to
the theta construction. -/
def positiveThetaSpectralLiftOfCanonicalAdmission
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0)
    (hadmission : CanonicalClosedThetaGraphAdmission alpha hzero
      continuousThetaCAPPositiveSpectralRelation) :
    PositiveThetaSpectralLift alpha where
  state := canonicalClosedThetaPositiveState alpha hzero
  nonzero := canonicalClosedThetaPositiveState_ne_zero alpha hzero
  graphEdge := hadmission

/-- Strong, non-ambiguous version of positive admission for every native Xi
zero. -/
def HasCanonicalPositiveAdmissionsForAllNativeXiZeros : Prop :=
  ∀ sigma tau : ℝ, ∀ hzero : nativeXiEEP sigma tau = 0,
    CanonicalClosedThetaGraphAdmission
      (centeredSpectralParameter sigma tau)
      (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)
      continuousThetaCAPPositiveSpectralRelation

/-- Canonical admissions imply the earlier existential lift interface. -/
theorem positiveLifts_of_canonicalPositiveAdmissions
    (hadmission : HasCanonicalPositiveAdmissionsForAllNativeXiZeros) :
    HasPositiveLiftsForAllNativeXiZeros := by
  intro sigma tau hzero
  let hcentered :
      centeredXiEEP (centeredSpectralParameter sigma tau) = 0 :=
    centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero
  exact ⟨positiveThetaSpectralLiftOfCanonicalAdmission
    (centeredSpectralParameter sigma tau) hcentered
      (hadmission sigma tau hzero)⟩

/-- The complete downstream RH reduction from the canonical, rather than
existentially unrelated, graph-admission statement. -/
theorem riemannHypothesis_of_canonicalPositiveAdmissions
    (hadmission : HasCanonicalPositiveAdmissionsForAllNativeXiZeros) :
    RiemannHypothesis :=
  riemannHypothesis_of_positiveThetaSpectralLifts
    (positiveLifts_of_canonicalPositiveAdmissions hadmission)

end

end NativeContinuousThetaXiZeroCanonicalCarrier
end AnalyticEEP
end HatHull
end EEPRH
