import EEPRH.AnalyticEEP.NativeContinuousThetaCAPCayleyBridge
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaCutoffCompletion
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaResidualFactorizationBoundary

/-!
# Exact boundary between the finite theta intertwining and the fixed graph

The finite source-aware Hat/CAP construction proves an exact equation with a
parameter-independent *source-separated* generator.  Separately, the native
continuous CAP core has a closed self-adjoint realization and therefore a
full-carrier Cayley unitary.  This file compares those two constructions.

The comparison has two outcomes.

1. Admission of the canonical theta state to the fixed self-adjoint graph is
   exactly equivalent to its admission to the full-carrier Cayley equation.
   Cayley packaging neither loses channels nor adds a spectral premise.

2. The source-separated finite generator is not the current continuous CAP
   generator.  At the central logarithmic scale the latter retains the exact
   nonzero source witness `-5 i K(0)`.  Thus the finite identity and all of its
   cutoff limits cannot be re-labelled as a graph approximation for the
   existing operator.

This is a formal operator-identification boundary, not a numerical test.  No
Xi-zero location, critical-line law, or RH conclusion is assumed in the
separation theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaCayleyGraphBoundary

open scoped LinearPMap

open NativeCenteredThetaModeDifferential
open NativeContinuousThetaBilateralSourcePort
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCAPUnboundedPencil
open NativeContinuousThetaCAPCayleyBridge
open NativeContinuousThetaNondegenerateChiralBoundaryRelation
open NativeContinuousThetaPositiveSpectralRelation
open NativeContinuousThetaSeamCompression
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeContinuousThetaXiZeroSourceCarrier
open NativeHedenmalmThetaGaugeCandidate
open NativeProfileFaithfulHatThetaFiniteIntertwining
open NativeProfileFaithfulHatThetaResidualFactorizationBoundary

noncomputable section

/-! ## Full-carrier Cayley admission -/

/-- Canonical theta admission written in bounded full-carrier Cayley form.
The witness remains an actual domain vector of the fixed unbounded operator;
the equation is imposed on its complete Hat/CAP incoming port. -/
def CanonicalClosedThetaCayleyAdmission
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) : Prop :=
  ∃ state : NativeClosedDomain,
    (state : NativeCarrier) =
        canonicalClosedThetaPositiveState alpha hzero ∧
      (alpha + Complex.I) •
          continuousThetaCAPCayleyUnitary (cayleyIncomingPort state) =
        (alpha - Complex.I) • cayleyIncomingPort state

/-- The bounded Cayley statement is exactly the original canonical graph
statement.  In particular it is not a new admission assumption and does not
collapse the state to the scalar eigenphase. -/
theorem canonicalClosedThetaCayleyAdmission_iff_graphAdmission
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    CanonicalClosedThetaCayleyAdmission alpha hzero ↔
      CanonicalClosedThetaGraphAdmission alpha hzero
        continuousThetaCAPPositiveSpectralRelation := by
  constructor
  · rintro ⟨state, hstate, hcayley⟩
    have heigen : NativeClosedOperator state =
        (-alpha) • (state : NativeCarrier) :=
      (graph_equation_iff_cayley_equation alpha state).2 hcayley
    change
      (canonicalClosedThetaPositiveState alpha hzero,
        (-alpha) • canonicalClosedThetaPositiveState alpha hzero) ∈
          NativeClosedOperator.graph
    rw [LinearPMap.mem_graph_iff]
    refine ⟨state, hstate, ?_⟩
    simpa [hstate] using heigen
  · intro hadmission
    change
      (canonicalClosedThetaPositiveState alpha hzero,
        (-alpha) • canonicalClosedThetaPositiveState alpha hzero) ∈
          NativeClosedOperator.graph at hadmission
    rw [LinearPMap.mem_graph_iff] at hadmission
    rcases hadmission with ⟨state, hstate, hoperator⟩
    refine ⟨state, hstate, ?_⟩
    apply (graph_equation_iff_cayley_equation alpha state).1
    simpa [hstate] using hoperator

/-! ## The exact operator-identification test -/

/-- The derivative-plus-companion generator underlying the already proved
self-adjoint continuous CAP operator, written on one coefficient first jet. -/
def existingCAPCoefficientGeneratorJet
    (state firstDerivative : ContinuousThetaCAPCoefficientFiber) :
    ContinuousThetaCAPCoefficientFiber :=
  (-Complex.I) • firstDerivative +
    continuousThetaCAPCompanionFiberCLM state

/-- The residual is the existing generator plus the spectral carrier term. -/
theorem coefficientPencilResidualJet_eq_existingGenerator_add
    (alpha : ℂ)
    (state firstDerivative : ContinuousThetaCAPCoefficientFiber) :
    coefficientPencilResidualJet alpha state firstDerivative =
      existingCAPCoefficientGeneratorJet state firstDerivative +
        alpha • state := by
  rfl

/-- At a centered-Xi zero, the source-separated local generator is exactly
`-alpha` times the canonical closed energy state, but the generator of the
existing self-adjoint CAP operator is *not* that value at the central scale.

This theorem is the finite symbolic reason that the completed cutoff theorem
does not yet construct a graph approximation for the current operator. -/
theorem sourceSeparatedGenerator_ne_existingCAPGenerator_at_zero
    (pairDerivative : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    sourceSeparatedEnergyGeneratorCoefficientJet pairDerivative
        (bilateralThetaSourceCoefficientState alpha 0)
        (bilateralThetaSourceCoefficientStateFirst alpha 0) ≠
      existingCAPCoefficientGeneratorJet
        (closedThetaEnergyCoefficientFiber (centeredThetaMode alpha 0))
        (closedThetaEnergyCoefficientFiber
          (deriv (centeredThetaMode alpha) 0)) := by
  intro heq
  have hsource := sourceSeparatedEnergyGenerator_canonical_of_centeredXi
    pairDerivative alpha 0 hzero
  have hexisting :
      existingCAPCoefficientGeneratorJet
          (closedThetaEnergyCoefficientFiber (centeredThetaMode alpha 0))
          (closedThetaEnergyCoefficientFiber
            (deriv (centeredThetaMode alpha) 0)) =
        (-alpha) •
          closedThetaEnergyCoefficientFiber (centeredThetaMode alpha 0) := by
    rw [← heq]
    exact hsource
  apply lowerThetaDiagonalCoefficientResidual_zero_ne alpha
  rw [coefficientPencilResidualJet_eq_existingGenerator_add, hexisting]
  module

/-- Compact statement of what the current construction proves at a zero:
the source-aware equation closes exactly, while identification with the
existing self-adjoint generator is formally false. -/
theorem finite_source_equation_and_fixed_graph_separate
    (pairDerivative : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    sourceSeparatedEnergyGeneratorCoefficientJet pairDerivative
        (bilateralThetaSourceCoefficientState alpha 0)
        (bilateralThetaSourceCoefficientStateFirst alpha 0) =
        (-alpha) •
          closedThetaEnergyCoefficientFiber (centeredThetaMode alpha 0) ∧
      sourceSeparatedEnergyGeneratorCoefficientJet pairDerivative
          (bilateralThetaSourceCoefficientState alpha 0)
          (bilateralThetaSourceCoefficientStateFirst alpha 0) ≠
        existingCAPCoefficientGeneratorJet
          (closedThetaEnergyCoefficientFiber (centeredThetaMode alpha 0))
          (closedThetaEnergyCoefficientFiber
            (deriv (centeredThetaMode alpha) 0)) := by
  exact ⟨sourceSeparatedEnergyGenerator_canonical_of_centeredXi
      pairDerivative alpha 0 hzero,
    sourceSeparatedGenerator_ne_existingCAPGenerator_at_zero
      pairDerivative alpha hzero⟩

end

end NativeProfileFaithfulHatThetaCayleyGraphBoundary
end AnalyticEEP
end HatHull
end EEPRH
