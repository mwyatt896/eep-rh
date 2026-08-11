import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSynthesis
import EEPRH.AnalyticEEP.NativeFaithfulHatThetaCompletedGraphLimit

/-!
# Graph boundary of profile-faithful Hat refinement

The profile-faithful replacement removes the old scalar-readout collapse.
This file checks whether Hat observation depth by itself supplies the
completed-graph approximation required by the positive operator.

It does not.  Exact coarsening sends every refined Hat level back to the same
continuous canonical theta state.  Hence, whenever that state is in the
operator domain, the residual sequence obtained by varying only Hat depth is
constant.  It tends to zero exactly when the full eigen-equation already
holds.

This is a useful design theorem: the remaining approximants must vary in the
continuous source/scale profile (for example through a genuine source-aware
Green cutoff), not merely in the finite Hat cylinder address.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaGraphBoundary

open Filter
open NativeHedenmalmThetaGaugeCandidate
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCAPUnboundedPencil
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-- Continuous positive readout of each finite Hat level. -/
def canonicalThetaProfileReadoutSequence
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    ℕ → ContinuousThetaCAPEmbeddedPositiveHilbert :=
  fun depth =>
    thetaProfileHatToPositive depth
      ((canonicalThetaProfileHatTower alpha hzero).state depth)

/-- Refining the Hat address does not alter the underlying continuous theta
profile. -/
theorem canonicalThetaProfileReadoutSequence_eq
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0)
    (depth : ℕ) :
    canonicalThetaProfileReadoutSequence alpha hzero depth =
      canonicalClosedThetaPositiveState alpha hzero :=
  canonicalThetaProfileHatTower_toPositive alpha hzero depth

/-- Consequently the continuous readout converges, trivially and exactly, to
the canonical state. -/
theorem canonicalThetaProfileReadoutSequence_tendsto
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    Tendsto (canonicalThetaProfileReadoutSequence alpha hzero)
      atTop (nhds (canonicalClosedThetaPositiveState alpha hzero)) := by
  have heq :
      canonicalThetaProfileReadoutSequence alpha hzero =
        (fun _ : ℕ => canonicalClosedThetaPositiveState alpha hzero) := by
    funext depth
    exact canonicalThetaProfileReadoutSequence_eq alpha hzero depth
  rw [heq]
  exact tendsto_const_nhds

/-- If the canonical state is already in the closed operator domain, bundle
that domain witness.  No domain membership is asserted by this definition. -/
def canonicalThetaDomainState
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0)
    (hdom : canonicalClosedThetaPositiveState alpha hzero ∈
      continuousThetaCAPMinimalClosedOperator.domain) :
    continuousThetaCAPMinimalClosedOperator.domain :=
  ⟨canonicalClosedThetaPositiveState alpha hzero, hdom⟩

/-- The residual obtained by varying only Hat observation depth is exactly
constant after the profile-faithful cross-carrier readout. -/
def canonicalThetaHatDepthResidualSequence
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0)
    (hdom : canonicalClosedThetaPositiveState alpha hzero ∈
      continuousThetaCAPMinimalClosedOperator.domain) :
    ℕ → ContinuousThetaCAPEmbeddedPositiveHilbert :=
  fun _depth =>
    continuousThetaCAPMinimalClosedOperator
        (canonicalThetaDomainState alpha hzero hdom) +
      alpha • canonicalClosedThetaPositiveState alpha hzero

/-- Hat-depth residual convergence is equivalent to the exact positive graph
equation.  Thus pure cylinder refinement cannot manufacture the missing
operator admission. -/
theorem canonicalThetaHatDepthResidual_tendsto_zero_iff
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0)
    (hdom : canonicalClosedThetaPositiveState alpha hzero ∈
      continuousThetaCAPMinimalClosedOperator.domain) :
    Tendsto
        (canonicalThetaHatDepthResidualSequence alpha hzero hdom)
        atTop (nhds 0) ↔
      continuousThetaCAPMinimalClosedOperator
          (canonicalThetaDomainState alpha hzero hdom) +
        alpha • canonicalClosedThetaPositiveState alpha hzero = 0 := by
  let residual : ContinuousThetaCAPEmbeddedPositiveHilbert :=
    continuousThetaCAPMinimalClosedOperator
        (canonicalThetaDomainState alpha hzero hdom) +
      alpha • canonicalClosedThetaPositiveState alpha hzero
  change Tendsto (fun _ : ℕ => residual) atTop (nhds 0) ↔ residual = 0
  constructor
  · intro htendsto
    exact (tendsto_nhds_unique htendsto tendsto_const_nhds).symm
  · intro hzeroResidual
    rw [hzeroResidual]
    exact tendsto_const_nhds

/-- Equivalent graph spelling of the zero residual. -/
theorem canonicalThetaHatDepthResidual_eq_zero_iff_graph
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0)
    (hdom : canonicalClosedThetaPositiveState alpha hzero ∈
      continuousThetaCAPMinimalClosedOperator.domain) :
    (continuousThetaCAPMinimalClosedOperator
          (canonicalThetaDomainState alpha hzero hdom) +
        alpha • canonicalClosedThetaPositiveState alpha hzero = 0) ↔
      (canonicalClosedThetaPositiveState alpha hzero,
          (-alpha) • canonicalClosedThetaPositiveState alpha hzero) ∈
        continuousThetaCAPMinimalClosedOperator.graph := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · intro hresidual
    refine ⟨canonicalThetaDomainState alpha hzero hdom, rfl, ?_⟩
    calc
      continuousThetaCAPMinimalClosedOperator
          (canonicalThetaDomainState alpha hzero hdom) =
          continuousThetaCAPMinimalClosedOperator
              (canonicalThetaDomainState alpha hzero hdom) +
            alpha • canonicalClosedThetaPositiveState alpha hzero -
            alpha • canonicalClosedThetaPositiveState alpha hzero := by
              module
      _ = 0 - alpha • canonicalClosedThetaPositiveState alpha hzero := by
            rw [hresidual]
      _ = (-alpha) • canonicalClosedThetaPositiveState alpha hzero := by
            module
  · rintro ⟨state, hstate, heq⟩
    have hstateSubtype :
        state = canonicalThetaDomainState alpha hzero hdom := by
      apply Subtype.ext
      exact hstate
    subst state
    rw [heq]
    module

end

end NativeProfileFaithfulHatThetaGraphBoundary
end AnalyticEEP
end HatHull
end EEPRH
