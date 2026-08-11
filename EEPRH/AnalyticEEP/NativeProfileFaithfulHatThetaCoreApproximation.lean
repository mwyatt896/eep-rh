import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaGraphBoundary

/-!
# Unconditional norm approximation of the canonical theta state

Profile-faithful Hat refinement alone is constant after continuous readout.
The next legitimate approximation must therefore vary the analytic profile.
This file constructs the part that follows from standard Hilbert completion:
Schwartz-core CAP profiles approximating the specific canonical theta state,
each transported through an equally deep authenticated Hat cylinder carrier.

The resulting positive readouts converge in norm to the canonical state.
No operator-residual convergence is claimed.  That second, graph-norm half
is exactly the source-aware Green/colligation theorem still required by the
completed-graph endpoint.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaCoreApproximation

open Filter
open Set
open NativeHedenmalmThetaGaugeCandidate
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCAPUnboundedPencil
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-- A sequence of genuine Schwartz-core states converging to the specific
canonical Xi-zero positive theta current. -/
structure CanonicalThetaCoreNormApproximation
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) where
  core : ℕ → ContinuousThetaCAPSchwartzCore
  state_tendsto :
    Tendsto
      (fun n => continuousThetaCAPEmbeddedCoreInclusion (core n))
      atTop (nhds (canonicalClosedThetaPositiveState alpha hzero))

/-- Density of the authenticated Schwartz core supplies the norm
approximation for every canonical Xi-zero current. -/
theorem exists_canonicalThetaCoreNormApproximation
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    Nonempty (CanonicalThetaCoreNormApproximation alpha hzero) := by
  let target := canonicalClosedThetaPositiveState alpha hzero
  have hmem : target ∈ closure
      (Set.range continuousThetaCAPEmbeddedCoreInclusion) := by
    rw [denseRange_continuousThetaCAPEmbeddedCoreInclusion.closure_range]
    exact Set.mem_univ target
  rcases (mem_closure_iff_seq_limit.mp hmem) with
    ⟨values, hvalues, htendsto⟩
  choose core hcore using hvalues
  refine ⟨{
    core := core
    state_tendsto := ?_
  }⟩
  have heq :
      (fun n => continuousThetaCAPEmbeddedCoreInclusion (core n)) =
        values := by
    funext n
    exact hcore n
  rw [heq]
  exact htendsto

/-- Recover the two-channel coefficient profile of a core state from its
positive embedded realization. -/
def coreCoefficientProfile
    {alpha : ℂ} {hzero : centeredXiEEP alpha = 0}
    (approximation : CanonicalThetaCoreNormApproximation alpha hzero)
    (n : ℕ) : ContinuousThetaCAPCoefficientHilbert :=
  continuousThetaCAPEmbeddedPositiveEquiv.symm
    (continuousThetaCAPEmbeddedCoreInclusion (approximation.core n))

/-- Put the `n`th analytic core approximant into the depth-`n`
profile-faithful Hat cylinder carrier. -/
def canonicalThetaCoreHatApproximation
    {alpha : ℂ} {hzero : centeredXiEEP alpha = 0}
    (approximation : CanonicalThetaCoreNormApproximation alpha hzero)
    (n : ℕ) : ThetaProfileHatHilbert n :=
  thetaProfileHatJ n (coreCoefficientProfile approximation n)

/-- Cross-carrier readout of each Hat approximant is exactly the original
positive Schwartz-core state. -/
theorem canonicalThetaCoreHatApproximation_toPositive
    {alpha : ℂ} {hzero : centeredXiEEP alpha = 0}
    (approximation : CanonicalThetaCoreNormApproximation alpha hzero)
    (n : ℕ) :
    thetaProfileHatToPositive n
        (canonicalThetaCoreHatApproximation approximation n) =
      continuousThetaCAPEmbeddedCoreInclusion
        (approximation.core n) := by
  simp [canonicalThetaCoreHatApproximation,
    coreCoefficientProfile]

/-- The concrete, profile-varying Hat readouts converge to the canonical
continuous theta state.  This proves the state-convergence half of the
completed-graph program unconditionally. -/
theorem canonicalThetaCoreHatApproximation_tendsto
    {alpha : ℂ} {hzero : centeredXiEEP alpha = 0}
    (approximation : CanonicalThetaCoreNormApproximation alpha hzero) :
    Tendsto
      (fun n => thetaProfileHatToPositive n
        (canonicalThetaCoreHatApproximation approximation n))
      atTop (nhds (canonicalClosedThetaPositiveState alpha hzero)) := by
  have heq :
      (fun n => thetaProfileHatToPositive n
          (canonicalThetaCoreHatApproximation approximation n)) =
        (fun n => continuousThetaCAPEmbeddedCoreInclusion
          (approximation.core n)) := by
    funext n
    exact canonicalThetaCoreHatApproximation_toPositive approximation n
  rw [heq]
  exact approximation.state_tendsto

end

end NativeProfileFaithfulHatThetaCoreApproximation
end AnalyticEEP
end HatHull
end EEPRH
