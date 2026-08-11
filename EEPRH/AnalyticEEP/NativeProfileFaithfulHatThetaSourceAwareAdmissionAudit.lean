import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceAwareCayleyRelation

/-!
# Admission audit for the source-aware Hat scale relation

The fixed source-aware unitary is a complete conservative transport on the
full hierarchy carrier.  A source inserted at only one collar, however, is a
boundary inlet rather than a scale eigenmode.  This file proves that
distinction exactly.

The result is constructive: the primitive Hat colligation moves a pure
memory inlet to a pure visible-detail outlet.  Those two orthogonal port
roles cannot by themselves satisfy one scalar Cayley eigenphase equation.
Therefore a valid Euler admission must use a coherent multiscale current;
it cannot identify a single source-routing event with the completed mode.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaSourceAwareAdmissionAudit

open NativeProfileFaithfulHatThetaScaleMemoryUnitary
open NativeProfileFaithfulHatThetaSourceMemoryHilbert
open NativeProfileFaithfulHatThetaSourceAwareScaleUnitary
open NativeProfileFaithfulHatThetaSourceAwareCayleyRelation
open NativeContinuousThetaCAPHilbertCarrier

noncomputable section

local instance twoSidedHierarchyDecidableEq :
    DecidableEq TwoSidedHierarchy :=
  Classical.decEq _

/-- The marked stationary hierarchy is fixed by one scale translation. -/
@[simp]
theorem shift_stationaryH :
    TwoSidedHierarchy.shift TwoSidedHierarchy.stationaryH =
      TwoSidedHierarchy.stationaryH := by
  apply TwoSidedHierarchy.ext
  funext scale
  rfl

/-- Evaluating the one-collar memory seed at its supporting hierarchy
recovers the complete normalized memory injection. -/
@[simp]
theorem thetaSourceAwareScaleMemorySeed_apply_stationaryH
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    thetaSourceAwareScaleMemorySeed profile
        TwoSidedHierarchy.stationaryH =
      normalizedThetaSourceMemoryInjection profile := by
  unfold thetaSourceAwareScaleMemorySeed
  exact lp.single_apply_self 2 _ _

/-- Evaluating the routed outlet at the same stationary hierarchy recovers
the complete visible-detail injection. -/
@[simp]
theorem thetaSourceAwareScaleVisibleOutput_apply_stationaryH
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    thetaSourceAwareScaleVisibleOutput profile
        TwoSidedHierarchy.stationaryH =
      normalizedThetaSourceVisibleInjectionLinearMap profile := by
  unfold thetaSourceAwareScaleVisibleOutput
  rw [shift_stationaryH]
  exact lp.single_apply_self 2 _ _

/-- The normalized authenticated detail is nonzero exactly when its source
profile is nonzero. -/
theorem normalizedThetaSourceOccurrenceDetail_ne_zero
    {profile : ContinuousThetaCAPCoefficientHilbert}
    (hprofile : profile ≠ 0) :
    normalizedThetaSourceOccurrenceDetailIsometry profile ≠ 0 := by
  simpa using
    (normalizedThetaSourceOccurrenceDetailIsometry.injective.ne hprofile)

/-- A single source-memory routing event cannot be an eigenmode of the fixed
source-aware Cayley relation for any finite complex parameter.  Both the
visible and memory equations would force simultaneously `alpha = -i` and
`alpha = i`.

This is not a failure of the conservative colligation.  It proves that the
completed Euler current must occupy a coherent scale orbit rather than one
isolated collar. -/
theorem not_cayleyEigenEquation_sourceMemorySeed
    (alpha : ℂ)
    {profile : ContinuousThetaCAPCoefficientHilbert}
    (hprofile : profile ≠ 0) :
    ¬ SourceAwareCayleyEigenEquation alpha
        (thetaSourceAwareScaleMemorySeed profile) := by
  intro heigen
  have hroute := heigen
  unfold SourceAwareCayleyEigenEquation at hroute
  rw [thetaSourceAwareScaleUnitary_sourceMemorySeed] at hroute
  have hlocal := congrArg
    (fun state : ThetaSourceAwareTwoSidedScaleHilbert =>
      state TwoSidedHierarchy.stationaryH) hroute
  change
    (alpha + Complex.I) •
        thetaSourceAwareScaleVisibleOutput profile
          TwoSidedHierarchy.stationaryH =
      (alpha - Complex.I) •
        thetaSourceAwareScaleMemorySeed profile
          TwoSidedHierarchy.stationaryH at hlocal
  rw [thetaSourceAwareScaleVisibleOutput_apply_stationaryH,
    thetaSourceAwareScaleMemorySeed_apply_stationaryH] at hlocal
  have hvisible := congrArg
    (fun state : ThetaProfileScaleMemoryHilbert 0 =>
      (scaleMemoryPair state).1) hlocal
  have hmemory := congrArg
    (fun state : ThetaProfileScaleMemoryHilbert 0 =>
      (scaleMemoryPair state).2) hlocal
  have hvisible' :
      (alpha + Complex.I) •
          normalizedThetaSourceOccurrenceDetailIsometry profile = 0 := by
    simpa [normalizedThetaSourceVisibleInjectionLinearMap,
      normalizedThetaSourceMemoryInjection, scaleMemoryPair] using hvisible
  have hmemory' :
      0 = (alpha - Complex.I) •
          normalizedThetaSourceOccurrenceDetailIsometry profile := by
    simpa [normalizedThetaSourceVisibleInjectionLinearMap,
      normalizedThetaSourceMemoryInjection, scaleMemoryPair] using hmemory
  have hdetail :
      normalizedThetaSourceOccurrenceDetailIsometry profile ≠ 0 :=
    normalizedThetaSourceOccurrenceDetail_ne_zero hprofile
  have hplus : alpha + Complex.I = 0 := by
    rcases smul_eq_zero.mp hvisible' with h | h
    · exact h
    · exact False.elim (hdetail h)
  have hminus : alpha - Complex.I = 0 := by
    rcases smul_eq_zero.mp hmemory'.symm with h | h
    · exact h
    · exact False.elim (hdetail h)
  have hi : (2 : ℂ) * Complex.I = 0 := by
    linear_combination hplus - hminus
  exact (mul_ne_zero (by norm_num) Complex.I_ne_zero) hi

end

end NativeProfileFaithfulHatThetaSourceAwareAdmissionAudit
end AnalyticEEP
end HatHull
end EEPRH
