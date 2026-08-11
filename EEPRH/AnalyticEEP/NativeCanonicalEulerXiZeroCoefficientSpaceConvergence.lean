import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroCoherentSourceEmbedding
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget

/-!
# Xi-zero coefficient-space convergence feasibility

The coherent source redesign fixes the finite occurrence support, but it does
not identify two different coefficient sequences:

* the affine source sequence is the parameter-independent theta-kernel cutoff
  after the fixed cross-role injection;
* the Duhamel sequence is the parameter-dependent natural-interior scale
  defect and already converges strongly to the completed Duhamel memory.

This file records both normal forms, imports the genuine Duhamel convergence,
and proves an exact if-and-only-if reduction for the requested affine-source
limit.  The missing assertion is precisely that the source--Duhamel
coefficient gap tends to zero.  No path count, abstract completion, or
unproved source-matching premise is inserted.

All proved coefficient limits are lifted through the existing bounded K6.1
coherent synthesis by `ContinuousLinearMap.continuous`; no filter rewrite is
used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroCoefficientSpaceConvergence

open Filter Topology
open NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerFusedHodgeDuhamelSameCurrentOccurrence
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerThetaDuhamelEndpointCompletion
open NativeCanonicalEulerXiZeroCoherentSourceEmbedding
open NativeCanonicalEulerXiZeroFullRadiusSourceLimitA10
open NativeCanonicalEulerXiZeroMainStokesLocalIncidenceGate
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeContinuousThetaCAPHilbertCarrier
open NativeFullScaleEulerThetaPencil
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff

noncomputable section

/-! ## The two coefficient sequences -/

/-- The finite affine source coefficient sequence used by the coherent source
embedding. -/
def canonicalCrossRoleSourceCoefficientProfile
    (sigma tau : ℝ) (radius : ℕ) :
    ContinuousThetaCAPCoefficientHilbert :=
  fusedCrossRoleThetaSourceProfile
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius)

/-- Exact finite normal form: this is a cutoff of the fixed theta source,
not a Duhamel interior profile. -/
theorem canonicalCrossRoleSourceCoefficientProfile_eq_injectedCutoff
    (sigma tau : ℝ) (radius : ℕ) :
    canonicalCrossRoleSourceCoefficientProfile sigma tau radius =
      crossRoleSourceInjectionProfileCLM
        (thetaKernelSourceCutoffProfile (radius : ℝ)) :=
  rfl

/-- Root feasibility check: the radius-zero affine source is zero in `L²`. -/
theorem canonicalCrossRoleSourceCoefficientProfile_zero
    (sigma tau : ℝ) :
    canonicalCrossRoleSourceCoefficientProfile sigma tau 0 = 0 := by
  rw [canonicalCrossRoleSourceCoefficientProfile_eq_injectedCutoff]
  have hzero : thetaKernelSourceCutoffProfile ((0 : ℕ) : ℝ) = 0 := by
    simpa using thetaKernelSourceCutoffProfile_zero
  rw [hzero, map_zero]

/-- First-refinement feasibility check: every positive-radius affine source
is genuinely nonzero. -/
theorem canonicalCrossRoleSourceCoefficientProfile_ne_zero_of_radius_pos
    (sigma tau : ℝ) {radius : ℕ} (hradius : 0 < radius) :
    canonicalCrossRoleSourceCoefficientProfile sigma tau radius ≠ 0 := by
  exact fusedCrossRoleThetaSourceProfile_ne_zero_of_radius_pos
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius) (by
      simpa [canonicalFusedHodgeThetaCutoffNat] using hradius)

/-- The genuine finite coefficient approximation to completed Duhamel memory. -/
def canonicalDuhamelCoefficientProfile
    {sigma tau : ℝ} (radius : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    ContinuousThetaCAPCoefficientHilbert :=
  canonicalFusedThetaDuhamelInteriorProfile radius hzero

/-- The completed coefficient target of the Duhamel sequence. -/
def canonicalCompletedDuhamelCoefficientTarget
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    ContinuousThetaCAPCoefficientHilbert :=
  completedThetaDuhamelMemoryProfile
    (centeredSpectralParameter sigma tau)
    physicalHierarchyLogStep
    (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)

/-- The existing analytical theorem is exactly strong convergence of the
genuine Duhamel coefficient profiles to their completed memory. -/
theorem canonicalDuhamelCoefficientProfile_tendsto
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun radius : ℕ => canonicalDuhamelCoefficientProfile radius hzero)
      atTop (nhds (canonicalCompletedDuhamelCoefficientTarget hzero)) := by
  exact thetaDuhamelNaturalInteriorProfile_tendsto
    (centeredSpectralParameter sigma tau)
    physicalHierarchyLogStep
    (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)

/-! ## Exact source-matching stop condition -/

/-- The coefficient discrepancy whose vanishing is necessary and sufficient
for the newly coherent affine source to have the requested Duhamel limit. -/
def canonicalSourceDuhamelCoefficientGap
    {sigma tau : ℝ} (radius : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    ContinuousThetaCAPCoefficientHilbert :=
  canonicalCrossRoleSourceCoefficientProfile sigma tau radius -
    canonicalDuhamelCoefficientProfile radius hzero

/-- Exact reduction of the proposed source convergence.  The forward and
reverse directions use only the already proved Duhamel convergence and
topological vector-space algebra. -/
theorem canonicalCrossRoleSourceCoefficientProfile_tendsto_iff_gap_tendsto_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
        (fun radius : ℕ =>
          canonicalCrossRoleSourceCoefficientProfile sigma tau radius)
        atTop (nhds (canonicalCompletedDuhamelCoefficientTarget hzero)) ↔
      Tendsto
        (fun radius : ℕ =>
          canonicalSourceDuhamelCoefficientGap radius hzero)
        atTop (nhds 0) := by
  have hduhamel := canonicalDuhamelCoefficientProfile_tendsto hzero
  constructor
  · intro hsource
    simpa [canonicalSourceDuhamelCoefficientGap] using hsource.sub hduhamel
  · intro hgap
    have hadd := hgap.add hduhamel
    convert hadd using 1
    · funext radius
      simp [canonicalSourceDuhamelCoefficientGap]
    · simp

/-! ## Continuous K6.1 transport -/

/-- Any proved affine-source coefficient limit transports through the
pre-existing bounded coherent synthesis. -/
theorem canonicalCrossRoleSourceCoefficientProfile_tendsto_coherentOccurrence
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0)
    (hsource : Tendsto
      (fun radius : ℕ =>
        canonicalCrossRoleSourceCoefficientProfile sigma tau radius)
      atTop (nhds (canonicalCompletedDuhamelCoefficientTarget hzero))) :
    Tendsto
      (fun radius : ℕ =>
        coherentSourceOccurrenceEmbedding
          (canonicalCrossRoleSourceCoefficientProfile sigma tau radius))
      atTop
      (nhds
        (coherentSourceOccurrenceEmbedding
          (canonicalCompletedDuhamelCoefficientTarget hzero))) := by
  exact
    ((coherentSourceOccurrenceEmbedding.continuous.tendsto
      (canonicalCompletedDuhamelCoefficientTarget hzero)).comp hsource)

/-- The genuine Duhamel convergence transports through the same synthesis
without any additional combinatorial estimate. -/
theorem canonicalDuhamelCoefficientProfile_tendsto_coherentOccurrence
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun radius : ℕ =>
        coherentSourceOccurrenceEmbedding
          (canonicalDuhamelCoefficientProfile radius hzero))
      atTop
      (nhds
        (coherentSourceOccurrenceEmbedding
          (canonicalCompletedDuhamelCoefficientTarget hzero))) := by
  exact
    ((coherentSourceOccurrenceEmbedding.continuous.tendsto
      (canonicalCompletedDuhamelCoefficientTarget hzero)).comp
        (canonicalDuhamelCoefficientProfile_tendsto hzero))

/-- A coefficient-gap proof also transports directly to a vanishing
occurrence gap. -/
theorem canonicalSourceDuhamelCoefficientGap_tendsto_coherentOccurrence_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0)
    (hgap : Tendsto
      (fun radius : ℕ => canonicalSourceDuhamelCoefficientGap radius hzero)
      atTop (nhds 0)) :
    Tendsto
      (fun radius : ℕ =>
        coherentSourceOccurrenceEmbedding
          (canonicalSourceDuhamelCoefficientGap radius hzero))
      atTop (nhds 0) := by
  have htransport :=
    ((coherentSourceOccurrenceEmbedding.continuous.tendsto 0).comp hgap)
  change Tendsto
    (coherentSourceOccurrenceEmbedding ∘
      fun radius : ℕ => canonicalSourceDuhamelCoefficientGap radius hzero)
    atTop (nhds 0)
  simpa only [ContinuousLinearMap.map_zero] using htransport

end

end NativeCanonicalEulerXiZeroCoefficientSpaceConvergence
end AnalyticEEP
end HatHull
end EEPRH
