import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelMixedTraceFirewall

/-!
# Gate K6.5: the terminal source-aware boundary interface

K6.4 completes the positive Duhamel occurrence energy while retaining the
affine theta source on every fixed logarithmic window.  The critical-line
suffix, however, consumes the signed physical Fold/return Green boundary.
Those two quantities cannot be identified by simply discarding the source.

This file makes the distinction kernel-visible.

* `HasK65BareCompletedDuhamelBoundaryIdentification` is the tempting
  two-term shortcut equating the signed boundary with the completed Duhamel
  norm square.  It is equivalent to the older Duhamel physical Stokes
  closure and is therefore impossible in the presence of any native Xi
  zero by the compiled mixed-trace firewall.
* `HasK65SourceAwareMixedMetricBoundaryCompletion` is the honest terminal
  target.  It asks the already constructed finite, source-aware, positive
  mixed metric to converge to the physical Fold/return boundary.  From this
  single statement the forward hierarchy inequality, reflection, the native
  critical-line law, and Mathlib's `RiemannHypothesis` all follow.

No inhabitant of the source-aware completion target is asserted here.  In
particular, this module does not turn K6.4 positivity into a signed boundary
estimate without the missing mixed-trace convergence theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPCriticalLineK65

open Filter Topology
open NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64
open NativeCanonicalEulerColouredGreenSelectionBoundary
open NativeCanonicalEulerFusedHodgeDuhamelMixedTraceFirewall
open NativeCanonicalEulerFusedHodgeDuhamelPhysicalStokesReduction
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeRiemannReduction

noncomputable section

/-! ## The bare completed-bulk shortcut is not admissible -/

/-- K6.4's completed physical energy is definitionally the previously
constructed completed Duhamel bulk. -/
@[simp]
theorem canonicalK64CompletedPhysicalEnergy_eq_duhamelCompletedBulk
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    canonicalK64CompletedPhysicalEnergy hzero =
      canonicalFusedThetaDuhamelPositiveCompletedBulkEnergy hzero := by
  rfl

/-- The source-erasing shortcut proposed by a direct use of the completed
Duhamel norm.  This is named only so its exact logical status can be proved. -/
def HasK65BareCompletedDuhamelBoundaryIdentification : Prop :=
  ∀ (sigma tau : ℝ), ∀ hzero : nativeXiEEP sigma tau = 0,
    carrierPhysicalRoleScaleIncidenceGreenPairing
        (canonicalCarrier sigma tau) =
      canonicalK64CompletedPhysicalEnergy hzero

/-- Direct identification with the bare K6.4 bulk is exactly the already
audited two-term Duhamel closure. -/
theorem k65BareIdentification_iff_duhamelPhysicalStokesClosure :
    HasK65BareCompletedDuhamelBoundaryIdentification ↔
      HasCanonicalXiZeroDuhamelPhysicalStokesClosure := by
  constructor
  · intro hbare sigma tau hzero
    have htotal :=
      canonicalFusedThetaDuhamelPositiveBulk_add_endpoint_tendsto hzero
    have hconstant : Tendsto
        (fun _ : ℕ =>
          carrierPhysicalRoleScaleIncidenceGreenPairing
            (canonicalCarrier sigma tau))
        atTop
        (nhds
          (carrierPhysicalRoleScaleIncidenceGreenPairing
            (canonicalCarrier sigma tau))) :=
      tendsto_const_nhds
    have hdifference := hconstant.sub htotal
    have htarget :
        carrierPhysicalRoleScaleIncidenceGreenPairing
              (canonicalCarrier sigma tau) -
            canonicalFusedThetaDuhamelPositiveCompletedBulkEnergy hzero =
          0 := by
      rw [hbare sigma tau hzero,
        canonicalK64CompletedPhysicalEnergy_eq_duhamelCompletedBulk]
      ring
    rw [htarget] at hdifference
    simpa [canonicalFusedThetaDuhamelPhysicalStokesResidual] using
      hdifference
  · intro hclosure sigma tau hzero
    rw [canonicalK64CompletedPhysicalEnergy_eq_duhamelCompletedBulk]
    exact
      carrierPhysicalRoleScaleIncidenceGreenPairing_eq_completedBulk
        hclosure hzero

/-- At any native Xi zero, the bare-bulk shortcut is impossible.  It would
erase the retained affine source, contradicting the existing mixed-trace
firewall. -/
theorem not_k65BareCompletedDuhamelBoundaryIdentification_of_nativeXiZero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    ¬ HasK65BareCompletedDuhamelBoundaryIdentification := by
  intro hbare
  exact not_duhamelPhysicalStokesClosure_of_nativeXiZero hzero
    (k65BareIdentification_iff_duhamelPhysicalStokesClosure.mp hbare)

/-! ## The honest source-aware terminal target -/

/-- The finite positive mixed metric, with its affine source and cross-role
correlation retained, converges to the signed physical Fold/return boundary
at every native Xi zero.

This is the precise missing K6.5 theorem.  Unlike the refuted bare shortcut,
its approximants are the complete three-port source-aware energies from
K6.4. -/
def HasK65SourceAwareMixedMetricBoundaryCompletion : Prop :=
  ∀ (sigma tau : ℝ), ∀ hzero : nativeXiEEP sigma tau = 0,
    Tendsto
      (fun radius : ℕ =>
        canonicalK64MixedMetricPhysicalEnergy sigma tau radius)
      atTop
      (nhds
        (carrierPhysicalRoleScaleIncidenceGreenPairing
          (canonicalCarrier sigma tau)))

/-- A source-aware completion supplies nonnegativity of the actual physical
Fold/return boundary, because every finite mixed-metric approximant is a
norm square. -/
theorem carrierPhysicalRoleScaleIncidenceGreenPairing_nonnegative_of_k65
    (hcompletion : HasK65SourceAwareMixedMetricBoundaryCompletion)
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ carrierPhysicalRoleScaleIncidenceGreenPairing
      (canonicalCarrier sigma tau) := by
  apply ge_of_tendsto (hcompletion sigma tau hzero)
  exact Filter.Eventually.of_forall fun radius =>
    canonicalK64MixedMetricPhysicalEnergy_nonnegative sigma tau radius

/-- The completed source-aware boundary theorem inhabits the exact global
corrected-coloured-Green sign predicate. -/
theorem everyZero_colouredGreen_nonnegative_of_k65
    (hcompletion : HasK65SourceAwareMixedMetricBoundaryCompletion) :
    EveryNativeXiZeroHasNonnegativeCorrectedColouredGreen := by
  intro sigma tau hzero
  rw [←
    carrierPhysicalRoleScaleIncidenceGreenPairing_eq_colouredGreen_of_nativeXiEEP_eq_zero
      (canonicalCarrier sigma tau) hzero]
  exact
    carrierPhysicalRoleScaleIncidenceGreenPairing_nonnegative_of_k65
      hcompletion hzero

/-- Forward positivity plus exact native Xi reflection gives the complete
native critical-line law. -/
theorem nativeXiCriticalLineLaw_of_k65
    (hcompletion : HasK65SourceAwareMixedMetricBoundaryCompletion) :
    NativeXiCriticalLineLaw :=
  nativeXiCriticalLineLaw_of_everyZero_colouredGreen_nonnegative
    (everyZero_colouredGreen_nonnegative_of_k65 hcompletion)

/-- The fully checked terminal suffix.  Its one explicit premise is the
source-aware mixed-metric boundary completion which remains to be
constructed from primitive incidence. -/
theorem eep_riemannHypothesis_of_k65
    (hcompletion : HasK65SourceAwareMixedMetricBoundaryCompletion) :
    RiemannHypothesis :=
  riemannHypothesis_of_nativeXiCriticalLine
    (nativeXiCriticalLineLaw_of_k65 hcompletion)

end

end NativeCanonicalEulerCollaredAPCriticalLineK65
end AnalyticEEP
end HatHull
end EEPRH

