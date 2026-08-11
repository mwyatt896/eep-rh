import EEPRH.AnalyticEEP.NativeEulerCAPRoleScaleProgramBoundary
import EEPRH.AnalyticEEP.NativeEulerMellinScaleMemoryXiFactorization

/-!
# Execution of the full-vector endpoint-versus-Xi observability gate

The completed Hat/CAP construction already provides two independent
observations of the canonical Euler packet.

* `finiteCanonicalEulerXiSeam sigma tau n` is the scalar exterior seam.  It
  is proved equal to `nativeXiEEP sigma tau` at every finite analytic depth.
* `sourceAwareMarkedRelativeEndpointNorm phase base L` is the normalized
  norm of the two exposed *full multichannel* endpoint collars of the marked
  hierarchy packet.

The proposed non-circular closing theorem is a finite observability estimate

`endpoint L <= ‖XiSeam L‖ + epsilon L`,

where `epsilon` is nonnegative and tends to zero.  This file executes that
gate exactly.  It proves that, at a native Xi zero, existence of such an
estimate is equivalent to the already-isolated endpoint-admission property,
and hence (for a nonzero carrier) to centeredness.

No observability estimate is postulated or constructed here.  The theorem
therefore records the exact success criterion for a future primitive Green
identity while preventing the error term from hiding the critical-line
conclusion.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPEndpointXiObservabilityExecution

open Filter
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeEulerCAPRoleScaleProgramBoundary
open NativeEulerMellinScaleMemoryXiFactorization
open NativeProfileFaithfulHatThetaSourceAwareMarkedCayleyPackets
open NativeProfileFaithfulHatThetaSourceAwareMarkedSynthesis
open NativeProfileFaithfulHatThetaSourceAwareEndpointAdmission
open NativeRiemannReduction

noncomputable section

/-! ## The exact finite observability specification -/

/-- A finite endpoint-versus-Xi estimate with a genuine vanishing error.

The scalar Xi seam and full endpoint norm are both the already-constructed
objects.  Requiring `epsilon >= 0` prevents a signed error from cancelling a
positive endpoint norm. -/
def HasFinitePrimitiveEndpointXiObservabilityAt
    (sigma tau : ℝ) (base : SourceAwareLocalCarrier) : Prop :=
  ∃ epsilon : ℕ → ℝ,
    (∀ length, 0 ≤ epsilon length) ∧
      Tendsto epsilon atTop (nhds 0) ∧
      ∀ length,
        sourceAwareMarkedRelativeEndpointNorm
            (sourceAwareCayleyPhase
              (centeredSpectralParameter sigma tau))
            base length ≤
          ‖finiteCanonicalEulerXiSeam sigma tau length‖ +
            epsilon length

/-- The normalized endpoint norm is nonnegative at every finite length. -/
theorem sourceAwareMarkedRelativeEndpointNorm_nonneg
    (phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ) :
    0 ≤ sourceAwareMarkedRelativeEndpointNorm phase base length := by
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- At a native Xi zero, a finite observability estimate gives the completed
endpoint admission.  The scalar term is exactly zero at every depth, so the
nonnegative endpoint norm is squeezed by the independently supplied
vanishing error. -/
theorem endpointAdmission_of_finitePrimitiveXiObservability
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0)
    (base : SourceAwareLocalCarrier)
    (hobs : HasFinitePrimitiveEndpointXiObservabilityAt
      sigma tau base) :
    SourceAwareMarkedEndpointAdmission
      (sourceAwareCayleyPhase
        (centeredSpectralParameter sigma tau)) base := by
  rcases hobs with ⟨epsilon, hepsilonNonneg, hepsilon, hbound⟩
  unfold SourceAwareMarkedEndpointAdmission
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall fun length =>
      sourceAwareMarkedRelativeEndpointNorm_nonneg
        (sourceAwareCayleyPhase
          (centeredSpectralParameter sigma tau)) base length
  · exact Filter.Eventually.of_forall fun length => by
      have hseam : finiteCanonicalEulerXiSeam sigma tau length = 0 :=
        finiteCanonicalEulerXiSeam_eq_zero_of_nativeXiEEP_eq_zero
          hzero length
      simpa [hseam] using hbound length
  · exact hepsilon

/-- Conversely, endpoint admission supplies an admissible error function:
take the already-vanishing endpoint norm itself.  The Xi seam contributes a
nonnegative slack term. -/
theorem finitePrimitiveXiObservability_of_endpointAdmission
    (sigma tau : ℝ) (base : SourceAwareLocalCarrier)
    (hadmission : SourceAwareMarkedEndpointAdmission
      (sourceAwareCayleyPhase
        (centeredSpectralParameter sigma tau)) base) :
    HasFinitePrimitiveEndpointXiObservabilityAt sigma tau base := by
  let epsilon : ℕ → ℝ := fun length =>
    sourceAwareMarkedRelativeEndpointNorm
      (sourceAwareCayleyPhase
        (centeredSpectralParameter sigma tau)) base length
  refine ⟨epsilon, ?_, hadmission, ?_⟩
  · intro length
    exact sourceAwareMarkedRelativeEndpointNorm_nonneg
      (sourceAwareCayleyPhase
        (centeredSpectralParameter sigma tau)) base length
  · intro length
    dsimp [epsilon]
    exact le_add_of_nonneg_left
      (norm_nonneg (finiteCanonicalEulerXiSeam sigma tau length))

/-- Exact local audit.  At a Xi zero, the proposed finite observability
estimate is neither weaker nor stronger than endpoint admission. -/
theorem finitePrimitiveXiObservability_iff_endpointAdmission
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0)
    (base : SourceAwareLocalCarrier) :
    HasFinitePrimitiveEndpointXiObservabilityAt sigma tau base ↔
      SourceAwareMarkedEndpointAdmission
        (sourceAwareCayleyPhase
          (centeredSpectralParameter sigma tau)) base := by
  exact ⟨endpointAdmission_of_finitePrimitiveXiObservability hzero base,
    finitePrimitiveXiObservability_of_endpointAdmission sigma tau base⟩

/-- For a nonzero complete local carrier at a native Xi zero, the proposed
finite observability estimate is exactly centeredness.  This is the finite
non-circularity boundary requested by the endpoint plan. -/
theorem finitePrimitiveXiObservability_iff_centered
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0)
    (base : SourceAwareLocalCarrier) (hbase : base ≠ 0) :
    HasFinitePrimitiveEndpointXiObservabilityAt sigma tau base ↔
      sigma = (1 / 2 : ℝ) := by
  rw [finitePrimitiveXiObservability_iff_endpointAdmission hzero base]
  exact canonicalXiRoleScaleEndpointAt_iff_centered
    base hbase sigma tau

/-! ## Universal boundary -/

/-- Universal finite endpoint observability for canonical native Xi zeros.
An inhabitant must supply a nonzero full local carrier and a genuine
vanishing finite error at every zero. -/
def EveryNativeXiZeroHasFinitePrimitiveEndpointXiObservability : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      ∃ base : SourceAwareLocalCarrier,
        base ≠ 0 ∧
          HasFinitePrimitiveEndpointXiObservabilityAt sigma tau base

/-- Universal finite observability is exactly the previously isolated
authenticated role--scale endpoint closure. -/
theorem everyNativeXiZero_finiteObservability_iff_roleScaleClosure :
    EveryNativeXiZeroHasFinitePrimitiveEndpointXiObservability ↔
      EveryNativeXiZeroHasAuthenticatedRoleScaleClosure := by
  constructor
  · intro hobs sigma tau hzero
    rcases hobs sigma tau hzero with ⟨base, hbase, hfinite⟩
    exact ⟨base, hbase,
      endpointAdmission_of_finitePrimitiveXiObservability
        hzero base hfinite⟩
  · intro hclosure sigma tau hzero
    rcases hclosure sigma tau hzero with ⟨base, hbase, hadmission⟩
    exact ⟨base, hbase,
      finitePrimitiveXiObservability_of_endpointAdmission
        sigma tau base hadmission⟩

/-- The executed observability plan reaches the exact RH-strength boundary:
universal finite endpoint control is equivalent to the native critical-line
law.  This theorem adds no inhabitant of either proposition. -/
theorem everyNativeXiZero_finiteObservability_iff_criticalLine :
    EveryNativeXiZeroHasFinitePrimitiveEndpointXiObservability ↔
      NativeXiCriticalLineLaw := by
  rw [everyNativeXiZero_finiteObservability_iff_roleScaleClosure]
  exact everyNativeXiZero_authenticatedRoleScaleClosure_iff_criticalLine

/-- Conditional endpoint into Mathlib's exact Riemann-hypothesis statement.
The finite estimate remains an explicit input rather than a hidden axiom. -/
theorem riemannHypothesis_of_finitePrimitiveEndpointXiObservability
    (hobs : EveryNativeXiZeroHasFinitePrimitiveEndpointXiObservability) :
    RiemannHypothesis :=
  riemannHypothesis_of_authenticatedRoleScaleClosure
    (everyNativeXiZero_finiteObservability_iff_roleScaleClosure.mp hobs)

end

end NativeEulerCAPEndpointXiObservabilityExecution
end AnalyticEEP
end HatHull
end EEPRH
