import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroCoefficientGapSqueeze
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaCutoffCompletion
import EEPRH.AnalyticEEP.NativeCanonicalEulerThetaDuhamelFiniteCutoff
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Xi-zero interval-integrated squeeze feasibility

The remaining K6.17 coefficient gap is analytical, but the cutoff radius is
not an oscillatory Fourier frequency.  This file computes the actual
pointwise almost-everywhere limit of its canonical representatives:

* the expanding source cutoff stabilizes to the fixed theta-kernel source;
* the expanding Duhamel interior stabilizes to the fixed one-step,
  interval-integrated Duhamel memory;
* their difference therefore stabilizes to a fixed residual function.

Using convergence in measure and subsequence uniqueness, a hypothetical
strong `L²` convergence of the coefficient gap to zero is shown to force
that fixed residual to vanish almost everywhere.  Continuity upgrades this
to an exact pointwise identity between the full source injection and the
interval-integrated memory.  That identity is the precise remaining
analytic gate; no Riemann--Lebesgue decay is available merely from increasing
the cutoff radius because the Mellin phase is fixed.

No Fourier theorem, new completion, source-matching premise, admission, or
critical-line conclusion is inserted.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroIntervalIntegratedSqueeze

open Filter MeasureTheory Set Topology
open NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeDuhamelSameCurrentOccurrence
open NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
open NativeCanonicalEulerThetaDuhamelEndpointCollars
open NativeCanonicalEulerThetaDuhamelEndpointCompletion
open NativeCanonicalEulerThetaDuhamelFiniteCutoff
open NativeCanonicalEulerThetaDuhamelScaleMemory
open NativeCanonicalEulerXiZeroCoefficientSpaceConvergence
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCrossRoleBoundaryPort
open NativeContinuousThetaThreeRoleAssembly
open NativeDivisionFreeThetaCAPPencil
open NativeFullScaleEulerThetaPencil
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeProfileFaithfulHatThetaCutoffCompletion

noncomputable section

/-! ## Explicit finite and limiting residuals -/

/-- The explicit function represented by the finite source--Duhamel
coefficient gap before quotienting by almost-everywhere equality. -/
def thetaSourceDuhamelResidualFunction
    (radius : ℕ) (alpha : ℂ) (a : ℝ) :
    ℝ → ContinuousThetaCAPCoefficientFiber :=
  fun x =>
    crossRoleSourceInjection
        (thetaKernelSourceCutoffFunction (radius : ℝ) x) -
      thetaDuhamelNaturalInteriorFunction radius alpha a x

/-- The fixed pointwise residual exposed when the two cutoff windows exhaust
the real line. -/
def thetaSourceDuhamelLimitResidualFunction
    (alpha : ℂ) (a : ℝ) :
    ℝ → ContinuousThetaCAPCoefficientFiber :=
  fun x =>
    crossRoleSourceInjection (thetaKernelSourceCoefficientFiber x) -
      thetaDuhamelEnergyFiber alpha a x

/-- Symmetric source cutoffs converge almost everywhere to the actual theta
source.  This uses the same native `AECover` as the existing closed-energy
cutoff completion. -/
theorem thetaKernelSourceCutoffFunction_nat_tendsto_ae :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto
        (fun radius : ℕ =>
          thetaKernelSourceCutoffFunction (radius : ℝ) x)
        atTop (nhds (thetaKernelSourceCoefficientFiber x)) := by
  simpa [thetaKernelSourceCutoffFunction, thetaNaturalCutoffSet] using
    (thetaNaturalCutoff_aecover.ae_tendsto_indicator
      thetaKernelSourceCoefficientFiber)

/-- The finite residual has a fixed almost-everywhere pointwise limit.  No
frequency parameter tends to infinity in this statement. -/
theorem thetaSourceDuhamelResidualFunction_tendsto_ae
    (alpha : ℂ) (a : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto
        (fun radius : ℕ =>
          thetaSourceDuhamelResidualFunction radius alpha a x)
        atTop
        (nhds (thetaSourceDuhamelLimitResidualFunction alpha a x)) := by
  filter_upwards [thetaKernelSourceCutoffFunction_nat_tendsto_ae,
    thetaDuhamelNaturalInteriorFunction_tendsto_ae alpha a] with
      x hsource hduhamel
  have hinjected :
      Tendsto
        (fun radius : ℕ =>
          crossRoleSourceInjectionCLM
            (thetaKernelSourceCutoffFunction (radius : ℝ) x))
        atTop
        (nhds
          (crossRoleSourceInjectionCLM
            (thetaKernelSourceCoefficientFiber x))) :=
    (crossRoleSourceInjectionCLM.continuous.tendsto
      (thetaKernelSourceCoefficientFiber x)).comp hsource
  simpa [thetaSourceDuhamelResidualFunction,
    thetaSourceDuhamelLimitResidualFunction,
    crossRoleSourceInjectionCLM] using hinjected.sub hduhamel

/-! ## Agreement with the bundled K6.17 coefficient gap -/

/-- The bundled K6.17 gap represents the explicit finite residual function
almost everywhere. -/
theorem canonicalSourceDuhamelCoefficientGap_ae_residualFunction
    {sigma tau : ℝ} (radius : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    canonicalSourceDuhamelCoefficientGap radius hzero =ᵐ[volume]
      thetaSourceDuhamelResidualFunction radius
        (centeredSpectralParameter sigma tau)
        physicalHierarchyLogStep := by
  rw [show canonicalSourceDuhamelCoefficientGap radius hzero =
      crossRoleSourceInjectionProfileCLM
          (thetaKernelSourceCutoffProfile (radius : ℝ)) -
        thetaDuhamelNaturalInteriorProfile radius
          (centeredSpectralParameter sigma tau)
          physicalHierarchyLogStep
          (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero) by
    rfl]
  filter_upwards [
    Lp.coeFn_sub
      (crossRoleSourceInjectionProfileCLM
        (thetaKernelSourceCutoffProfile (radius : ℝ)))
      (thetaDuhamelNaturalInteriorProfile radius
        (centeredSpectralParameter sigma tau)
        physicalHierarchyLogStep
        (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)),
    crossRoleSourceInjectionProfileCLM_ae
      (thetaKernelSourceCutoffProfile (radius : ℝ)),
    thetaKernelSourceCutoffProfile_ae (radius : ℝ),
    (memLp_two_thetaDuhamelNaturalInteriorFunction radius
      (centeredSpectralParameter sigma tau)
      physicalHierarchyLogStep
      (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)).coeFn_toLp]
      with x hsub hinject hsource hduhamel
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hinject, hsource]
  change _ - thetaDuhamelNaturalInteriorProfile radius
      (centeredSpectralParameter sigma tau)
      physicalHierarchyLogStep
      (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero) x = _
  rw [show thetaDuhamelNaturalInteriorProfile radius
      (centeredSpectralParameter sigma tau)
      physicalHierarchyLogStep
      (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero) x =
        thetaDuhamelNaturalInteriorFunction radius
          (centeredSpectralParameter sigma tau)
          physicalHierarchyLogStep x by
    simpa [thetaDuhamelNaturalInteriorProfile] using hduhamel]
  rfl

/-! ## The exact consequence of a hypothetical strong squeeze -/

/-- Strong `L²` vanishing of the coefficient gap forces the fixed limiting
source-minus-memory residual to vanish almost everywhere.  The proof passes
through convergence in measure, selects an almost-everywhere convergent
subsequence, and invokes uniqueness against the independently compiled
pointwise limit. -/
theorem thetaSourceDuhamelLimitResidualFunction_ae_eq_zero_of_gap_tendsto
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0)
    (hgap : Tendsto
      (fun radius : ℕ =>
        canonicalSourceDuhamelCoefficientGap radius hzero)
      atTop (nhds 0)) :
    thetaSourceDuhamelLimitResidualFunction
        (centeredSpectralParameter sigma tau)
        physicalHierarchyLogStep =ᵐ[volume]
      (0 : ℝ → ContinuousThetaCAPCoefficientFiber) := by
  have hmeasureLp := tendstoInMeasure_of_tendsto_Lp hgap
  have hmeasureResidual : TendstoInMeasure (volume : Measure ℝ)
      (fun radius : ℕ =>
        thetaSourceDuhamelResidualFunction radius
          (centeredSpectralParameter sigma tau)
          physicalHierarchyLogStep)
      atTop (0 : ℝ → ContinuousThetaCAPCoefficientFiber) := by
    exact TendstoInMeasure.congr
      (fun radius =>
        canonicalSourceDuhamelCoefficientGap_ae_residualFunction
          radius hzero)
      (Lp.coeFn_zero _ _ _)
      hmeasureLp
  obtain ⟨subsequence, hmono, hsubsequence⟩ :=
    hmeasureResidual.exists_seq_tendsto_ae
  filter_upwards [hsubsequence,
    thetaSourceDuhamelResidualFunction_tendsto_ae
      (centeredSpectralParameter sigma tau)
      physicalHierarchyLogStep] with x hzeroLimit hfixedLimit
  exact tendsto_nhds_unique
    (hfixedLimit.comp hmono.tendsto_atTop) hzeroLimit

/-- The fixed residual is continuous. -/
theorem continuous_thetaSourceDuhamelLimitResidualFunction
    (alpha : ℂ) (a : ℝ) :
    Continuous (thetaSourceDuhamelLimitResidualFunction alpha a) := by
  exact
    (crossRoleSourceInjectionCLM.continuous.comp
      continuous_thetaKernelSourceCoefficientFiber).sub
        (continuous_thetaDuhamelEnergyFiber alpha a) |>.congr (by
          intro x
          rfl)

/-- Hence a successful strong squeeze is not merely cancellation in an
integrated scalar read: it forces an exact pointwise equality between the
full source injection and the interval-integrated Duhamel memory. -/
theorem thetaSourceDuhamelLimitResidualFunction_eq_zero_of_gap_tendsto
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0)
    (hgap : Tendsto
      (fun radius : ℕ =>
        canonicalSourceDuhamelCoefficientGap radius hzero)
      atTop (nhds 0)) :
    thetaSourceDuhamelLimitResidualFunction
        (centeredSpectralParameter sigma tau)
        physicalHierarchyLogStep = 0 := by
  exact
    (Continuous.ae_eq_iff_eq (volume : Measure ℝ)
      (continuous_thetaSourceDuhamelLimitResidualFunction
        (centeredSpectralParameter sigma tau)
        physicalHierarchyLogStep)
      continuous_const).mp
        (thetaSourceDuhamelLimitResidualFunction_ae_eq_zero_of_gap_tendsto
          hzero hgap)

/-! ## Fixed-phase diagnostic -/

/-- The weighted source at the central logarithmic coordinate is nonzero for
every fixed spectral parameter. -/
theorem centeredThetaWeightedSource_zero_ne (alpha : ℂ) :
    centeredThetaWeightedSource alpha 0 ≠ 0 := by
  simpa [centeredThetaWeightedSource, centeredThetaForwardPhase,
    centeredThetaKernelComplex] using centeredThetaKernelComplex_zero_ne

/-- Repeating the same fixed Mellin phase while the cutoff radius grows does
not create Riemann--Lebesgue decay. -/
theorem fixedPhaseWeightedSource_not_tendsto_zero (alpha : ℂ) :
    ¬ Tendsto
      (fun _radius : ℕ => centeredThetaWeightedSource alpha 0)
      atTop (nhds 0) := by
  intro hzero
  have hconstant : Tendsto
      (fun _radius : ℕ => centeredThetaWeightedSource alpha 0)
      atTop (nhds (centeredThetaWeightedSource alpha 0)) :=
    tendsto_const_nhds
  exact (centeredThetaWeightedSource_zero_ne alpha)
    (tendsto_nhds_unique hconstant hzero)

end

end NativeCanonicalEulerXiZeroIntervalIntegratedSqueeze
end AnalyticEEP
end HatHull
end EEPRH
