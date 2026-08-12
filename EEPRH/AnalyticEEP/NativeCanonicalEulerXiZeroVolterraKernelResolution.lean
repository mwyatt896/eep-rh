import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroSourceMemoryPointwiseIdentity

/-!
# Xi-zero Volterra-kernel resolution gate

K6.20 reduces vanishing of the source--memory gap to the scalar equation

`I * K(x) = centeredThetaDuhamelScaleMemory alpha a x`.

This file tests the proposed universal positive-step resolution against the
actual analytic definitions.  The memory is already the exact finite
translation defect of the lower theta mode, so the proposed equation is
equivalent to an additional translation identity for that mode.  It is not
an incidence identity supplied by the Hat carrier.

More decisively, at spectral parameter zero the Duhamel memory is real at the
central coordinate, whereas `I * K(0)` has nonzero imaginary part.  Hence the
proposed pointwise equation is false for every scale step at that parameter,
including the positive physical Hat step.  In particular there can be no
theorem asserting it for all positive steps and all spectral parameters.

No Volterra identity, trace-class structure, closure certificate,
critical-line law, or RH conclusion is assumed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroVolterraKernelResolution

open Complex MeasureTheory Set intervalIntegral
open NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
open NativeCanonicalEulerThetaDuhamelScaleMemory
open NativeCenteredThetaKernelRegularity
open NativeCenteredThetaModeDifferential
open NativeDivisionFreeThetaCAPPencil
open NativeFiniteThetaMellinTranslationCovariance
open NativeHedenmalmThetaGaugeCandidate

noncomputable section

/-! ## Exact analytic normal form -/

/-- The desired source--memory equation is exactly an extra finite
translation identity for the already constructed lower theta mode. -/
theorem sourceMemoryPointwiseIdentity_iff_lowerModeTranslation
    (alpha : ℂ) (a : ℝ) :
    (∀ x : ℝ,
        Complex.I * centeredThetaKernelComplex x =
          centeredThetaDuhamelScaleMemory alpha a x) ↔
      (∀ x : ℝ,
        Complex.I * centeredThetaKernelComplex x =
          centeredThetaMode alpha (x - a) -
            centeredThetaLogMellinMultiplier alpha a *
              centeredThetaMode alpha x) := by
  constructor
  · intro hidentity x
    rw [centeredThetaMode_shift_sub_multiplier_eq_duhamel]
    exact hidentity x
  · intro htranslation x
    rw [← centeredThetaMode_shift_sub_multiplier_eq_duhamel]
    exact htranslation x

/-- At zero spectral parameter and the central coordinate, the Duhamel
memory is the negative integral of the real theta kernel. -/
theorem centeredThetaDuhamelScaleMemory_zero_parameter_central
    (a : ℝ) :
    centeredThetaDuhamelScaleMemory 0 a 0 =
      -(∫ t : ℝ in -a..0, (centeredThetaLogKernel t : ℂ)) := by
  simp [centeredThetaDuhamelScaleMemory, centeredThetaWeightedSource,
    centeredThetaForwardPhase, centeredThetaFreePhase]

/-! ## Universal positive-step obstruction -/

/-- For spectral parameter zero the proposed source--memory pointwise
identity is false at every scale step.  The obstruction is already visible
in the imaginary part at `x = 0`: the memory is real, while the source is a
nonzero purely imaginary number. -/
theorem sourceMemoryPointwiseIdentity_zero_parameter_false (a : ℝ) :
    ¬ ∀ x : ℝ,
      Complex.I * centeredThetaKernelComplex x =
        centeredThetaDuhamelScaleMemory 0 a x := by
  intro hidentity
  have hcentral :
      Complex.I * (centeredThetaLogKernel 0 : ℂ) =
        -(∫ t : ℝ in -a..0, (centeredThetaLogKernel t : ℂ)) := by
    simpa [centeredThetaKernelComplex,
      centeredThetaDuhamelScaleMemory_zero_parameter_central] using
      hidentity 0
  rw [intervalIntegral.integral_ofReal] at hcentral
  have him := congrArg Complex.im hcentral
  simp only [ofReal_im, neg_im] at him
  exact (centeredThetaLogKernel_pos 0).ne' (by simpa using him)

/-- Positivity of the scale step cannot repair the zero-parameter phase
obstruction. -/
theorem sourceMemoryPointwiseIdentity_zero_parameter_false_of_pos
    (a : ℝ) (_ha : 0 < a) :
    ¬ ∀ x : ℝ,
      Complex.I * centeredThetaKernelComplex x =
        centeredThetaDuhamelScaleMemory 0 a x :=
  sourceMemoryPointwiseIdentity_zero_parameter_false a

/-- In particular, the universal statement proposed for all positive steps
and all spectral parameters is false. -/
theorem not_forall_positiveStep_sourceMemoryPointwiseIdentity :
    ¬ ∀ (a : ℝ), 0 < a → ∀ (alpha : ℂ) (x : ℝ),
      Complex.I * centeredThetaKernelComplex x =
        centeredThetaDuhamelScaleMemory alpha a x := by
  intro hall
  exact sourceMemoryPointwiseIdentity_zero_parameter_false_of_pos
    1 zero_lt_one (hall 1 zero_lt_one 0)

/-- The actual positive physical Hat step does not make the equation a
parameter-independent structural identity. -/
theorem physicalStep_sourceMemoryPointwiseIdentity_zero_parameter_false :
    ¬ ∀ x : ℝ,
      Complex.I * centeredThetaKernelComplex x =
        centeredThetaDuhamelScaleMemory 0 physicalHierarchyLogStep x :=
  sourceMemoryPointwiseIdentity_zero_parameter_false_of_pos
    physicalHierarchyLogStep physicalHierarchyLogStep_pos

end
end NativeCanonicalEulerXiZeroVolterraKernelResolution
end AnalyticEEP
end HatHull
end EEPRH
