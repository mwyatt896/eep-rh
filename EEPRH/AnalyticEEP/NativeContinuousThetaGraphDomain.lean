import EEPRH.AnalyticEEP.NativeDivisionFreeThetaCAPPencil

/-!
# Parameter-independent graph domain for the continuous theta generator

This file packages the analytic domain needed by the continuous logarithmic
scale pencil.  Membership requires a state and its multiplicative momentum
to be differentiable.  The definition is independent of the spectral
parameter.  Every explicit lower and upper theta mode belongs to it for every
complex parameter because its momentum is an affine combination of the mode
and the fixed theta kernel.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaGraphDomain

open Complex
open NativeHedenmalmThetaGaugeCandidate
open NativeBilateralThetaCAPSeam
open NativeCenteredThetaKernelRegularity
open NativeCenteredThetaModeDifferential
open NativeDivisionFreeThetaCAPPencil

noncomputable section

/-- The parameter-independent graph-domain predicate for the unbounded
logarithmic momentum. -/
def InContinuousThetaGraphDomain (state : ℝ → ℂ) : Prop :=
  Differentiable ℝ state ∧
    Differentiable ℝ (multiplicativeMomentum state)

/-- Any global solution of the primitive theta transport law lies in the
continuous graph domain. -/
theorem inContinuousThetaGraphDomain_of_transport
    (alpha : ℂ) (state : ℝ → ℂ)
    (hstate : ∀ x : ℝ,
      HasDerivAt state
        ((-Complex.I * alpha) * state x +
          centeredThetaKernelComplex x) x) :
    InContinuousThetaGraphDomain state := by
  have hdiff : Differentiable ℝ state :=
    fun x => (hstate x).differentiableAt
  have hmomentum :
      multiplicativeMomentum state =
        fun y : ℝ =>
          -alpha * state y -
            Complex.I * centeredThetaKernelComplex y := by
    funext y
    unfold multiplicativeMomentum
    rw [(hstate y).deriv]
    ring_nf
    rw [Complex.I_sq]
    ring
  constructor
  · exact hdiff
  · rw [hmomentum]
    exact
      (hdiff.const_mul (-alpha)).sub
        (differentiable_centeredThetaKernelComplex.const_mul Complex.I)

/-- Every lower-boundary theta mode lies in the same graph domain. -/
theorem lowerMode_inContinuousThetaGraphDomain
    (alpha : ℂ) :
    InContinuousThetaGraphDomain
      (centeredThetaMode alpha) :=
  inContinuousThetaGraphDomain_of_transport
    alpha (centeredThetaMode alpha)
      (hasDerivAt_centeredThetaMode alpha)

/-- Every upper-boundary theta mode lies in the same graph domain. -/
theorem upperMode_inContinuousThetaGraphDomain
    (alpha : ℂ) :
    InContinuousThetaGraphDomain
      (centeredThetaUpperMode alpha) :=
  inContinuousThetaGraphDomain_of_transport
    alpha (centeredThetaUpperMode alpha)
      (hasDerivAt_centeredThetaUpperMode alpha)

/-- The bilateral CAP profile belongs channelwise to the common graph
domain, for every complex spectral parameter. -/
theorem bilateralThetaScaleState_inContinuousThetaGraphDomain
    (alpha : ℂ) (channel : Fin 2) :
    InContinuousThetaGraphDomain
      (fun x => bilateralThetaScaleState alpha x channel) := by
  fin_cases channel
  · exact lowerMode_inContinuousThetaGraphDomain alpha
  · exact upperMode_inContinuousThetaGraphDomain alpha

/-- The lower mode is never the zero function: its primitive differential
law has the strictly positive theta kernel as a source. -/
theorem centeredThetaMode_ne_zero (alpha : ℂ) :
    centeredThetaMode alpha ≠ 0 := by
  intro hzero
  have hderivative :=
    (hasDerivAt_centeredThetaMode alpha 0).deriv
  rw [hzero] at hderivative
  simp at hderivative
  have hkernelZero : centeredThetaLogKernel 0 = 0 := by
    exact_mod_cast hderivative.symm
  exact (centeredThetaLogKernel_pos 0).ne' hkernelZero

/-- The upper mode is likewise never the zero function. -/
theorem centeredThetaUpperMode_ne_zero (alpha : ℂ) :
    centeredThetaUpperMode alpha ≠ 0 := by
  intro hzero
  have hderivative :=
    (hasDerivAt_centeredThetaUpperMode alpha 0).deriv
  rw [hzero] at hderivative
  simp at hderivative
  have hkernelZero : centeredThetaLogKernel 0 = 0 := by
    exact_mod_cast hderivative.symm
  exact (centeredThetaLogKernel_pos 0).ne' hkernelZero

end

end NativeContinuousThetaGraphDomain
end AnalyticEEP
end HatHull
end EEPRH
