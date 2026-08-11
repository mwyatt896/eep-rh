import EEPRH.AnalyticEEP.NativeContinuousThetaGraphDomain
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Visibility of the continuous theta mode

The division-free theta gauge of a state satisfying the inhomogeneous theta
transport law cannot vanish identically.  Indeed, a zero gauge would make the
state a constant multiple of the strictly positive theta kernel.  The
transport law would then force the even theta kernel to have zero derivative
everywhere, hence to be a nonzero integrable constant on the real line.  This
is impossible because Lebesgue measure of the real line is infinite.

This removes visible nondegeneracy from the list of assumptions needed by the
continuous theta/CAP pencil.  No zero, critical-line law, self-adjointness, or
RH-strength premise occurs in the proof.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaVisibility

open Complex MeasureTheory
open NativeHedenmalmThetaGaugeCandidate
open NativeCenteredThetaXiNormalization
open NativeCenteredThetaKernelRegularity
open NativeCenteredThetaModeDifferential
open NativeDivisionFreeThetaCAPPencil
open NativeBilateralThetaCAPSeam

noncomputable section

/-- Evenness forces the derivative of the logarithmic theta kernel to vanish
at the central scale. -/
theorem deriv_centeredThetaLogKernel_zero :
    deriv centeredThetaLogKernel 0 = 0 := by
  have hkernel :=
    (differentiableAt_centeredThetaLogKernel 0).hasDerivAt
  have hreflected :
      HasDerivAt (fun x : ℝ => centeredThetaLogKernel (-x))
        (-deriv centeredThetaLogKernel 0) 0 := by
    have hkernelNeg :
        HasDerivAt centeredThetaLogKernel
          (deriv centeredThetaLogKernel 0) (-(0 : ℝ)) := by
      simpa using hkernel
    simpa [Function.comp_def] using
      hkernelNeg.comp 0 (hasDerivAt_neg (0 : ℝ))
  have hreflected' :
      HasDerivAt centeredThetaLogKernel
        (-deriv centeredThetaLogKernel 0) 0 := by
    apply hreflected.congr_of_eventuallyEq
    filter_upwards with x
    exact (centeredThetaLogKernel_neg x).symm
  have hunique := hkernel.unique hreflected'
  linarith

/-- Complexification preserves the zero derivative at the central scale. -/
theorem deriv_centeredThetaKernelComplex_zero :
    deriv centeredThetaKernelComplex 0 = 0 := by
  have hreal :=
    (differentiableAt_centeredThetaLogKernel 0).hasDerivAt
  have hcomplex := hreal.ofReal_comp
  change deriv (fun y : ℝ => (centeredThetaLogKernel y : ℂ)) 0 = 0
  rw [hcomplex.deriv, deriv_centeredThetaLogKernel_zero]
  simp

/-- A zero division-free gauge makes the quotient by the positive theta
kernel locally constant. -/
theorem deriv_state_div_kernel_eq_zero_of_gauge_eq_zero
    (state : ℝ → ℂ)
    (hstate : Differentiable ℝ state)
    (hgauge : divisionFreeThetaGauge state = 0)
    (x : ℝ) :
    deriv (fun y => state y / centeredThetaKernelComplex y) x = 0 := by
  have hkernel :=
    (differentiable_centeredThetaKernelComplex x).hasDerivAt
  have hstateAt := (hstate x).hasDerivAt
  have hkernelNe : centeredThetaKernelComplex x ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (centeredThetaLogKernel_pos x).ne'
  have hwronskian :
      deriv state x * centeredThetaKernelComplex x -
          state x * deriv centeredThetaKernelComplex x = 0 := by
    have hgaugeAt := congrFun hgauge x
    have hfactor :
        (-Complex.I) *
            (deriv state x * centeredThetaKernelComplex x -
              state x * deriv centeredThetaKernelComplex x) = 0 := by
      calc
        (-Complex.I) *
            (deriv state x * centeredThetaKernelComplex x -
              state x * deriv centeredThetaKernelComplex x) =
            divisionFreeThetaGauge state x := by
              unfold divisionFreeThetaGauge multiplicativeMomentum
              ring
        _ = 0 := hgaugeAt
    exact (mul_eq_zero.mp hfactor).resolve_left (by norm_num)
  have hquotient := hstateAt.div hkernel hkernelNe
  change deriv (state / centeredThetaKernelComplex) x = 0
  rw [hquotient.deriv]
  simp [hwronskian]

/-- The quotient by the positive kernel is globally differentiable. -/
theorem differentiable_state_div_kernel
    (state : ℝ → ℂ)
    (hstate : Differentiable ℝ state) :
    Differentiable ℝ
      (fun x => state x / centeredThetaKernelComplex x) := by
  intro x
  exact
    (hstate x).div
      (differentiable_centeredThetaKernelComplex x)
      (Complex.ofReal_ne_zero.mpr
        (centeredThetaLogKernel_pos x).ne')

/-- Lebesgue measure on the real line is not finite. -/
theorem not_isFiniteMeasure_volume_real :
    ¬ IsFiniteMeasure (volume : Measure ℝ) := by
  intro hfinite
  have hlt : volume (Set.univ : Set ℝ) < ⊤ :=
    hfinite.measure_univ_lt_top
  rw [Real.volume_univ] at hlt
  exact (lt_self_iff_false ⊤).mp hlt

/-- Any globally differentiable solution of the primitive theta transport
law has nonzero division-free gauge. -/
theorem divisionFreeThetaGauge_ne_zero_of_transport
    (alpha : ℂ) (state : ℝ → ℂ)
    (hstate : ∀ x : ℝ,
      HasDerivAt state
        ((-Complex.I * alpha) * state x +
          centeredThetaKernelComplex x) x) :
    divisionFreeThetaGauge state ≠ 0 := by
  intro hgauge
  have hstateDiff : Differentiable ℝ state :=
    fun x => (hstate x).differentiableAt
  let ratio : ℝ → ℂ :=
    fun x => state x / centeredThetaKernelComplex x
  let constant : ℂ := ratio 0
  have hratioDiff : Differentiable ℝ ratio := by
    exact differentiable_state_div_kernel state hstateDiff
  have hratioDeriv : ∀ x : ℝ, deriv ratio x = 0 := by
    intro x
    exact deriv_state_div_kernel_eq_zero_of_gauge_eq_zero
      state hstateDiff hgauge x
  have hratioConstant : ∀ x : ℝ, ratio x = constant := by
    intro x
    exact is_const_of_deriv_eq_zero
      hratioDiff hratioDeriv x 0
  have hstateEq :
      state = fun x => constant * centeredThetaKernelComplex x := by
    funext x
    have hkernelNe : centeredThetaKernelComplex x ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (centeredThetaLogKernel_pos x).ne'
    exact (div_eq_iff hkernelNe).mp (hratioConstant x)
  have htransportIdentity : ∀ x : ℝ,
      constant * deriv centeredThetaKernelComplex x =
        (-Complex.I * alpha) *
            (constant * centeredThetaKernelComplex x) +
          centeredThetaKernelComplex x := by
    intro x
    have hkernel :=
      (differentiable_centeredThetaKernelComplex x).hasDerivAt
    have hconstantKernel := hkernel.const_mul constant
    have hstateDerivative := (hstate x).deriv
    rw [hstateEq, hconstantKernel.deriv] at hstateDerivative
    exact hstateDerivative
  have hcentral := htransportIdentity 0
  rw [deriv_centeredThetaKernelComplex_zero] at hcentral
  have hkernelZeroNe : centeredThetaKernelComplex 0 ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (centeredThetaLogKernel_pos 0).ne'
  have hcoefficient :
      (-Complex.I * alpha) * constant + 1 = 0 := by
    have hfactor :
        (((-Complex.I * alpha) * constant + 1) *
          centeredThetaKernelComplex 0) = 0 := by
      calc
        (((-Complex.I * alpha) * constant + 1) *
            centeredThetaKernelComplex 0) =
          (-Complex.I * alpha) *
              (constant * centeredThetaKernelComplex 0) +
            centeredThetaKernelComplex 0 := by ring
        _ = 0 := by simpa using hcentral.symm
    exact (mul_eq_zero.mp hfactor).resolve_right hkernelZeroNe
  have hconstantNe : constant ≠ 0 := by
    intro hzero
    rw [hzero] at hcoefficient
    norm_num at hcoefficient
  have hkernelDeriv : ∀ x : ℝ,
      deriv centeredThetaKernelComplex x = 0 := by
    intro x
    have hx := htransportIdentity x
    have hscaled :
        constant * deriv centeredThetaKernelComplex x = 0 := by
      calc
        constant * deriv centeredThetaKernelComplex x =
            (((-Complex.I * alpha) * constant + 1) *
              centeredThetaKernelComplex x) := by
                linear_combination hx
        _ = 0 := by rw [hcoefficient, zero_mul]
    exact (mul_eq_zero.mp hscaled).resolve_left hconstantNe
  have hkernelConstant : ∀ x : ℝ,
      centeredThetaKernelComplex x = centeredThetaKernelComplex 0 := by
    intro x
    exact is_const_of_deriv_eq_zero
      differentiable_centeredThetaKernelComplex
      hkernelDeriv x 0
  have hkernelIntegrable :
      Integrable centeredThetaKernelComplex := by
    change Integrable
      (fun x : ℝ => (centeredThetaLogKernel x : ℂ))
    simpa using
      (integrable_centeredThetaMellinDensity (0 : ℂ))
  have hconstantIntegrable :
      Integrable (fun _ : ℝ => centeredThetaKernelComplex 0) := by
    apply hkernelIntegrable.congr
    filter_upwards with x
    exact hkernelConstant x
  rcases (integrable_const_iff.mp hconstantIntegrable) with
      hkernelZero | hfinite
  · exact hkernelZeroNe hkernelZero
  · exact (not_isFiniteMeasure_volume_real hfinite).elim

/-- The concrete lower theta mode is visible to the division-free gauge. -/
theorem lowerMode_divisionFreeThetaGauge_ne_zero
    (alpha : ℂ) :
    divisionFreeThetaGauge (centeredThetaMode alpha) ≠ 0 :=
  divisionFreeThetaGauge_ne_zero_of_transport
    alpha (centeredThetaMode alpha)
      (hasDerivAt_centeredThetaMode alpha)

/-- The concrete upper theta mode is visible to the same gauge. -/
theorem upperMode_divisionFreeThetaGauge_ne_zero
    (alpha : ℂ) :
    divisionFreeThetaGauge (centeredThetaUpperMode alpha) ≠ 0 :=
  divisionFreeThetaGauge_ne_zero_of_transport
    alpha (centeredThetaUpperMode alpha)
      (hasDerivAt_centeredThetaUpperMode alpha)

end

end NativeContinuousThetaVisibility
end AnalyticEEP
end HatHull
end EEPRH
