import EEPRH.AnalyticEEP.NativeCenteredThetaKernelRegularity
import EEPRH.AnalyticEEP.NativeEulerCAPAnalyticCompletion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differential law of the bilateral centered theta modes

This file proves the continuous logarithmic-scale transport equation for both
chiral theta completions.  The proof starts from the explicit improper
integrals, uses the already proved global integrability and continuity of the
centered theta density, and differentiates the lower and upper primitives by
the fundamental theorem of calculus.

For either boundary mode `u` the result is

`u' = -I * alpha * u + K`,

where `K` is the positive centered theta log-kernel.  Equivalently, for the
multiplicative momentum `D = -I d/dx`,

`D u + alpha * u = -I K`.

No zero, admission law, self-adjointness assumption, or critical-line
statement occurs in the construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCenteredThetaModeDifferential

open Complex Filter MeasureTheory Set
open NativeHedenmalmThetaGaugeCandidate
open NativeBilateralThetaCAPSeam
open NativeCenteredThetaXiNormalization
open NativeCenteredThetaKernelRegularity
open NativeEulerCAPAnalyticCompletion

noncomputable section

/-- The bilateral theta density is continuous in logarithmic scale. -/
theorem continuous_centeredThetaMellinIntegrand
    (alpha : ℂ) :
    Continuous (centeredThetaMellinIntegrand alpha) := by
  unfold centeredThetaMellinIntegrand
  exact
    ((Complex.continuous_ofReal.comp
      continuous_centeredThetaLogKernel).mul
        (Complex.continuous_exp.comp (by fun_prop)))

/-- The lower improper primitive differentiates to the theta density. -/
theorem hasDerivAt_centeredThetaLowerPrimitive
    (alpha : ℂ) (x : ℝ) :
    HasDerivAt (centeredThetaLowerPrimitive alpha)
      (centeredThetaMellinIntegrand alpha x) x := by
  let f : ℝ → ℂ := fun y =>
    Complex.exp (Complex.I * alpha * y) *
      centeredThetaLogKernel y
  have hInt : Integrable f := by
    have hbase : Integrable
        (centeredThetaMellinIntegrand alpha) := by
      exact centeredThetaMellinIntegrable_all alpha
    exact hbase.congr
      (Filter.Eventually.of_forall (fun y => by
        simp [f, centeredThetaMellinIntegrand]
        ring))
  have hcont : Continuous f := by
    dsimp [f]
    exact
      (Complex.continuous_exp.comp (by fun_prop)).mul
        (Complex.continuous_ofReal.comp
          continuous_centeredThetaLogKernel)
  have hFTC :
      HasDerivAt (fun u : ℝ => ∫ y in (0 : ℝ)..u, f y)
        (f x) x := by
    exact intervalIntegral.integral_hasDerivAt_right
      hInt.intervalIntegrable
      (hcont.stronglyMeasurable.stronglyMeasurableAtFilter)
      hcont.continuousAt
  have hformula : ∀ u : ℝ,
      ∫ y in Iic u, f y =
        (∫ y in Iic (0 : ℝ), f y) +
          ∫ y in (0 : ℝ)..u, f y := by
    intro u
    have hdiff := intervalIntegral.integral_Iic_sub_Iic
      (a := (0 : ℝ)) (b := u)
      hInt.integrableOn hInt.integrableOn
    simpa [add_comm] using (sub_eq_iff_eq_add.mp hdiff)
  have hsum :
      HasDerivAt
        (fun u : ℝ =>
          (∫ y in Iic (0 : ℝ), f y) +
            ∫ y in (0 : ℝ)..u, f y)
        (f x) x := by
    simpa using hFTC.const_add (∫ y in Iic (0 : ℝ), f y)
  have htarget :
      HasDerivAt (fun u : ℝ => ∫ y in Iic u, f y)
        (f x) x := by
    exact hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun u => hformula u))
  change HasDerivAt
    (fun u : ℝ => ∫ y in Iic u,
      Complex.exp (Complex.I * alpha * y) *
        centeredThetaLogKernel y)
    (centeredThetaMellinIntegrand alpha x) x
  convert htarget using 1
  simp [f, centeredThetaMellinIntegrand]
  ring

/-- The upper improper primitive differentiates to minus the density. -/
theorem hasDerivAt_centeredThetaUpperPrimitive
    (alpha : ℂ) (x : ℝ) :
    HasDerivAt (centeredThetaUpperPrimitive alpha)
      (-centeredThetaMellinIntegrand alpha x) x := by
  let f : ℝ → ℂ := centeredThetaMellinIntegrand alpha
  have hInt : Integrable f := by
    exact centeredThetaMellinIntegrable_all alpha
  have hcont : Continuous f := by
    dsimp [f]
    exact continuous_centeredThetaMellinIntegrand alpha
  have hFTC :
      HasDerivAt (fun u : ℝ => ∫ y in (0 : ℝ)..u, f y)
        (f x) x := by
    exact intervalIntegral.integral_hasDerivAt_right
      hInt.intervalIntegrable
      (hcont.stronglyMeasurable.stronglyMeasurableAtFilter)
      hcont.continuousAt
  have hformula : ∀ u : ℝ,
      ∫ y in Ioi u, f y =
        (∫ y in Ioi (0 : ℝ), f y) -
          ∫ y in (0 : ℝ)..u, f y := by
    intro u
    have hdiff := intervalIntegral.integral_Ioi_sub_Ioi'
      (a := (0 : ℝ)) (b := u)
      hInt.integrableOn hInt.integrableOn
    apply (eq_sub_iff_add_eq).2
    calc
      (∫ y in Ioi u, f y) + ∫ y in (0 : ℝ)..u, f y =
          (∫ y in (0 : ℝ)..u, f y) + ∫ y in Ioi u, f y :=
        add_comm _ _
      _ = ∫ y in Ioi (0 : ℝ), f y :=
        (sub_eq_iff_eq_add.mp hdiff).symm
  have hsum :
      HasDerivAt
        (fun u : ℝ =>
          (∫ y in Ioi (0 : ℝ), f y) -
            ∫ y in (0 : ℝ)..u, f y)
        (-f x) x := by
    simpa only [sub_eq_add_neg, Pi.neg_apply] using
      hFTC.neg.const_add (∫ y in Ioi (0 : ℝ), f y)
  have htarget :
      HasDerivAt (fun u : ℝ => ∫ y in Ioi u, f y)
        (-f x) x := by
    exact hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun u => hformula u))
  change HasDerivAt
    (fun u : ℝ => ∫ y in Ioi u,
      centeredThetaMellinIntegrand alpha y)
    (-centeredThetaMellinIntegrand alpha x) x
  simpa only [f] using htarget

/-- The free logarithmic phase attached to a centered spectral parameter. -/
def centeredThetaFreePhase (alpha : ℂ) (x : ℝ) : ℂ :=
  Complex.exp ((-Complex.I * alpha) * (x : ℂ))

/-- Exact derivative of the free logarithmic phase. -/
theorem hasDerivAt_centeredThetaFreePhase
    (alpha : ℂ) (x : ℝ) :
    HasDerivAt (centeredThetaFreePhase alpha)
      ((-Complex.I * alpha) * centeredThetaFreePhase alpha x) x := by
  have hinner :
      HasDerivAt
        (fun y : ℝ => (-Complex.I * alpha) * (y : ℂ))
        (-Complex.I * alpha) x := by
    simpa using
      ((hasDerivAt_id x).ofReal_comp.const_mul
        (-Complex.I * alpha))
  unfold centeredThetaFreePhase
  simpa only [mul_comm] using! hinner.cexp

/-- Exact differential equation for the lower-boundary theta mode. -/
theorem hasDerivAt_centeredThetaMode
    (alpha : ℂ) (x : ℝ) :
    HasDerivAt (centeredThetaMode alpha)
      ((-Complex.I * alpha) * centeredThetaMode alpha x +
        centeredThetaLogKernel x) x := by
  have hphase := hasDerivAt_centeredThetaFreePhase alpha x
  have hprimitive :=
    hasDerivAt_centeredThetaLowerPrimitive alpha x
  have hproduct := hphase.mul hprimitive
  have hcancel :
      centeredThetaFreePhase alpha x *
          Complex.exp (Complex.I * alpha * (x : ℂ)) = 1 := by
    unfold centeredThetaFreePhase
    rw [← Complex.exp_add]
    have hzero :
        (-Complex.I * alpha) * (x : ℂ) +
          Complex.I * alpha * (x : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  have hderiv :
      (-Complex.I * alpha * centeredThetaFreePhase alpha x) *
            centeredThetaLowerPrimitive alpha x +
          centeredThetaFreePhase alpha x *
            centeredThetaMellinIntegrand alpha x =
        (-Complex.I * alpha) *
            (centeredThetaFreePhase alpha x *
              centeredThetaLowerPrimitive alpha x) +
          centeredThetaLogKernel x := by
    have hkernel :
        centeredThetaFreePhase alpha x *
            centeredThetaMellinIntegrand alpha x =
          centeredThetaLogKernel x := by
      unfold centeredThetaMellinIntegrand
      calc
        centeredThetaFreePhase alpha x *
              ((centeredThetaLogKernel x : ℂ) *
                Complex.exp (Complex.I * alpha * (x : ℂ))) =
            (centeredThetaLogKernel x : ℂ) *
              (centeredThetaFreePhase alpha x *
                Complex.exp (Complex.I * alpha * (x : ℂ))) := by ring
        _ = centeredThetaLogKernel x := by rw [hcancel, mul_one]
    rw [hkernel]
    ring
  rw [hderiv] at hproduct
  simpa only [centeredThetaMode, centeredThetaFreePhase] using! hproduct

/-- Exact differential equation for the upper-boundary theta mode. -/
theorem hasDerivAt_centeredThetaUpperMode
    (alpha : ℂ) (x : ℝ) :
    HasDerivAt (centeredThetaUpperMode alpha)
      ((-Complex.I * alpha) * centeredThetaUpperMode alpha x +
        centeredThetaLogKernel x) x := by
  have hphase := hasDerivAt_centeredThetaFreePhase alpha x
  have hprimitive :=
    hasDerivAt_centeredThetaUpperPrimitive alpha x
  have hproduct := (hphase.mul hprimitive).neg
  have hcancel :
      centeredThetaFreePhase alpha x *
          Complex.exp (Complex.I * alpha * (x : ℂ)) = 1 := by
    unfold centeredThetaFreePhase
    rw [← Complex.exp_add]
    have hzero :
        (-Complex.I * alpha) * (x : ℂ) +
          Complex.I * alpha * (x : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  have hderiv :
      -((-Complex.I * alpha * centeredThetaFreePhase alpha x) *
            centeredThetaUpperPrimitive alpha x +
          centeredThetaFreePhase alpha x *
            (-centeredThetaMellinIntegrand alpha x)) =
        (-Complex.I * alpha) *
            (-(centeredThetaFreePhase alpha x *
              centeredThetaUpperPrimitive alpha x)) +
          centeredThetaLogKernel x := by
    have hkernel :
        centeredThetaFreePhase alpha x *
            centeredThetaMellinIntegrand alpha x =
          centeredThetaLogKernel x := by
      unfold centeredThetaMellinIntegrand
      calc
        centeredThetaFreePhase alpha x *
              ((centeredThetaLogKernel x : ℂ) *
                Complex.exp (Complex.I * alpha * (x : ℂ))) =
            (centeredThetaLogKernel x : ℂ) *
              (centeredThetaFreePhase alpha x *
                Complex.exp (Complex.I * alpha * (x : ℂ))) := by ring
        _ = centeredThetaLogKernel x := by rw [hcancel, mul_one]
    rw [mul_neg, hkernel]
    ring
  rw [hderiv] at hproduct
  have heq :
      centeredThetaUpperMode alpha =ᶠ[nhds x]
        (fun y : ℝ =>
          -(centeredThetaFreePhase alpha y *
            centeredThetaUpperPrimitive alpha y)) := by
    filter_upwards with y
    simp only [centeredThetaUpperMode, centeredThetaFreePhase]
    ring
  simpa only [centeredThetaUpperMode, centeredThetaFreePhase,
    neg_mul] using! hproduct.congr_of_eventuallyEq heq

/-- The momentum transport law of the lower mode. -/
theorem multiplicativeMomentum_centeredThetaMode
    (alpha : ℂ) (x : ℝ) :
    multiplicativeMomentum (centeredThetaMode alpha) x +
        alpha * centeredThetaMode alpha x =
      -Complex.I * centeredThetaLogKernel x := by
  unfold multiplicativeMomentum
  rw [(hasDerivAt_centeredThetaMode alpha x).deriv]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The momentum transport law of the upper mode. -/
theorem multiplicativeMomentum_centeredThetaUpperMode
    (alpha : ℂ) (x : ℝ) :
    multiplicativeMomentum (centeredThetaUpperMode alpha) x +
        alpha * centeredThetaUpperMode alpha x =
      -Complex.I * centeredThetaLogKernel x := by
  unfold multiplicativeMomentum
  rw [(hasDerivAt_centeredThetaUpperMode alpha x).deriv]
  ring_nf
  rw [Complex.I_sq]
  ring

end

end NativeCenteredThetaModeDifferential
end AnalyticEEP
end HatHull
end EEPRH
