import EEPRH.AnalyticEEP.NativeCenteredThetaModeDifferential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The division-free continuous theta/CAP pencil

The logarithmic theta kernel is strictly positive, so Hedenmalm's logarithmic
gauge can be written without division.  For a state `u`, put

`L_K u = K * D u - u * D K`,

where `D = -I d/dx`.  This is `K` times the usual logarithmic gauge and is
defined without taking a logarithm or dividing by the kernel.

The explicit lower and upper theta modes satisfy

`L_K (D u) + alpha * L_K u = 0`

at every logarithmic scale.  This file derives that identity from the
primitive integral formulas and elementary differentiation.  It does not
assume a zero, self-adjointness, passivity, or a critical-line law.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeDivisionFreeThetaCAPPencil

open Complex
open NativeHedenmalmThetaGaugeCandidate
open NativeBilateralThetaCAPSeam
open NativeCenteredThetaKernelRegularity
open NativeCenteredThetaModeDifferential
open NativeEulerCAPAnalyticCompletion
open NativeCenteredThetaXiNormalization

noncomputable section

/-- Complex-valued form of the positive logarithmic theta kernel. -/
def centeredThetaKernelComplex (x : ℝ) : ℂ :=
  centeredThetaLogKernel x

/-- The complex theta kernel is differentiable on the entire log-scale. -/
theorem differentiable_centeredThetaKernelComplex :
    Differentiable ℝ centeredThetaKernelComplex := by
  simpa [centeredThetaKernelComplex, Function.comp_def] using!
    Complex.ofRealCLM.differentiable.comp
      differentiable_centeredThetaLogKernel

/-- Exact derivative of the logarithmic theta potential. -/
theorem deriv_centeredThetaGaugePotential (x : ℝ) :
    deriv centeredThetaGaugePotential x =
      -(deriv centeredThetaLogKernel x /
        centeredThetaLogKernel x : ℂ) := by
  have hkernel :=
    (differentiableAt_centeredThetaLogKernel x).hasDerivAt
  have hlog :=
    hkernel.log (centeredThetaLogKernel_pos x).ne'
  have hpotential :
      HasDerivAt centeredThetaGaugePotential
        (-(deriv centeredThetaLogKernel x /
          centeredThetaLogKernel x : ℂ)) x := by
    simpa [centeredThetaGaugePotential, div_eq_mul_inv] using!
      (hlog.ofReal_comp).neg
  exact hpotential.deriv

/-- The division-free theta gauge `K D u - u D K`. -/
def divisionFreeThetaGauge
    (state : ℝ → ℂ) (x : ℝ) : ℂ :=
  centeredThetaKernelComplex x *
      multiplicativeMomentum state x -
    state x *
      multiplicativeMomentum centeredThetaKernelComplex x

/-- The division-free gauge is exactly the positive kernel times the
logarithmic Hedenmalm gauge. -/
theorem divisionFreeThetaGauge_eq_kernel_mul_gauge
    (state : ℝ → ℂ) (x : ℝ) :
    divisionFreeThetaGauge state x =
      centeredThetaKernelComplex x *
        centeredThetaGauge state x := by
  unfold divisionFreeThetaGauge centeredThetaGauge
    centeredThetaKernelComplex multiplicativeMomentum
  rw [deriv_centeredThetaGaugePotential]
  have hkernel :=
    (differentiableAt_centeredThetaLogKernel x).hasDerivAt
  have hkernelComplex := hkernel.ofReal_comp
  rw [hkernelComplex.deriv]
  have hpositive := centeredThetaLogKernel_pos x
  have hne : (centeredThetaLogKernel x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpositive.ne'
  field_simp [hne]
  ring

/-- Residual of the division-free centered pencil. -/
def divisionFreeThetaPencilResidual
    (alpha : ℂ) (state : ℝ → ℂ) (x : ℝ) : ℂ :=
  divisionFreeThetaGauge
      (multiplicativeMomentum state) x +
    alpha * divisionFreeThetaGauge state x

/-- Any differentiable state satisfying the primitive first-order theta
transport law satisfies the division-free second-order pencil. -/
theorem divisionFreeThetaPencilResidual_eq_zero_of_transport
    (alpha : ℂ) (state : ℝ → ℂ)
    (hstate : ∀ x : ℝ,
      HasDerivAt state
        ((-Complex.I * alpha) * state x +
          centeredThetaKernelComplex x) x)
    (x : ℝ) :
    divisionFreeThetaPencilResidual alpha state x = 0 := by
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
  have hkernel :=
    (differentiable_centeredThetaKernelComplex x).hasDerivAt
  have hstateAt := hstate x
  have htransportDerivative :
      HasDerivAt
        (fun y : ℝ =>
          -alpha * state y -
            Complex.I * centeredThetaKernelComplex y)
        (-alpha *
            ((-Complex.I * alpha) * state x +
              centeredThetaKernelComplex x) -
          Complex.I * deriv centeredThetaKernelComplex x) x := by
    simpa only [Pi.sub_apply] using!
      (hstateAt.const_mul (-alpha)).sub
        (hkernel.const_mul Complex.I)
  unfold divisionFreeThetaPencilResidual divisionFreeThetaGauge
  rw [hmomentum]
  unfold multiplicativeMomentum
  rw [htransportDerivative.deriv, hkernel.deriv]
  simp only
  ring_nf
  rw [Complex.I_sq]
  ring

/-- A zero division-free residual is equivalent to a zero residual for the
original logarithmic theta gauge because the theta kernel is everywhere
strictly positive. -/
theorem centeredThetaGaugePencilResidual_eq_zero_of_divisionFree
    (alpha : ℂ) (state : ℝ → ℂ) (x : ℝ)
    (hdivisionFree :
      divisionFreeThetaPencilResidual alpha state x = 0) :
    centeredThetaGaugePencilResidual alpha state x = 0 := by
  have hfactor :
      centeredThetaKernelComplex x *
          centeredThetaGaugePencilResidual alpha state x = 0 := by
    calc
      centeredThetaKernelComplex x *
          centeredThetaGaugePencilResidual alpha state x =
        divisionFreeThetaPencilResidual alpha state x := by
          unfold centeredThetaGaugePencilResidual
            divisionFreeThetaPencilResidual
          rw [divisionFreeThetaGauge_eq_kernel_mul_gauge,
            divisionFreeThetaGauge_eq_kernel_mul_gauge]
          ring
      _ = 0 := hdivisionFree
  have hne : centeredThetaKernelComplex x ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (centeredThetaLogKernel_pos x).ne'
  exact (mul_eq_zero.mp hfactor).resolve_left hne

/-- The explicit lower theta mode solves the division-free pencil. -/
theorem lowerMode_divisionFreeThetaPencil
    (alpha : ℂ) (x : ℝ) :
    divisionFreeThetaPencilResidual alpha
      (centeredThetaMode alpha) x = 0 := by
  exact divisionFreeThetaPencilResidual_eq_zero_of_transport
    alpha (centeredThetaMode alpha)
      (hasDerivAt_centeredThetaMode alpha) x

/-- The concrete lower mode therefore solves Hedenmalm's original
logarithmic gauge pencil, with no analytic-law premise. -/
theorem lowerMode_centeredThetaGaugePencil
    (alpha : ℂ) (x : ℝ) :
    centeredThetaGaugePencilResidual alpha
      (centeredThetaMode alpha) x = 0 := by
  exact centeredThetaGaugePencilResidual_eq_zero_of_divisionFree
    alpha (centeredThetaMode alpha) x
      (lowerMode_divisionFreeThetaPencil alpha x)

/-- The explicit upper theta mode solves the same division-free pencil. -/
theorem upperMode_divisionFreeThetaPencil
    (alpha : ℂ) (x : ℝ) :
    divisionFreeThetaPencilResidual alpha
      (centeredThetaUpperMode alpha) x = 0 := by
  exact divisionFreeThetaPencilResidual_eq_zero_of_transport
    alpha (centeredThetaUpperMode alpha)
      (hasDerivAt_centeredThetaUpperMode alpha) x

/-- The concrete upper mode solves the same original logarithmic gauge
pencil. -/
theorem upperMode_centeredThetaGaugePencil
    (alpha : ℂ) (x : ℝ) :
    centeredThetaGaugePencilResidual alpha
      (centeredThetaUpperMode alpha) x = 0 := by
  exact centeredThetaGaugePencilResidual_eq_zero_of_divisionFree
    alpha (centeredThetaUpperMode alpha) x
      (upperMode_divisionFreeThetaPencil alpha x)

/-- Apply the division-free gauge independently to both chiral channels. -/
def bilateralDivisionFreeThetaGauge
    (state : ℝ → Fin 2 → ℂ)
    (channel : Fin 2) (x : ℝ) : ℂ :=
  divisionFreeThetaGauge (fun y => state y channel) x

/-- Apply the division-free pencil independently to both channels. -/
def bilateralDivisionFreeThetaPencilResidual
    (alpha : ℂ)
    (state : ℝ → Fin 2 → ℂ)
    (channel : Fin 2) (x : ℝ) : ℂ :=
  divisionFreeThetaPencilResidual alpha
    (fun y => state y channel) x

/-- The complete lower/upper CAP state, written with scale first. -/
def bilateralThetaScaleState
    (alpha : ℂ) : ℝ → Fin 2 → ℂ :=
  fun x => bilateralThetaCAPState alpha x

/-- Both chiral channels solve one parameter-independent differential
operator pencil. -/
theorem bilateralThetaScaleState_pencil
    (alpha : ℂ) (channel : Fin 2) (x : ℝ) :
    bilateralDivisionFreeThetaPencilResidual alpha
      (bilateralThetaScaleState alpha) channel x = 0 := by
  fin_cases channel
  · exact lowerMode_divisionFreeThetaPencil alpha x
  · exact upperMode_divisionFreeThetaPencil alpha x

/-- At a centered Xi zero, the two pencil solutions glue into one nontrivial
CAP diagonal whenever their common local amplitude is nonzero. -/
theorem closed_bilateralThetaScaleState_pencil
    (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0)
    (x : ℝ) :
    (bilateralThetaScaleState alpha x 0 =
        bilateralThetaScaleState alpha x 1) ∧
      (∀ channel : Fin 2,
        bilateralDivisionFreeThetaPencilResidual alpha
          (bilateralThetaScaleState alpha) channel x = 0) := by
  constructor
  · exact
      (lowerMode_eq_upperMode_iff_mellin_eq_zero
        (centeredThetaMellinIntegrable_all alpha) x).2 (by
          have hmellin :
              normalizedCenteredThetaMellinTransform alpha =
                centeredXiEEP alpha :=
            normalizedCenteredThetaMellinTransform_eq_centeredXiEEP_apply alpha
          unfold normalizedCenteredThetaMellinTransform at hmellin
          have hnormalized :
              2 * centeredThetaMellinTransform alpha = 0 := by
            rw [hmellin, hzero]
          exact (mul_eq_zero.mp hnormalized).resolve_left (by norm_num))
  · intro channel
    exact bilateralThetaScaleState_pencil alpha channel x

end

end NativeDivisionFreeThetaCAPPencil
end AnalyticEEP
end HatHull
end EEPRH
