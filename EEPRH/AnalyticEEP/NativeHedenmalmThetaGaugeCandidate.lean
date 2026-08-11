import EEPRH.AnalyticEEP.NativeCenteredThetaGaugePencil
import EEPRH.AnalyticEEP.NativeRenormalizedEulerThetaBridge
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A concrete centered theta-gauge candidate

This file records the explicit centered theta construction from Hedenmalm's
2026 spectral interpretation in the coordinates used by the EEP project.
Unlike the prime-log heat determinant, this construction is centered from the
start: its Mellin parameter is

`alpha = tau + I * (1 / 2 - sigma)`

and its kernel has Mellin transform `Xi(1 / 2 + I * alpha)`.

The definitions below are concrete:

* `centeredThetaKernel` is the differentiated Jacobi-theta kernel;
* `centeredThetaMellinTransform` is its bilateral log-scale Mellin transform;
* `multiplicativeMomentum` is `-I d/d(log t)`;
* `centeredThetaGauge` is the theta gauge `D + D phi`;
* `centeredThetaMode` is the canonical lower-boundary solution;
* `centeredThetaGaugePencilResidual` is the operator-pencil residual.

The remaining analytic and Hilbert-space laws are deliberately collected in
`CenteredThetaGaugeAnalyticLaws`.  In particular, positivity and symmetry of
the final CAP metric are not inserted into the definitions.

Reference: H. Hedenmalm, *Spectral interpretation of Riemann zeta zeros*,
arXiv:2606.17494 (2026).
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHedenmalmThetaGaugeCandidate

open Complex Filter MeasureTheory Set
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP

noncomputable section

/-! ## The exact centered coordinate -/

/-- Classical entire completion written in the centered spectral variable. -/
def centeredXiEEP (alpha : ℂ) : ℂ :=
  EEPRH.Hat.eepXi ((1 / 2 : ℂ) + Complex.I * alpha)

/-- Centering and uncentering recover the original `(sigma,tau)` coordinate. -/
theorem half_add_I_mul_centeredSpectralParameter
    (sigma tau : ℝ) :
    (1 / 2 : ℂ) + Complex.I *
        centeredSpectralParameter sigma tau =
      (sigma : ℂ) + Complex.I * tau := by
  apply Complex.ext <;>
    simp [centeredSpectralParameter]

/-- The centered entire response is exactly the existing EEP Xi response. -/
theorem centeredXiEEP_centeredSpectralParameter
    (sigma tau : ℝ) :
    centeredXiEEP
        (centeredSpectralParameter sigma tau) =
      EEPRH.Hat.eepXi
        ((sigma : ℂ) + Complex.I * tau) := by
  rw [centeredXiEEP,
    half_add_I_mul_centeredSpectralParameter]

/-! ## Hedenmalm's differentiated theta kernel -/

/-- One positive-index summand in the differentiated theta kernel. -/
def centeredThetaKernelTerm
    (index : ℕ)
    (scale : ℝ) : ℝ :=
  let n : ℝ := index + 1
  n ^ 2 *
    (2 * Real.pi * n ^ 2 - 3 * scale⁻¹ ^ 2) *
      Real.exp (-Real.pi * n ^ 2 * scale ^ 2)

/--
The explicit theta kernel

`pi t^(9/2) sum_{n>=1} n^2 (2 pi n^2 - 3 t^-2) exp(-pi n^2 t^2)`.

It is defined on all reals for totality; the spectral construction uses only
`0 < scale`.
-/
def centeredThetaKernel (scale : ℝ) : ℝ :=
  Real.pi * scale ^ (9 / 2 : ℝ) *
    ∑' index : ℕ, centeredThetaKernelTerm index scale

/-- The same kernel in logarithmic scale `x = log t`. -/
def centeredThetaLogKernel (x : ℝ) : ℝ :=
  centeredThetaKernel (Real.exp x)

/-- The bilateral log-scale Mellin/Fourier transform of the theta kernel. -/
def centeredThetaMellinTransform (alpha : ℂ) : ℂ :=
  ∫ x : ℝ,
    (centeredThetaLogKernel x : ℂ) *
      Complex.exp (Complex.I * alpha * x)

/--
The Xi-normalized centered transform.  Direct Gamma evaluation of the kernel
as written gives one half of the project's standard `eepXi` normalization;
the factor `2` is therefore explicit rather than hidden in an analytic law.
-/
def normalizedCenteredThetaMellinTransform (alpha : ℂ) : ℂ :=
  2 * centeredThetaMellinTransform alpha

/-! ## Gauge, mode, and pencil -/

/-- Logarithmic multiplicative momentum `-I d/dx`. -/
def multiplicativeMomentum
    (state : ℝ → ℂ) : ℝ → ℂ :=
  fun x => -Complex.I * deriv state x

/-- The real theta potential, embedded in the complex scalar carrier. -/
def centeredThetaGaugePotential (x : ℝ) : ℂ :=
  -(Real.log (centeredThetaLogKernel x) : ℂ)

/-- Hedenmalm's theta gauge `L_phi = D + D(phi)`. -/
def centeredThetaGauge
    (state : ℝ → ℂ) : ℝ → ℂ :=
  fun x =>
    multiplicativeMomentum state x +
      state x *
        multiplicativeMomentum centeredThetaGaugePotential x

/-- Lower-boundary primitive of the theta kernel. -/
def centeredThetaLowerPrimitive
    (alpha : ℂ)
    (x : ℝ) : ℂ :=
  ∫ y : ℝ in Iic x,
    Complex.exp (Complex.I * alpha * y) *
      centeredThetaLogKernel y

/-- Canonical centered theta mode. -/
def centeredThetaMode
    (alpha : ℂ) : ℝ → ℂ :=
  fun x =>
    Complex.exp (-Complex.I * alpha * x) *
      centeredThetaLowerPrimitive alpha x

/-- Residual of the centered theta-gauge operator pencil. -/
def centeredThetaGaugePencilResidual
    (alpha : ℂ)
    (state : ℝ → ℂ) : ℝ → ℂ :=
  fun x =>
    centeredThetaGauge
        (multiplicativeMomentum state) x +
      alpha * centeredThetaGauge state x

/-! ## The exact analytic laws still required by machine verification -/

/--
The analytic facts which turn the concrete formulas above into the centered
boundary-value spectral realization.  These fields are separated from the
definitions so an axiom audit cannot confuse construction with proof.
-/
structure CenteredThetaGaugeAnalyticLaws : Prop where
  kernel_positive :
    ∀ x : ℝ, 0 < centeredThetaLogKernel x
  mellin_identity :
    ∀ alpha : ℂ,
      normalizedCenteredThetaMellinTransform alpha =
        centeredXiEEP alpha
  pencil_equation :
    ∀ alpha x,
      centeredThetaGaugePencilResidual alpha
        (centeredThetaMode alpha) x = 0
  upper_boundary_iff :
    ∀ alpha : ℂ,
      Tendsto (centeredThetaMode alpha) atTop (nhds 0) ↔
        centeredXiEEP alpha = 0

/-- The analytic laws identify the boundary spectrum exactly with Xi zeros. -/
theorem CenteredThetaGaugeAnalyticLaws.boundarySpectrum_iff
    (laws : CenteredThetaGaugeAnalyticLaws)
    (alpha : ℂ) :
    Tendsto (centeredThetaMode alpha) atTop (nhds 0) ↔
      EEPRH.Hat.eepXi
        ((1 / 2 : ℂ) + Complex.I * alpha) = 0 := by
  exact laws.upper_boundary_iff alpha

end

end NativeHedenmalmThetaGaugeCandidate
end AnalyticEEP
end HatHull
end EEPRH
