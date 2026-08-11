import EEPRH.AnalyticEEP.NativeCenteredThetaModeDifferential
import EEPRH.AnalyticEEP.NativeFiniteThetaMellinTranslationCovariance

/-!
# The canonical theta source memory across one logarithmic Hat step

The centered theta transport is affine:

`u' = -I * alpha * u + K`.

Consequently a finite logarithmic translation is not corrected by the
instantaneous source value `K(x)`.  It is corrected by the source accumulated
over the complete translated interval.  This file constructs that Duhamel
memory directly from the published theta kernel and proves that it is exactly
the finite translation defect of both bilateral theta modes.

The resulting coefficient-fibre identity is unconditional and
parameter-independent at the geometric level: the spectral parameter enters
only through the already constructed Mellin character.  No Xi zero,
admission, passivity, critical-line statement, or RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerThetaDuhamelScaleMemory

open Complex MeasureTheory Set intervalIntegral
open NativeBilateralThetaCAPSeam
open NativeCenteredThetaKernelRegularity
open NativeCenteredThetaModeDifferential
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaBilateralSourcePort
open NativeContinuousThetaOffDiagonalSourcePort
open NativeContinuousThetaSeamCompression
open NativeContinuousThetaXiZeroSourceCarrier
open NativeFiniteThetaMellinTranslationCovariance
open NativeHedenmalmThetaGaugeCandidate

noncomputable section

/-! ## Integrating-factor form of the two affine theta equations -/

/-- The forward Mellin phase used as the integrating factor. -/
def centeredThetaForwardPhase (alpha : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * alpha * (x : ℂ))

/-- The source after multiplication by the integrating factor. -/
def centeredThetaWeightedSource (alpha : ℂ) (x : ℝ) : ℂ :=
  centeredThetaForwardPhase alpha x * centeredThetaLogKernel x

theorem hasDerivAt_centeredThetaForwardPhase
    (alpha : ℂ) (x : ℝ) :
    HasDerivAt (centeredThetaForwardPhase alpha)
      ((Complex.I * alpha) * centeredThetaForwardPhase alpha x) x := by
  have hinner :
      HasDerivAt
        (fun y : ℝ => (Complex.I * alpha) * (y : ℂ))
        (Complex.I * alpha) x := by
    simpa using
      ((hasDerivAt_id x).ofReal_comp.const_mul (Complex.I * alpha))
  unfold centeredThetaForwardPhase
  simpa only [mul_comm] using! hinner.cexp

theorem continuous_centeredThetaWeightedSource (alpha : ℂ) :
    Continuous (centeredThetaWeightedSource alpha) := by
  unfold centeredThetaWeightedSource centeredThetaForwardPhase
  exact
    (Complex.continuous_exp.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp
        NativeCenteredThetaKernelRegularity.continuous_centeredThetaLogKernel)

/-- The lower theta mode becomes a primitive of the weighted source after
multiplication by the forward phase. -/
theorem hasDerivAt_centeredThetaLowerIntegratingFactor
    (alpha : ℂ) (x : ℝ) :
    HasDerivAt
      (centeredThetaForwardPhase alpha * centeredThetaMode alpha)
      (centeredThetaWeightedSource alpha x) x := by
  have hproduct :=
    (hasDerivAt_centeredThetaForwardPhase alpha x).mul
      (hasDerivAt_centeredThetaMode alpha x)
  have hderiv :
      (Complex.I * alpha * centeredThetaForwardPhase alpha x) *
            centeredThetaMode alpha x +
          centeredThetaForwardPhase alpha x *
            ((-Complex.I * alpha) * centeredThetaMode alpha x +
              centeredThetaLogKernel x) =
        centeredThetaWeightedSource alpha x := by
    change _ = centeredThetaForwardPhase alpha x *
      (centeredThetaLogKernel x : ℂ)
    ring
  rw [hderiv] at hproduct
  exact hproduct

/-- The upper theta mode has the same affine forcing and hence the same
integrating-factor derivative. -/
theorem hasDerivAt_centeredThetaUpperIntegratingFactor
    (alpha : ℂ) (x : ℝ) :
    HasDerivAt
      (centeredThetaForwardPhase alpha * centeredThetaUpperMode alpha)
      (centeredThetaWeightedSource alpha x) x := by
  have hproduct :=
    (hasDerivAt_centeredThetaForwardPhase alpha x).mul
      (hasDerivAt_centeredThetaUpperMode alpha x)
  have hderiv :
      (Complex.I * alpha * centeredThetaForwardPhase alpha x) *
            centeredThetaUpperMode alpha x +
          centeredThetaForwardPhase alpha x *
            ((-Complex.I * alpha) * centeredThetaUpperMode alpha x +
              centeredThetaLogKernel x) =
        centeredThetaWeightedSource alpha x := by
    change _ = centeredThetaForwardPhase alpha x *
      (centeredThetaLogKernel x : ℂ)
    ring
  rw [hderiv] at hproduct
  exact hproduct

/-! ## The exact finite source memory -/

/-- Source accumulated while translating through the logarithmic interval
from `x - a` to `x`, transported back to the initial endpoint. -/
def centeredThetaDuhamelScaleMemory
    (alpha : ℂ) (a x : ℝ) : ℂ :=
  -centeredThetaFreePhase alpha (x - a) *
    (∫ t : ℝ in (x - a)..x, centeredThetaWeightedSource alpha t)

theorem intervalIntegral_centeredThetaWeightedSource_lower
    (alpha : ℂ) (a x : ℝ) :
    (∫ t : ℝ in (x - a)..x, centeredThetaWeightedSource alpha t) =
      centeredThetaForwardPhase alpha x * centeredThetaMode alpha x -
        centeredThetaForwardPhase alpha (x - a) *
          centeredThetaMode alpha (x - a) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_centeredThetaLowerIntegratingFactor alpha t)
    ((continuous_centeredThetaWeightedSource alpha).intervalIntegrable
      (x - a) x)]
  simp only [Pi.mul_apply]

theorem intervalIntegral_centeredThetaWeightedSource_upper
    (alpha : ℂ) (a x : ℝ) :
    (∫ t : ℝ in (x - a)..x, centeredThetaWeightedSource alpha t) =
      centeredThetaForwardPhase alpha x * centeredThetaUpperMode alpha x -
        centeredThetaForwardPhase alpha (x - a) *
          centeredThetaUpperMode alpha (x - a) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_centeredThetaUpperIntegratingFactor alpha t)
    ((continuous_centeredThetaWeightedSource alpha).intervalIntegrable
      (x - a) x)]
  simp only [Pi.mul_apply]

theorem centeredThetaFreePhase_mul_forwardPhase
    (alpha : ℂ) (x : ℝ) :
    centeredThetaFreePhase alpha x * centeredThetaForwardPhase alpha x = 1 := by
  unfold centeredThetaFreePhase centeredThetaForwardPhase
  rw [← Complex.exp_add]
  convert Complex.exp_zero using 1 <;> ring

theorem centeredThetaFreePhase_mul_forwardPhase_shift
    (alpha : ℂ) (a x : ℝ) :
    centeredThetaFreePhase alpha (x - a) *
        centeredThetaForwardPhase alpha x =
      centeredThetaLogMellinMultiplier alpha a := by
  unfold centeredThetaFreePhase centeredThetaForwardPhase
    centeredThetaLogMellinMultiplier thetaLogMellinMultiplier
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Exact finite-shift equation for the lower theta mode. -/
theorem centeredThetaMode_shift_sub_multiplier_eq_duhamel
    (alpha : ℂ) (a x : ℝ) :
    centeredThetaMode alpha (x - a) -
        centeredThetaLogMellinMultiplier alpha a *
          centeredThetaMode alpha x =
      centeredThetaDuhamelScaleMemory alpha a x := by
  unfold centeredThetaDuhamelScaleMemory
  rw [intervalIntegral_centeredThetaWeightedSource_lower]
  have hsame := centeredThetaFreePhase_mul_forwardPhase alpha (x - a)
  have hshift := centeredThetaFreePhase_mul_forwardPhase_shift alpha a x
  calc
    centeredThetaMode alpha (x - a) -
          centeredThetaLogMellinMultiplier alpha a *
            centeredThetaMode alpha x =
        -(centeredThetaFreePhase alpha (x - a) *
            centeredThetaForwardPhase alpha x) *
              centeredThetaMode alpha x +
          (centeredThetaFreePhase alpha (x - a) *
            centeredThetaForwardPhase alpha (x - a)) *
              centeredThetaMode alpha (x - a) := by rw [hshift, hsame]; ring
    _ = -centeredThetaFreePhase alpha (x - a) *
          (centeredThetaForwardPhase alpha x * centeredThetaMode alpha x -
            centeredThetaForwardPhase alpha (x - a) *
              centeredThetaMode alpha (x - a)) := by ring

/-- Exact finite-shift equation for the upper theta mode.  The source memory
is identical because the two modes differ only by a homogeneous solution. -/
theorem centeredThetaUpperMode_shift_sub_multiplier_eq_duhamel
    (alpha : ℂ) (a x : ℝ) :
    centeredThetaUpperMode alpha (x - a) -
        centeredThetaLogMellinMultiplier alpha a *
          centeredThetaUpperMode alpha x =
      centeredThetaDuhamelScaleMemory alpha a x := by
  unfold centeredThetaDuhamelScaleMemory
  rw [intervalIntegral_centeredThetaWeightedSource_upper]
  have hsame := centeredThetaFreePhase_mul_forwardPhase alpha (x - a)
  have hshift := centeredThetaFreePhase_mul_forwardPhase_shift alpha a x
  calc
    centeredThetaUpperMode alpha (x - a) -
          centeredThetaLogMellinMultiplier alpha a *
            centeredThetaUpperMode alpha x =
        -(centeredThetaFreePhase alpha (x - a) *
            centeredThetaForwardPhase alpha x) *
              centeredThetaUpperMode alpha x +
          (centeredThetaFreePhase alpha (x - a) *
            centeredThetaForwardPhase alpha (x - a)) *
              centeredThetaUpperMode alpha (x - a) := by
                rw [hshift, hsame]
                ring
    _ = -centeredThetaFreePhase alpha (x - a) *
          (centeredThetaForwardPhase alpha x *
              centeredThetaUpperMode alpha x -
            centeredThetaForwardPhase alpha (x - a) *
              centeredThetaUpperMode alpha (x - a)) := by ring

/-! ## Full bilateral coefficient-fibre form -/

/-- Uncut source-erased bilateral theta current. -/
def bilateralThetaEnergyFunction
    (alpha : ℂ) (x : ℝ) : ContinuousThetaCAPCoefficientFiber :=
  eraseThetaSourceCoefficientFiber
    (bilateralThetaSourceCoefficientState alpha x)

/-- The complete finite translation defect before any cutoff is exactly one
closed CAP energy fibre carrying the accumulated Duhamel source memory.  Both
chiral channels, and both visible/reservoir energy roles, are retained. -/
theorem bilateralThetaEnergy_shift_sub_multiplier_eq_duhamel
    (alpha : ℂ) (a x : ℝ) :
    bilateralThetaEnergyFunction alpha (x - a) -
        centeredThetaLogMellinMultiplier alpha a •
          bilateralThetaEnergyFunction alpha x =
      NativeContinuousThetaXiZeroCanonicalCarrier.closedThetaEnergyCoefficientFiber
        (centeredThetaDuhamelScaleMemory alpha a x) := by
  apply PiLp.ext
  intro channel
  fin_cases channel <;>
    apply PiLp.ext <;>
    intro role <;>
    fin_cases role <;>
    simp [bilateralThetaEnergyFunction,
      eraseThetaSourceCoefficientFiber, eraseThetaSourceRoleFiber,
      bilateralThetaSourceCoefficientState,
      coupledThetaSourceStateRoleFiber,
      lowerCoupledThetaSourceState, upperCoupledThetaSourceState,
      CoupledThetaSourceState.diagonal,
      NativeContinuousThetaXiZeroCanonicalCarrier.closedThetaEnergyCoefficientFiber,
      NativeContinuousThetaXiZeroCanonicalCarrier.closedThetaEnergyRoleFiber,
      NativeContinuousThetaSeamCompression.closedCAPSeamEmbedding,
      centeredThetaMode_shift_sub_multiplier_eq_duhamel,
      centeredThetaUpperMode_shift_sub_multiplier_eq_duhamel]

end

end NativeCanonicalEulerThetaDuhamelScaleMemory
end AnalyticEEP
end HatHull
end EEPRH
