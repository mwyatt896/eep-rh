import EEPRH.AnalyticEEP.NativeContinuousThetaCAPGreenDefect

/-!
# Why a scalar potential correction does not finish the theta/CAP pencil

The raw normalized continuous theta pair has the exact Green defect

`boundary derivative + I * V' * left * right`.

This file performs the next acceptance test.  Add an arbitrary scalar
potential `C` to the gauged generator.  The bulk coefficient becomes
`V' + C'`, so the unique local cancellation is `C = -V` up to a constant.
But the same correction changes the already-proved theta-mode pencil by
`C * value`.  Consequently a scalar correction cannot both remove the bulk
Green defect and preserve all of the explicit theta modes unless the original
potential derivative already vanishes.

The conclusion is constructive rather than merely negative: a successful
completion must add a genuinely new CAP reservoir channel.  Its Green flux
must cancel `I * V' * left * right`, while its mode component cancels the
corresponding correction without changing the visible theta equation.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaCAPPotentialCorrectionBoundary

open Complex
open NativeContinuousThetaCAPGreenDefect

noncomputable section

/-- Add a scalar multiplication potential to the normalized generator. -/
def correctedNormalizedThetaGeneratorJet
    (kernel kernelFirst kernelSecond correction
      value firstDerivative secondDerivative : ℂ) : ℂ :=
  normalizedThetaGeneratorJet
      kernel kernelFirst kernelSecond
      value firstDerivative secondDerivative +
    correction * value

/-- Green defect of the scalar-corrected pair. -/
def correctedWeightedThetaGreenDefectJet
    (kernel kernelFirst kernelSecond correction : ℂ)
    (left leftFirst leftSecond right rightFirst rightSecond : ℂ) : ℂ :=
  correctedNormalizedThetaGeneratorJet
      kernel kernelFirst kernelSecond correction
      left leftFirst leftSecond * (-Complex.I * rightFirst) -
    (Complex.I * leftFirst) *
      correctedNormalizedThetaGeneratorJet
        kernel kernelFirst kernelSecond correction
        right rightFirst rightSecond

/-- Derivative of the corrected boundary form
`B - I * C * left * right`. -/
def correctedThetaGreenBoundaryDerivativeJet
    (kernel kernelFirst kernelSecond kernelThird
      correction correctionDerivative : ℂ)
    (left leftFirst leftSecond right rightFirst rightSecond : ℂ) : ℂ :=
  thetaGreenBoundaryDerivativeJet
      kernel kernelFirst kernelSecond kernelThird
      left leftFirst leftSecond right rightFirst rightSecond -
    Complex.I *
      (correctionDerivative * left * right +
        correction * leftFirst * right +
        correction * left * rightFirst)

/-- Exact corrected Green calculation. -/
theorem correctedWeightedThetaGreenDefectJet_eq_boundary_add_bulk
    (kernel kernelFirst kernelSecond kernelThird
      correction correctionDerivative : ℂ)
    (left leftFirst leftSecond right rightFirst rightSecond : ℂ) :
    correctedWeightedThetaGreenDefectJet
        kernel kernelFirst kernelSecond correction
        left leftFirst leftSecond right rightFirst rightSecond =
      correctedThetaGreenBoundaryDerivativeJet
          kernel kernelFirst kernelSecond kernelThird
          correction correctionDerivative
          left leftFirst leftSecond right rightFirst rightSecond +
        Complex.I *
          (normalizedThetaPotentialDerivativeJet
              kernel kernelFirst kernelSecond kernelThird +
            correctionDerivative) * left * right := by
  rw [show
      correctedWeightedThetaGreenDefectJet
          kernel kernelFirst kernelSecond correction
          left leftFirst leftSecond right rightFirst rightSecond =
        weightedThetaGreenDefectJet
            kernel kernelFirst kernelSecond
            left leftFirst leftSecond right rightFirst rightSecond -
          Complex.I * correction *
            (left * rightFirst + leftFirst * right) by
    simp [correctedWeightedThetaGreenDefectJet,
      correctedNormalizedThetaGeneratorJet,
      weightedThetaGreenDefectJet]
    ring]
  rw [weightedThetaGreenDefectJet_eq_boundary_add_bulk]
  simp [correctedThetaGreenBoundaryDerivativeJet]
  ring

/-- On unit test jets, pure-boundary Green symmetry is exactly the equation
`C' = -V'`. -/
theorem correctedUnitJet_pureBoundary_iff_derivatives_cancel
    (kernel kernelFirst kernelSecond kernelThird
      correction correctionDerivative : ℂ) :
    correctedWeightedThetaGreenDefectJet
        kernel kernelFirst kernelSecond correction
        1 0 0 1 0 0 =
      correctedThetaGreenBoundaryDerivativeJet
        kernel kernelFirst kernelSecond kernelThird
        correction correctionDerivative
        1 0 0 1 0 0 ↔
      normalizedThetaPotentialDerivativeJet
          kernel kernelFirst kernelSecond kernelThird +
        correctionDerivative = 0 := by
  constructor
  · intro h
    have hformula :=
      correctedWeightedThetaGreenDefectJet_eq_boundary_add_bulk
        kernel kernelFirst kernelSecond kernelThird
        correction correctionDerivative 1 0 0 1 0 0
    have hformula' :
        correctedWeightedThetaGreenDefectJet
            kernel kernelFirst kernelSecond correction
            1 0 0 1 0 0 =
          correctedThetaGreenBoundaryDerivativeJet
              kernel kernelFirst kernelSecond kernelThird
              correction correctionDerivative 1 0 0 1 0 0 +
            Complex.I *
              (normalizedThetaPotentialDerivativeJet
                  kernel kernelFirst kernelSecond kernelThird +
                correctionDerivative) := by
      simpa using hformula
    have hmul :
        Complex.I *
            (normalizedThetaPotentialDerivativeJet
                kernel kernelFirst kernelSecond kernelThird +
              correctionDerivative) = 0 := by
      have hcancel :
          correctedThetaGreenBoundaryDerivativeJet
                kernel kernelFirst kernelSecond kernelThird
                correction correctionDerivative 1 0 0 1 0 0 +
              Complex.I *
                (normalizedThetaPotentialDerivativeJet
                    kernel kernelFirst kernelSecond kernelThird +
                  correctionDerivative) =
            correctedThetaGreenBoundaryDerivativeJet
                kernel kernelFirst kernelSecond kernelThird
                correction correctionDerivative 1 0 0 1 0 0 := by
        calc
          _ = correctedWeightedThetaGreenDefectJet
                kernel kernelFirst kernelSecond correction
                1 0 0 1 0 0 := hformula'.symm
          _ = _ := h
      exact add_left_cancel
        (show
          correctedThetaGreenBoundaryDerivativeJet
                kernel kernelFirst kernelSecond kernelThird
                correction correctionDerivative 1 0 0 1 0 0 +
              Complex.I *
                (normalizedThetaPotentialDerivativeJet
                    kernel kernelFirst kernelSecond kernelThird +
                  correctionDerivative) =
            correctedThetaGreenBoundaryDerivativeJet
                kernel kernelFirst kernelSecond kernelThird
                correction correctionDerivative 1 0 0 1 0 0 + 0 by
          simpa using hcancel)
    exact (mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero
  · intro h
    rw [correctedWeightedThetaGreenDefectJet_eq_boundary_add_bulk,
      h]
    ring

/-- The normalized centered-pencil residual at one jet. -/
def normalizedThetaPencilResidualJet
    (kernel kernelFirst kernelSecond alpha
      value firstDerivative secondDerivative : ℂ) : ℂ :=
  normalizedThetaGeneratorJet
      kernel kernelFirst kernelSecond
      value firstDerivative secondDerivative +
    alpha * normalizedThetaGaugeJet kernel firstDerivative

/-- The residual after adding a scalar correction. -/
def correctedNormalizedThetaPencilResidualJet
    (kernel kernelFirst kernelSecond correction alpha
      value firstDerivative secondDerivative : ℂ) : ℂ :=
  correctedNormalizedThetaGeneratorJet
      kernel kernelFirst kernelSecond correction
      value firstDerivative secondDerivative +
    alpha * normalizedThetaGaugeJet kernel firstDerivative

/-- A scalar Green correction shifts the already-proved theta pencil by
exactly `correction * value`. -/
theorem correctedNormalizedThetaPencilResidualJet_eq_original_add
    (kernel kernelFirst kernelSecond correction alpha
      value firstDerivative secondDerivative : ℂ) :
    correctedNormalizedThetaPencilResidualJet
        kernel kernelFirst kernelSecond correction alpha
        value firstDerivative secondDerivative =
      normalizedThetaPencilResidualJet
          kernel kernelFirst kernelSecond alpha
          value firstDerivative secondDerivative +
        correction * value := by
  simp [correctedNormalizedThetaPencilResidualJet,
    normalizedThetaPencilResidualJet,
    correctedNormalizedThetaGeneratorJet]
  ring

/-- If the original jet solves the pencil, a scalar-corrected jet solves the
same pencil exactly when the correction annihilates its value. -/
theorem correctedPencil_zero_iff_correction_mul_value_zero
    (kernel kernelFirst kernelSecond correction alpha
      value firstDerivative secondDerivative : ℂ)
    (horiginal :
      normalizedThetaPencilResidualJet
        kernel kernelFirst kernelSecond alpha
        value firstDerivative secondDerivative = 0) :
    correctedNormalizedThetaPencilResidualJet
        kernel kernelFirst kernelSecond correction alpha
        value firstDerivative secondDerivative = 0 ↔
      correction * value = 0 := by
  rw [correctedNormalizedThetaPencilResidualJet_eq_original_add,
    horiginal, zero_add]

/-- In particular, preserving a nonzero mode forces the scalar correction to
vanish at that point. -/
theorem correction_eq_zero_of_preserves_nonzero_mode
    (kernel kernelFirst kernelSecond correction alpha
      value firstDerivative secondDerivative : ℂ)
    (horiginal :
      normalizedThetaPencilResidualJet
        kernel kernelFirst kernelSecond alpha
        value firstDerivative secondDerivative = 0)
    (hcorrected :
      correctedNormalizedThetaPencilResidualJet
        kernel kernelFirst kernelSecond correction alpha
        value firstDerivative secondDerivative = 0)
    (hvalue : value ≠ 0) :
    correction = 0 := by
  have hmul : correction * value = 0 :=
    (correctedPencil_zero_iff_correction_mul_value_zero
      kernel kernelFirst kernelSecond correction alpha
      value firstDerivative secondDerivative horiginal).mp hcorrected
  exact (mul_eq_zero.mp hmul).resolve_right hvalue

/-- A scalar correction that both preserves a nonzero mode and supplies a
pure-boundary Green identity can exist only where the raw potential is
stationary.  This is the exact reason the next construction must be an added
CAP channel rather than a multiplication correction on the visible channel. -/
theorem potential_stationary_of_scalar_correction_preserves_mode_and_green
    (kernel kernelFirst kernelSecond kernelThird
      correction correctionDerivative alpha
      value firstDerivative secondDerivative : ℂ)
    (horiginal :
      normalizedThetaPencilResidualJet
        kernel kernelFirst kernelSecond alpha
        value firstDerivative secondDerivative = 0)
    (hcorrected :
      correctedNormalizedThetaPencilResidualJet
        kernel kernelFirst kernelSecond correction alpha
        value firstDerivative secondDerivative = 0)
    (hvalue : value ≠ 0)
    (hcorrectionDerivativeZero : correctionDerivative = 0)
    (hgreen :
      correctedWeightedThetaGreenDefectJet
          kernel kernelFirst kernelSecond correction
          1 0 0 1 0 0 =
        correctedThetaGreenBoundaryDerivativeJet
          kernel kernelFirst kernelSecond kernelThird
          correction correctionDerivative
          1 0 0 1 0 0) :
    normalizedThetaPotentialDerivativeJet
      kernel kernelFirst kernelSecond kernelThird = 0 := by
  have _hcorrectionZero : correction = 0 :=
    correction_eq_zero_of_preserves_nonzero_mode
      kernel kernelFirst kernelSecond correction alpha
      value firstDerivative secondDerivative
      horiginal hcorrected hvalue
  have hsum :=
    (correctedUnitJet_pureBoundary_iff_derivatives_cancel
      kernel kernelFirst kernelSecond kernelThird
      correction correctionDerivative).mp hgreen
  rw [hcorrectionDerivativeZero, add_zero] at hsum
  exact hsum

end

end NativeContinuousThetaCAPPotentialCorrectionBoundary
end AnalyticEEP
end HatHull
end EEPRH
