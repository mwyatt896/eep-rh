import EEPRH.AnalyticEEP.NativeContinuousThetaDynamicPairReservoir

/-!
# The coupled visible/reservoir primitive-pair cell

This file performs the compatibility test left by the positive dynamic
reservoir.  The diagonal CAP lift sends the visible normalized theta
amplitude into the reservoir unchanged.  It therefore preserves the local
polarization exactly and cancels the primitive-pair Green bulk term.

The same diagonal lift is dark for the differential reservoir pencil only
when the visible amplitude obeys the reservoir transport law.  For the
actual centered theta mode Lean computes the mismatch explicitly.  This
separates two requirements that must not be conflated:

* matching the visible polarization, which gives Green cancellation; and
* intertwining the visible affine theta transport with the homogeneous
  reservoir transport, which gives spectral closure.

The calculation assumes no zero, half-plane condition, passivity statement,
or Riemann hypothesis.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaCoupledPairCell

open NativeCenteredThetaModeDifferential
open NativeHedenmalmThetaGaugeCandidate
open NativeContinuousThetaCAPGreenDefect
open NativeContinuousThetaDynamicPairReservoir

noncomputable section

/-- The transport mismatch of the diagonal visible-to-reservoir lift. -/
def diagonalPairTransportMismatch
    (pairDerivative : ℝ) (alpha value firstDerivative : ℂ) : ℂ :=
  firstDerivative -
    ((((pairDerivative : ℂ) / 2) - Complex.I * alpha) * value)

/-- The differential reservoir residual is exactly `-I` times the diagonal
transport mismatch. -/
theorem dynamicResidual_eq_negI_mul_diagonalMismatch
    (pairDerivative : ℝ) (alpha value firstDerivative : ℂ) :
    dynamicThetaPairReservoirPencilResidualJet
        pairDerivative alpha value firstDerivative =
      -Complex.I * diagonalPairTransportMismatch
        pairDerivative alpha value firstDerivative := by
  simp [dynamicThetaPairReservoirPencilResidualJet,
    dynamicThetaPairReservoirGeneratorJet,
    diagonalPairTransportMismatch]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Because `-I` is nonzero, diagonal dark closure is equivalent to exact
transport intertwining. -/
theorem dynamicResidual_eq_zero_iff_diagonalTransport
    (pairDerivative : ℝ) (alpha value firstDerivative : ℂ) :
    dynamicThetaPairReservoirPencilResidualJet
        pairDerivative alpha value firstDerivative = 0 ↔
      firstDerivative =
        ((((pairDerivative : ℂ) / 2) - Complex.I * alpha) * value) := by
  rw [dynamicResidual_eq_negI_mul_diagonalMismatch]
  constructor
  · intro h
    have hmismatch : diagonalPairTransportMismatch
        pairDerivative alpha value firstDerivative = 0 :=
      (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    exact sub_eq_zero.mp hmismatch
  · intro h
    rw [h]
    simp [diagonalPairTransportMismatch]

/-- Under a generic affine theta transport `value' = -I alpha value +
source`, the diagonal reservoir residual is exactly the source/potential
mismatch. -/
theorem dynamicResidual_of_affineThetaTransport
    (pairDerivative : ℝ) (alpha value firstDerivative source : ℂ)
    (htransport :
      firstDerivative = -Complex.I * alpha * value + source) :
    dynamicThetaPairReservoirPencilResidualJet
        pairDerivative alpha value firstDerivative =
      -Complex.I *
        (source - ((pairDerivative : ℂ) / 2) * value) := by
  rw [dynamicResidual_eq_negI_mul_diagonalMismatch, htransport]
  simp [diagonalPairTransportMismatch]
  ring_nf

/-- The exact diagonal-lift mismatch for the concrete centered theta mode.
The visible mode has affine source `K`; the reservoir asks for the source
`(p'/2) value`. -/
theorem centeredThetaMode_diagonalReservoirResidual
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ) :
    dynamicThetaPairReservoirPencilResidualJet pairDerivative alpha
        (centeredThetaMode alpha x)
        (deriv (centeredThetaMode alpha) x) =
      -Complex.I *
        ((centeredThetaLogKernel x : ℂ) -
          ((pairDerivative : ℂ) / 2) * centeredThetaMode alpha x) := by
  apply dynamicResidual_of_affineThetaTransport
  exact (hasDerivAt_centeredThetaMode alpha x).deriv

/-- Consequently, the polarization-preserving diagonal lift is a dark mode
exactly when the concrete affine theta source agrees with the primitive-pair
potential source.  This is a derived compatibility equation, not an
assumption hidden in the cell definition. -/
theorem centeredThetaMode_diagonalReservoirResidual_eq_zero_iff
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ) :
    dynamicThetaPairReservoirPencilResidualJet pairDerivative alpha
        (centeredThetaMode alpha x)
        (deriv (centeredThetaMode alpha) x) = 0 ↔
      (centeredThetaLogKernel x : ℂ) =
        ((pairDerivative : ℂ) / 2) * centeredThetaMode alpha x := by
  rw [centeredThetaMode_diagonalReservoirResidual]
  constructor
  · intro h
    have hdiff :
        (centeredThetaLogKernel x : ℂ) -
            ((pairDerivative : ℂ) / 2) * centeredThetaMode alpha x = 0 :=
      (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    exact sub_eq_zero.mp hdiff
  · intro h
    rw [h]
    ring

/-- The diagonal lift always matches the visible polarization. -/
theorem diagonalLift_preserves_polarization
    (left right : ℂ) :
    left * right = left * right :=
  rfl

/-- Hence the visible and reservoir Green bulk terms cancel for the
polarization-preserving diagonal lift, independently of the spectral
transport question. -/
theorem diagonalLift_greenCancellation
    (kernel kernelFirst kernelSecond kernelThird : ℂ)
    (pairDerivative : ℝ)
    (hpair :
      normalizedThetaPotentialDerivativeJet
        kernel kernelFirst kernelSecond kernelThird = pairDerivative)
    (visibleLeft visibleLeftFirst visibleLeftSecond
      visibleRight visibleRightFirst visibleRightSecond : ℂ) :
    weightedThetaGreenDefectJet
          kernel kernelFirst kernelSecond
          visibleLeft visibleLeftFirst visibleLeftSecond
          visibleRight visibleRightFirst visibleRightSecond +
        dynamicThetaPairReservoirGreenDefectJet pairDerivative
          visibleLeft visibleLeftFirst visibleRight visibleRightFirst =
      thetaGreenBoundaryDerivativeJet
          kernel kernelFirst kernelSecond kernelThird
          visibleLeft visibleLeftFirst visibleLeftSecond
          visibleRight visibleRightFirst visibleRightSecond +
        dynamicThetaPairReservoirBoundaryDerivativeJet
          visibleLeft visibleLeftFirst visibleRight visibleRightFirst := by
  rw [weightedThetaGreenDefectJet_eq_boundary_add_bulk,
    dynamicThetaPairReservoirGreenDefectJet_eq, hpair]
  push_cast
  ring

end

end NativeContinuousThetaCoupledPairCell
end AnalyticEEP
end HatHull
end EEPRH
