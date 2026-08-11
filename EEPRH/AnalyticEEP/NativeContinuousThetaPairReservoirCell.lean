import EEPRH.AnalyticEEP.NativeContinuousThetaPrimitiveAtoms

/-!
# The positive one-cell reservoir for a primitive theta pair

For a real primitive-pair coefficient `p = P'_{mu,nu}`, the scalar complex
Hilbert channel with positive storage `|q|^2` and skew generator

`G_res q = I (p/2) q`, `L_res q = q`

has the exact polarized Green defect

`-I p left right`.

This cancels one visible primitive-pair bulk term without changing the
visible generator.  The construction is coefficient-first: `p` is supplied
by the already-derived atom-pair jet, not by a spectral norm deficit.

The last section records the next acceptance gate.  The static one-cell
channel is positive and cancels the Green defect, but its homogeneous pencil
closes only at one coefficient-dependent spectral value.  Thus a reusable
reservoir needs an additional differential transport channel; the static
cell alone cannot be silently promoted to the final dark-mode lift.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaPairReservoirCell

open NativeContinuousThetaCAPGreenDefect
open NativeContinuousThetaPairPotential
open NativeContinuousThetaPrimitiveAtoms

noncomputable section

/-- Positive storage of one complex reservoir amplitude. -/
def thetaPairReservoirEnergy (state : ℂ) : ℝ :=
  ‖state‖ ^ 2

theorem thetaPairReservoirEnergy_nonneg (state : ℂ) :
    0 ≤ thetaPairReservoirEnergy state := by
  exact sq_nonneg _

/-- Gauge map of the static primitive-pair reservoir cell. -/
def thetaPairReservoirGaugeJet (state : ℂ) : ℂ :=
  state

/-- Skew generator of the static primitive-pair reservoir cell. -/
def thetaPairReservoirGeneratorJet
    (pairDerivative : ℝ) (state : ℂ) : ℂ :=
  Complex.I * ((pairDerivative : ℂ) / 2) * state

/-- Polarized Green defect of the reservoir cell.  `left` is the already
conjugated left variable, matching the convention in the visible jet file. -/
def thetaPairReservoirGreenDefectJet
    (pairDerivative : ℝ) (left right : ℂ) : ℂ :=
  (-Complex.I * ((pairDerivative : ℂ) / 2) * left) *
      thetaPairReservoirGaugeJet right -
    thetaPairReservoirGaugeJet left *
      thetaPairReservoirGeneratorJet pairDerivative right

/-- Exact one-cell cancellation coefficient in the positive scalar carrier. -/
theorem thetaPairReservoirGreenDefectJet_eq
    (pairDerivative : ℝ) (left right : ℂ) :
    thetaPairReservoirGreenDefectJet pairDerivative left right =
      -Complex.I * (pairDerivative : ℂ) * left * right := by
  simp [thetaPairReservoirGreenDefectJet,
    thetaPairReservoirGaugeJet,
    thetaPairReservoirGeneratorJet]
  ring

/-- Adding the reservoir cell to one visible pair-cell defect removes the
bulk coefficient exactly. -/
theorem visible_add_pairReservoir_eq_boundary
    (kernel kernelFirst kernelSecond kernelThird : ℂ)
    (pairDerivative : ℝ)
    (hpair :
      normalizedThetaPotentialDerivativeJet
        kernel kernelFirst kernelSecond kernelThird = pairDerivative)
    (left leftFirst leftSecond right rightFirst rightSecond : ℂ) :
    weightedThetaGreenDefectJet
        kernel kernelFirst kernelSecond
        left leftFirst leftSecond right rightFirst rightSecond +
        thetaPairReservoirGreenDefectJet pairDerivative left right =
      thetaGreenBoundaryDerivativeJet
        kernel kernelFirst kernelSecond kernelThird
        left leftFirst leftSecond right rightFirst rightSecond := by
  rw [weightedThetaGreenDefectJet_eq_boundary_add_bulk,
    thetaPairReservoirGreenDefectJet_eq, hpair]
  push_cast
  ring

/-! ## Static dark-mode acceptance boundary -/

/-- Residual of the static reservoir pencil. -/
def staticThetaPairReservoirPencilResidual
    (pairDerivative : ℝ) (alpha state : ℂ) : ℂ :=
  thetaPairReservoirGeneratorJet pairDerivative state +
    alpha * thetaPairReservoirGaugeJet state

/-- The static residual factors into its scalar spectral coefficient and
the state. -/
theorem staticThetaPairReservoirPencilResidual_eq
    (pairDerivative : ℝ) (alpha state : ℂ) :
    staticThetaPairReservoirPencilResidual pairDerivative alpha state =
      (Complex.I * ((pairDerivative : ℂ) / 2) + alpha) * state := by
  simp [staticThetaPairReservoirPencilResidual,
    thetaPairReservoirGeneratorJet,
    thetaPairReservoirGaugeJet]
  ring

/-- A nonzero static reservoir mode closes only at the single local spectral
value `alpha = -I p/2`.  This proves that the successful positive Green cell
still needs an independent differential transport to become a reusable dark
reservoir for arbitrary theta parameters. -/
theorem staticThetaPairReservoirPencilResidual_eq_zero_iff
    (pairDerivative : ℝ) (alpha state : ℂ)
    (hstate : state ≠ 0) :
    staticThetaPairReservoirPencilResidual pairDerivative alpha state = 0 ↔
      alpha = -Complex.I * ((pairDerivative : ℂ) / 2) := by
  rw [staticThetaPairReservoirPencilResidual_eq]
  rw [mul_eq_zero]
  simp only [hstate, or_false]
  constructor
  · intro h
    linear_combination h
  · intro h
    rw [h]
    ring

end

end NativeContinuousThetaPairReservoirCell
end AnalyticEEP
end HatHull
end EEPRH
