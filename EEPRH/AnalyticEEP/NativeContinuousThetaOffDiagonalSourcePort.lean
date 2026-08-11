import EEPRH.AnalyticEEP.NativeContinuousThetaSymplecticSource
import EEPRH.AnalyticEEP.NativeContinuousThetaCoupledPairCell

/-!
# A positive off-diagonal theta-source port

The scalar reservoir has the correct Green coefficient, but its diagonal
lift does not obey the affine theta transport.  This file constructs the
minimal three-role source port with visible, source, and reservoir channels.

The reservoir row receives the correction

`-I (p'/2) visible + I source`.

The visible and source rows receive the Hilbert-adjoint return arrows.  The
resulting off-diagonal connection is exactly lossless in the positive direct
sum energy.  On the diagonal state `reservoir = visible`, its reservoir row
solves the pencil for every spectral parameter whenever the visible state
obeys the genuine affine theta transport.

The construction is coefficient-first: `p'` is supplied by the primitive
symplectic theta source.  No zero, centeredness, passivity, or RH assumption
occurs.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaOffDiagonalSourcePort

open NativeContinuousThetaCAPGreenDefect
open NativeContinuousThetaCoupledPairCell
open NativeContinuousThetaDynamicPairReservoir
open NativeContinuousThetaSymplecticSource

noncomputable section

/-- The three roles of the coupled source port. -/
structure CoupledThetaSourceState where
  visible : ℂ
  source : ℂ
  reservoir : ℂ

instance : Zero CoupledThetaSourceState where
  zero := ⟨0, 0, 0⟩

namespace CoupledThetaSourceState

@[ext]
theorem ext
    {left right : CoupledThetaSourceState}
    (hvisible : left.visible = right.visible)
    (hsource : left.source = right.source)
    (hreservoir : left.reservoir = right.reservoir) :
    left = right := by
  cases left
  cases right
  simp_all

/-- Positive direct-sum storage of the visible, source, and reservoir roles. -/
def energy (state : CoupledThetaSourceState) : ℝ :=
  ‖state.visible‖ ^ 2 + ‖state.source‖ ^ 2 + ‖state.reservoir‖ ^ 2

theorem energy_nonnegative (state : CoupledThetaSourceState) :
    0 ≤ state.energy := by
  unfold energy
  positivity

/-- Bilinear pairing in the convention where the left coordinates have
already been conjugated. -/
def pairedDot
    (left right : CoupledThetaSourceState) : ℂ :=
  left.visible * right.visible +
    left.source * right.source +
    left.reservoir * right.reservoir

/-- The diagonal embedding that identifies the reservoir polarization with
the visible polarization while retaining the independent theta source. -/
def diagonal (visible source : ℂ) : CoupledThetaSourceState where
  visible := visible
  source := source
  reservoir := visible

@[simp]
theorem diagonal_visible (visible source : ℂ) :
    (diagonal visible source).visible = visible := rfl

@[simp]
theorem diagonal_source (visible source : ℂ) :
    (diagonal visible source).source = source := rfl

@[simp]
theorem diagonal_reservoir (visible source : ℂ) :
    (diagonal visible source).reservoir = visible := rfl

end CoupledThetaSourceState

/-- The right action of the off-diagonal source connection.  The reservoir
receives the affine theta source and the primitive-pair correction; the
other two rows are their Hilbert-adjoint returns. -/
def thetaSourceConnectionRight
    (pairDerivative : ℝ)
    (state : CoupledThetaSourceState) : CoupledThetaSourceState where
  visible :=
    Complex.I * ((pairDerivative : ℂ) / 2) * state.reservoir
  source := -Complex.I * state.reservoir
  reservoir :=
    -Complex.I * ((pairDerivative : ℂ) / 2) * state.visible +
      Complex.I * state.source

/-- The action on already-conjugated left coordinates. -/
def thetaSourceConnectionLeft
    (pairDerivative : ℝ)
    (state : CoupledThetaSourceState) : CoupledThetaSourceState where
  visible :=
    -Complex.I * ((pairDerivative : ℂ) / 2) * state.reservoir
  source := Complex.I * state.reservoir
  reservoir :=
    Complex.I * ((pairDerivative : ℂ) / 2) * state.visible -
      Complex.I * state.source

/-- Green defect of the off-diagonal connection alone. -/
def thetaSourceConnectionGreenDefect
    (pairDerivative : ℝ)
    (left right : CoupledThetaSourceState) : ℂ :=
  CoupledThetaSourceState.pairedDot
      (thetaSourceConnectionLeft pairDerivative left) right -
    CoupledThetaSourceState.pairedDot left
      (thetaSourceConnectionRight pairDerivative right)

/-- The adjoint return arrows make the source connection exactly lossless in
the positive three-role storage. -/
theorem thetaSourceConnectionGreenDefect_eq_zero
    (pairDerivative : ℝ)
    (left right : CoupledThetaSourceState) :
    thetaSourceConnectionGreenDefect pairDerivative left right = 0 := by
  simp [thetaSourceConnectionGreenDefect,
    CoupledThetaSourceState.pairedDot,
    thetaSourceConnectionLeft, thetaSourceConnectionRight]
  ring

/-- Reservoir row of the coupled differential generator. -/
def coupledThetaReservoirGeneratorJet
    (pairDerivative : ℝ)
    (state firstDerivative : CoupledThetaSourceState) : ℂ :=
  dynamicThetaPairReservoirGeneratorJet pairDerivative
      state.reservoir firstDerivative.reservoir +
    (thetaSourceConnectionRight pairDerivative state).reservoir

/-- Reservoir-row residual of the coupled pencil. -/
def coupledThetaReservoirPencilResidualJet
    (pairDerivative : ℝ) (alpha : ℂ)
    (state firstDerivative : CoupledThetaSourceState) : ℂ :=
  coupledThetaReservoirGeneratorJet pairDerivative state firstDerivative +
    alpha * state.reservoir

/-- On a diagonal state, the off-diagonal source connection converts the
homogeneous reservoir equation into the genuine affine theta equation. -/
theorem coupledThetaReservoirPencilResidual_diagonal_eq
    (pairDerivative : ℝ)
    (alpha visible visibleFirst source sourceFirst : ℂ) :
    coupledThetaReservoirPencilResidualJet pairDerivative alpha
        (CoupledThetaSourceState.diagonal visible source)
        (CoupledThetaSourceState.diagonal visibleFirst sourceFirst) =
      -Complex.I *
        (visibleFirst - (-Complex.I * alpha * visible + source)) := by
  simp [coupledThetaReservoirPencilResidualJet,
    coupledThetaReservoirGeneratorJet,
    dynamicThetaPairReservoirGeneratorJet,
    thetaSourceConnectionRight,
    CoupledThetaSourceState.diagonal]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Therefore the reservoir row closes for every complex parameter whenever
the visible coordinate obeys the actual affine theta transport. -/
theorem coupledThetaReservoirPencilResidual_diagonal_eq_zero
    (pairDerivative : ℝ)
    (alpha visible visibleFirst source sourceFirst : ℂ)
    (htransport :
      visibleFirst = -Complex.I * alpha * visible + source) :
    coupledThetaReservoirPencilResidualJet pairDerivative alpha
        (CoupledThetaSourceState.diagonal visible source)
        (CoupledThetaSourceState.diagonal visibleFirst sourceFirst) = 0 := by
  rw [coupledThetaReservoirPencilResidual_diagonal_eq,
    htransport]
  ring

/-- The visible and reservoir Green bulks cancel on the diagonal coupled
state, while the new off-diagonal connection contributes zero additional
bulk.  This is the finite one-cell Green identity for the constructed port. -/
theorem diagonalCoupledPort_oneCellGreenIdentity
    (kernel kernelFirst kernelSecond kernelThird : ℂ)
    (pairDerivative : ℝ)
    (hpair :
      normalizedThetaPotentialDerivativeJet
        kernel kernelFirst kernelSecond kernelThird = pairDerivative)
    (left leftFirst leftSecond right rightFirst rightSecond
      leftSource rightSource : ℂ) :
    weightedThetaGreenDefectJet
          kernel kernelFirst kernelSecond
          left leftFirst leftSecond right rightFirst rightSecond +
        dynamicThetaPairReservoirGreenDefectJet pairDerivative
          left leftFirst right rightFirst +
        thetaSourceConnectionGreenDefect pairDerivative
          (CoupledThetaSourceState.diagonal left leftSource)
          (CoupledThetaSourceState.diagonal right rightSource) =
      thetaGreenBoundaryDerivativeJet
          kernel kernelFirst kernelSecond kernelThird
          left leftFirst leftSecond right rightFirst rightSecond +
        dynamicThetaPairReservoirBoundaryDerivativeJet
          left leftFirst right rightFirst := by
  rw [thetaSourceConnectionGreenDefect_eq_zero, add_zero]
  exact diagonalLift_greenCancellation
    kernel kernelFirst kernelSecond kernelThird pairDerivative hpair
    left leftFirst leftSecond right rightFirst rightSecond

/-! ## The explicit adjoint-return boundary -/

/-- The two return rows generated by the lossless connection on a diagonal
state.  These are the remaining equations a complete source-channel mode
must absorb. -/
def diagonalThetaSourceReturn
    (pairDerivative : ℝ) (visible source : ℂ) : ℂ × ℂ :=
  let action := thetaSourceConnectionRight pairDerivative
    (CoupledThetaSourceState.diagonal visible source)
  (action.visible, action.source)

@[simp]
theorem diagonalThetaSourceReturn_eq
    (pairDerivative : ℝ) (visible source : ℂ) :
    diagonalThetaSourceReturn pairDerivative visible source =
      (Complex.I * ((pairDerivative : ℂ) / 2) * visible,
        -Complex.I * visible) := by
  rfl

end

end NativeContinuousThetaOffDiagonalSourcePort
end AnalyticEEP
end HatHull
end EEPRH
