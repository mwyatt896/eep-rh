import EEPRH.AnalyticEEP.NativeContinuousThetaOffDiagonalSourcePort
import EEPRH.AnalyticEEP.NativeDivisionFreeThetaCAPPencil

/-!
# Bilateral closure of the continuous theta-source CAP port

The positive off-diagonal source connection is an open port: its reservoir
row carries the affine theta equation, while its visible and source rows are
the adjoint return waves required by losslessness.  It would be incorrect to
force the theta source itself to be an eigenvector for every spectral
parameter.

The Hat/CAP carrier has two oppositely oriented boundary completions.  This
file places the lower and upper centered theta modes in those two copies.
Each copy solves the reservoir row for every complex parameter.  Their
adjoint return waves differ by a fixed linear image of the lower--upper
Mellin seam.  Consequently the complete bilateral port closes exactly when
that seam closes; in particular it closes at every centered Xi zero.

No centeredness, passivity, or Riemann-hypothesis premise is used to build
either open port.  The zero assumption occurs only in the final boundary
gluing theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaBilateralSourcePort

open NativeBilateralThetaCAPSeam
open NativeHedenmalmThetaGaugeCandidate
open NativeCenteredThetaXiNormalization
open NativeCenteredThetaKernelRegularity
open NativeEulerCAPAnalyticCompletion
open NativeCenteredThetaModeDifferential
open NativeDivisionFreeThetaCAPPencil
open NativeContinuousThetaOffDiagonalSourcePort

noncomputable section

/-- Lower-boundary three-role source state. -/
def lowerCoupledThetaSourceState
    (alpha : ℂ) (x : ℝ) : CoupledThetaSourceState :=
  CoupledThetaSourceState.diagonal
    (centeredThetaMode alpha x)
    (centeredThetaKernelComplex x)

/-- Upper-boundary three-role source state. -/
def upperCoupledThetaSourceState
    (alpha : ℂ) (x : ℝ) : CoupledThetaSourceState :=
  CoupledThetaSourceState.diagonal
    (centeredThetaUpperMode alpha x)
    (centeredThetaKernelComplex x)

/-- Jet of the lower-boundary source state. -/
def lowerCoupledThetaSourceStateFirst
    (alpha : ℂ) (x : ℝ) : CoupledThetaSourceState :=
  CoupledThetaSourceState.diagonal
    (deriv (centeredThetaMode alpha) x)
    (deriv centeredThetaKernelComplex x)

/-- Jet of the upper-boundary source state. -/
def upperCoupledThetaSourceStateFirst
    (alpha : ℂ) (x : ℝ) : CoupledThetaSourceState :=
  CoupledThetaSourceState.diagonal
    (deriv (centeredThetaUpperMode alpha) x)
    (deriv centeredThetaKernelComplex x)

/-- The lower open port solves its reservoir row for every complex spectral
parameter and every real primitive-pair derivative. -/
theorem lowerCoupledThetaSourceState_reservoir_pencil
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ) :
    coupledThetaReservoirPencilResidualJet pairDerivative alpha
      (lowerCoupledThetaSourceState alpha x)
      (lowerCoupledThetaSourceStateFirst alpha x) = 0 := by
  apply coupledThetaReservoirPencilResidual_diagonal_eq_zero
  simpa [centeredThetaKernelComplex] using
    (hasDerivAt_centeredThetaMode alpha x).deriv

/-- The upper open port solves the same reservoir row for every complex
spectral parameter. -/
theorem upperCoupledThetaSourceState_reservoir_pencil
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ) :
    coupledThetaReservoirPencilResidualJet pairDerivative alpha
      (upperCoupledThetaSourceState alpha x)
      (upperCoupledThetaSourceStateFirst alpha x) = 0 := by
  apply coupledThetaReservoirPencilResidual_diagonal_eq_zero
  simpa [centeredThetaKernelComplex] using
    (hasDerivAt_centeredThetaUpperMode alpha x).deriv

/-- Componentwise difference of the two oppositely oriented adjoint-return
ports. -/
def bilateralThetaSourceReturnSeam
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ) : ℂ × ℂ :=
  let lower := diagonalThetaSourceReturn pairDerivative
    (centeredThetaMode alpha x) (centeredThetaKernelComplex x)
  let upper := diagonalThetaSourceReturn pairDerivative
    (centeredThetaUpperMode alpha x) (centeredThetaKernelComplex x)
  (lower.1 - upper.1, lower.2 - upper.2)

/-- The return seam is exactly a fixed two-coordinate image of the native
lower--upper Mellin seam. -/
theorem bilateralThetaSourceReturnSeam_eq
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ) :
    bilateralThetaSourceReturnSeam pairDerivative alpha x =
      (Complex.I * ((pairDerivative : ℂ) / 2) *
          (centeredThetaMode alpha x - centeredThetaUpperMode alpha x),
        -Complex.I *
          (centeredThetaMode alpha x - centeredThetaUpperMode alpha x)) := by
  simp [bilateralThetaSourceReturnSeam,
    diagonalThetaSourceReturn_eq]
  constructor <;> ring

/-- Because the second return coordinate has nonzero coefficient `-I`, the
off-diagonal source port closes exactly when the two theta completions glue.
-/
theorem bilateralThetaSourceReturnSeam_eq_zero_iff
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ) :
    bilateralThetaSourceReturnSeam pairDerivative alpha x = 0 ↔
      centeredThetaMode alpha x = centeredThetaUpperMode alpha x := by
  rw [bilateralThetaSourceReturnSeam_eq]
  constructor
  · intro h
    have hsecond := congrArg Prod.snd h
    simp at hsecond
    exact sub_eq_zero.mp hsecond
  · intro h
    simp [h]

/-- The return seam is the same Mellin seam already carried by the native
bilateral Hat/CAP boundary. -/
theorem bilateralThetaSourceReturnSeam_eq_zero_iff_mellin
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ) :
    bilateralThetaSourceReturnSeam pairDerivative alpha x = 0 ↔
      centeredThetaMellinTransform alpha = 0 := by
  rw [bilateralThetaSourceReturnSeam_eq_zero_iff]
  exact lowerMode_eq_upperMode_iff_mellin_eq_zero
    (centeredThetaMellinIntegrable_all alpha) x

/-- At a centered Xi zero the two arbitrary-parameter open modes glue into
one closed, lossless bilateral source port. -/
theorem bilateralThetaSourceReturnSeam_eq_zero_of_centeredXi
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    bilateralThetaSourceReturnSeam pairDerivative alpha x = 0 := by
  rw [bilateralThetaSourceReturnSeam_eq_zero_iff_mellin]
  have hmellin :
      normalizedCenteredThetaMellinTransform alpha = centeredXiEEP alpha :=
    normalizedCenteredThetaMellinTransform_eq_centeredXiEEP_apply alpha
  unfold normalizedCenteredThetaMellinTransform at hmellin
  have hnormalized : 2 * centeredThetaMellinTransform alpha = 0 := by
    rw [hmellin, hzero]
  exact (mul_eq_zero.mp hnormalized).resolve_left (by norm_num)

/-- Bundled statement of what is now unconditional at a centered Xi zero:
both chiral open modes solve the true affine theta transport and their
lossless adjoint-return boundary closes. -/
theorem closedBilateralThetaSourcePort_of_centeredXi
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    coupledThetaReservoirPencilResidualJet pairDerivative alpha
        (lowerCoupledThetaSourceState alpha x)
        (lowerCoupledThetaSourceStateFirst alpha x) = 0 ∧
      coupledThetaReservoirPencilResidualJet pairDerivative alpha
        (upperCoupledThetaSourceState alpha x)
        (upperCoupledThetaSourceStateFirst alpha x) = 0 ∧
      bilateralThetaSourceReturnSeam pairDerivative alpha x = 0 := by
  exact ⟨
    lowerCoupledThetaSourceState_reservoir_pencil pairDerivative alpha x,
    upperCoupledThetaSourceState_reservoir_pencil pairDerivative alpha x,
    bilateralThetaSourceReturnSeam_eq_zero_of_centeredXi
      pairDerivative alpha x hzero⟩

end

end NativeContinuousThetaBilateralSourcePort
end AnalyticEEP
end HatHull
end EEPRH
