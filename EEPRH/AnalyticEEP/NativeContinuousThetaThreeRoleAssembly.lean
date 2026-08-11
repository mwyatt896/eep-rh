import EEPRH.AnalyticEEP.NativeContinuousThetaSeamCompression

/-!
# Exact three-role assembly test for the continuous theta port

The finite source connection and the closed CAP seam are now concrete.  This
file performs the next required test: apply the natural differential pencil
to all three positive roles (visible, arithmetic source, and reservoir), not
only to the reservoir row.

The calculation is exact.  On the diagonal theta state `(r,K,r)`, assuming
the genuine affine transport `r' = -I * alpha * r + K`, the reservoir row
closes.  The visible and source rows remain adjoint-return ports.  In
particular, at zero primitive-pair derivative the visible residual is
`-I * K`, which is nonzero at the central scale because the theta kernel is
strictly positive.

Thus bilateral Xi closure gives a closed *port relation*, but it does not
turn the natural three-role differential assembly into an ordinary vector
eigen-equation.  A valid final realization must either add a genuinely
dynamic source companion or use a self-adjoint boundary relation/quotient in
which these return rows are boundary data.  This is proved here rather than
hidden in an operator-completion field.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaThreeRoleAssembly

open NativeContinuousThetaOffDiagonalSourcePort
open NativeContinuousThetaDynamicPairReservoir
open NativeContinuousThetaBilateralSourcePort
open NativeContinuousThetaSeamCompression
open NativeDivisionFreeThetaCAPPencil
open NativeBilateralThetaCAPSeam
open NativeCenteredThetaModeDifferential
open NativeHedenmalmThetaGaugeCandidate
open NativeCenteredThetaKernelRegularity

noncomputable section

/-- The natural rolewise pencil residual.  The reservoir uses its authenticated
primitive-pair covariant derivative; visible and source use logarithmic
momentum and the adjoint-return rows of the same lossless connection. -/
def primitiveThreeRolePencilResidualJet
    (pairDerivative : ℝ) (alpha : ℂ)
    (state firstDerivative : CoupledThetaSourceState) :
    CoupledThetaSourceState where
  visible :=
    -Complex.I * firstDerivative.visible +
      (thetaSourceConnectionRight pairDerivative state).visible +
      alpha * state.visible
  source :=
    -Complex.I * firstDerivative.source +
      (thetaSourceConnectionRight pairDerivative state).source +
      alpha * state.source
  reservoir :=
    dynamicThetaPairReservoirGeneratorJet pairDerivative
        state.reservoir firstDerivative.reservoir +
      (thetaSourceConnectionRight pairDerivative state).reservoir +
      alpha * state.reservoir

/-- Exact full-vector calculation on the diagonal source port.  Only the
reservoir row is forced to vanish by affine theta transport. -/
theorem primitiveThreeRolePencilResidualJet_diagonal_of_transport
    (pairDerivative : ℝ)
    (alpha visible visibleFirst source sourceFirst : ℂ)
    (htransport :
      visibleFirst = -Complex.I * alpha * visible + source) :
    primitiveThreeRolePencilResidualJet pairDerivative alpha
        (CoupledThetaSourceState.diagonal visible source)
        (CoupledThetaSourceState.diagonal visibleFirst sourceFirst) =
      ⟨Complex.I * (((pairDerivative : ℂ) / 2) * visible - source),
        -Complex.I * sourceFirst - Complex.I * visible + alpha * source,
        0⟩ := by
  apply CoupledThetaSourceState.ext
  · simp [primitiveThreeRolePencilResidualJet,
      thetaSourceConnectionRight, CoupledThetaSourceState.diagonal,
      htransport]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [primitiveThreeRolePencilResidualJet,
      thetaSourceConnectionRight, CoupledThetaSourceState.diagonal]
    ring
  · simp [primitiveThreeRolePencilResidualJet,
      thetaSourceConnectionRight, CoupledThetaSourceState.diagonal,
      dynamicThetaPairReservoirGeneratorJet, htransport]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- The lower theta port therefore closes its reservoir row, while its two
adjoint-return rows are displayed explicitly. -/
theorem lowerPrimitiveThreeRolePencilResidual
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ) :
    primitiveThreeRolePencilResidualJet pairDerivative alpha
        (lowerCoupledThetaSourceState alpha x)
        (lowerCoupledThetaSourceStateFirst alpha x) =
      ⟨Complex.I * (((pairDerivative : ℂ) / 2) *
          centeredThetaMode alpha x - centeredThetaKernelComplex x),
        -Complex.I * deriv centeredThetaKernelComplex x -
          Complex.I * centeredThetaMode alpha x +
          alpha * centeredThetaKernelComplex x,
        0⟩ := by
  apply primitiveThreeRolePencilResidualJet_diagonal_of_transport
  simpa [centeredThetaKernelComplex] using
    (hasDerivAt_centeredThetaMode alpha x).deriv

/-- The upper theta port has the same exact residual formula with its upper
completion in the visible slots. -/
theorem upperPrimitiveThreeRolePencilResidual
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ) :
    primitiveThreeRolePencilResidualJet pairDerivative alpha
        (upperCoupledThetaSourceState alpha x)
        (upperCoupledThetaSourceStateFirst alpha x) =
      ⟨Complex.I * (((pairDerivative : ℂ) / 2) *
          centeredThetaUpperMode alpha x - centeredThetaKernelComplex x),
        -Complex.I * deriv centeredThetaKernelComplex x -
          Complex.I * centeredThetaUpperMode alpha x +
          alpha * centeredThetaKernelComplex x,
        0⟩ := by
  apply primitiveThreeRolePencilResidualJet_diagonal_of_transport
  simpa [centeredThetaKernelComplex] using
    (hasDerivAt_centeredThetaUpperMode alpha x).deriv

/-- At a centered Xi zero, the lower and upper full residuals agree.  This
is the rigorous generalized closed-port statement: opposite boundary copies
have zero residual *difference*. -/
theorem lower_eq_upper_primitiveResidual_of_centeredXi
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    primitiveThreeRolePencilResidualJet pairDerivative alpha
        (lowerCoupledThetaSourceState alpha x)
        (lowerCoupledThetaSourceStateFirst alpha x) =
      primitiveThreeRolePencilResidualJet pairDerivative alpha
        (upperCoupledThetaSourceState alpha x)
        (upperCoupledThetaSourceStateFirst alpha x) := by
  have hseam : bilateralThetaSourceReturnSeam 0 alpha x = 0 :=
    bilateralThetaSourceReturnSeam_eq_zero_of_centeredXi
      0 alpha x hzero
  have hglue :
      centeredThetaMode alpha x = centeredThetaUpperMode alpha x :=
    (bilateralThetaSourceReturnSeam_eq_zero_iff 0 alpha x).mp hseam
  rw [lowerPrimitiveThreeRolePencilResidual,
    upperPrimitiveThreeRolePencilResidual, hglue]

/-- The theta kernel is nonzero at the central logarithmic scale. -/
theorem centeredThetaKernelComplex_zero_ne :
    centeredThetaKernelComplex 0 ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr
    (centeredThetaLogKernel_pos 0).ne'

/-- The natural full three-role residual is not an ordinary eigen-equation,
even after choosing zero primitive-pair derivative.  Its visible return at
the central scale is the nonzero theta source `-I*K(0)`.

This theorem contains no zero-location premise. -/
theorem lowerPrimitiveThreeRolePencilResidual_zero_ne
    (alpha : ℂ) :
    primitiveThreeRolePencilResidualJet 0 alpha
        (lowerCoupledThetaSourceState alpha 0)
        (lowerCoupledThetaSourceStateFirst alpha 0) ≠ 0 := by
  intro hzero
  have hvisible := congrArg CoupledThetaSourceState.visible hzero
  rw [lowerPrimitiveThreeRolePencilResidual] at hvisible
  have hzeroVisible :
      CoupledThetaSourceState.visible (0 : CoupledThetaSourceState) = 0 := rfl
  rw [hzeroVisible] at hvisible
  have hproduct : -Complex.I * centeredThetaKernelComplex 0 = 0 := by
    calc
      -Complex.I * centeredThetaKernelComplex 0 =
          Complex.I * (((0 : ℂ) / 2) * centeredThetaMode alpha 0 -
            centeredThetaKernelComplex 0) := by ring
      _ = 0 := hvisible
  exact centeredThetaKernelComplex_zero_ne
    ((mul_eq_zero.mp hproduct).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))

/-- Bundled generalized closed-port relation.  It deliberately records
reservoir closure and equality of the two adjoint-return residuals rather
than falsely asserting that either open port has zero full residual. -/
def IsGeneralizedClosedThetaPort
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ) : Prop :=
  (primitiveThreeRolePencilResidualJet pairDerivative alpha
      (lowerCoupledThetaSourceState alpha x)
      (lowerCoupledThetaSourceStateFirst alpha x)).reservoir = 0 ∧
  (primitiveThreeRolePencilResidualJet pairDerivative alpha
      (upperCoupledThetaSourceState alpha x)
      (upperCoupledThetaSourceStateFirst alpha x)).reservoir = 0 ∧
  primitiveThreeRolePencilResidualJet pairDerivative alpha
      (lowerCoupledThetaSourceState alpha x)
      (lowerCoupledThetaSourceStateFirst alpha x) =
    primitiveThreeRolePencilResidualJet pairDerivative alpha
      (upperCoupledThetaSourceState alpha x)
      (upperCoupledThetaSourceStateFirst alpha x)

/-- Every centered Xi zero supplies the generalized closed bilateral port at
every logarithmic scale. -/
theorem generalizedClosedThetaPort_of_centeredXi
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    IsGeneralizedClosedThetaPort pairDerivative alpha x := by
  constructor
  · rw [lowerPrimitiveThreeRolePencilResidual]
  constructor
  · rw [upperPrimitiveThreeRolePencilResidual]
  · exact lower_eq_upper_primitiveResidual_of_centeredXi
      pairDerivative alpha x hzero

end

end NativeContinuousThetaThreeRoleAssembly
end AnalyticEEP
end HatHull
end EEPRH
