import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaCoreGraphApproximation
import EEPRH.AnalyticEEP.NativeContinuousThetaXiZeroSourceCarrier

/-!
# Finite residual boundary of the profile-faithful Hat--theta route

Before constructing analytic cutoffs one must check that the proposed limit
state satisfies the *local* coefficient equation of the fixed CAP operator.
This file performs that calculation without a Xi zero, a graph-admission
premise, or a limiting argument.

The current canonical energy carrier places the same diagonal role vector
`(u,0,u)` in both CAP channels.  The fixed CAP companion acts on the two
channels by

`(x,y) ↦ (-y,x+3y)`.

If the scalar theta transport is `u' = -I*alpha*u + K`, then the two visible
coefficient residuals of `-I*d/dx + S + alpha` are

`-u-I*K` and `4*u-I*K`.

The authenticated linear combination `second + 4*first` is therefore
`-5*I*K`.  Since the centered theta kernel is nonzero at the central scale,
the diagonal energy representative is not a pointwise homogeneous eigenstate
of the present coefficient operator.  In particular, a cutoff proof cannot
silently treat the affine theta source as if it disappeared in the existing
diagonal carrier.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaResidualFactorizationBoundary

open NativeChiralCAPFiberHilbertLift
open NativeCenteredThetaKernelRegularity
open NativeCenteredThetaModeDifferential
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCAPUnboundedPencil
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeHedenmalmThetaGaugeCandidate

noncomputable section

/-- Coefficient-side first-jet residual of the fixed continuous CAP pencil. -/
def coefficientPencilResidualJet
    (alpha : ℂ)
    (state firstDerivative : ContinuousThetaCAPCoefficientFiber) :
    ContinuousThetaCAPCoefficientFiber :=
  (-Complex.I) • firstDerivative +
    continuousThetaCAPCompanionFiberCLM state +
    alpha • state

/-- Read the visible role in the second CAP channel plus four copies of the
same role in the first channel.  This combination eliminates the unknown
theta amplitude from the diagonal residual and retains only the affine
theta source. -/
def diagonalThetaResidualSourceWitness :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ] ℂ where
  toFun := fun state =>
    WithLp.ofLp (WithLp.ofLp state 1) 0 +
      4 * WithLp.ofLp (WithLp.ofLp state 0) 0
  map_add' := by
    intro left right
    simp
    ring
  map_smul' := by
    intro scalar state
    simp
    ring

/-- Exact source witness for an arbitrary diagonal scalar first jet. -/
theorem diagonalThetaResidualSourceWitness_residual
    (alpha value firstDerivative source : ℂ)
    (htransport :
      firstDerivative = -Complex.I * alpha * value + source) :
    diagonalThetaResidualSourceWitness
        (coefficientPencilResidualJet alpha
          (closedThetaEnergyCoefficientFiber value)
          (closedThetaEnergyCoefficientFiber firstDerivative)) =
      -5 * Complex.I * source := by
  simp [diagonalThetaResidualSourceWitness,
    coefficientPencilResidualJet,
    continuousThetaCAPCompanionFiberCLM,
    capFiberCompanionSubstitution,
    closedThetaEnergyCoefficientFiber,
    closedThetaEnergyRoleFiber,
    NativeContinuousThetaSeamCompression.closedCAPSeamEmbedding,
    htransport]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Applied to the native lower theta mode, the witness is exactly the
nonzero theta-kernel return.  No Xi-zero assumption is used. -/
theorem lowerThetaResidualSourceWitness
    (alpha : ℂ) (x : ℝ) :
    diagonalThetaResidualSourceWitness
        (coefficientPencilResidualJet alpha
          (closedThetaEnergyCoefficientFiber
            (centeredThetaMode alpha x))
          (closedThetaEnergyCoefficientFiber
            (deriv (centeredThetaMode alpha) x))) =
      -5 * Complex.I * centeredThetaLogKernel x := by
  apply diagonalThetaResidualSourceWitness_residual
  exact (hasDerivAt_centeredThetaMode alpha x).deriv

/-- At the central logarithmic scale the fixed diagonal energy carrier has
a nonzero pointwise coefficient residual for every spectral parameter. -/
theorem lowerThetaDiagonalCoefficientResidual_zero_ne
    (alpha : ℂ) :
    coefficientPencilResidualJet alpha
        (closedThetaEnergyCoefficientFiber
          (centeredThetaMode alpha 0))
        (closedThetaEnergyCoefficientFiber
          (deriv (centeredThetaMode alpha) 0)) ≠ 0 := by
  intro hzero
  have hwitness := congrArg diagonalThetaResidualSourceWitness hzero
  rw [lowerThetaResidualSourceWitness] at hwitness
  have hkernel : (centeredThetaLogKernel 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (centeredThetaLogKernel_pos 0).ne'
  have hproduct : -5 * Complex.I * (centeredThetaLogKernel 0 : ℂ) = 0 := by
    simpa using hwitness
  rcases mul_eq_zero.mp hproduct with hleft | hkernelZero
  · norm_num [Complex.I_ne_zero] at hleft
  · exact hkernel hkernelZero

end

end NativeProfileFaithfulHatThetaResidualFactorizationBoundary
end AnalyticEEP
end HatHull
end EEPRH
