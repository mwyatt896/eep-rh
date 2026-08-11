import EEPRH.AnalyticEEP.NativePositivePortLinearRelation
import EEPRH.AnalyticEEP.NativeContinuousThetaSeamCompression

/-!
# Concrete boundary maps of the continuous theta source port

The abstract positive-port relation requires parameter-independent incoming
and outgoing traces.  This file packages the two adjoint-return rows of the
authenticated three-role source connection as actual linear maps on the CAP
coefficient fibre.  Their closed domain is independent of the spectral
parameter.  A centered Xi zero is used only to prove that the explicit
bilateral theta state belongs to this pre-existing domain.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaPositivePortBoundaryMaps

open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaSourceCouplingLift
open NativeContinuousThetaSeamCompression
open NativeContinuousThetaBilateralSourcePort
open NativeContinuousThetaOffDiagonalSourcePort
open NativeBilateralThetaCAPSeam
open NativeHedenmalmThetaGaugeCandidate

noncomputable section

/-- Adjoint-return trace of one three-role source port. -/
def thetaSourceReturnTrace
    (pairDerivative : ℝ) :
    ContinuousThetaRoleFiber →ₗ[ℂ] (ℂ × ℂ) where
  toFun := fun state =>
    (Complex.I * ((pairDerivative : ℂ) / 2) * WithLp.ofLp state 0,
      -Complex.I * WithLp.ofLp state 0)
  map_add' := by
    intro left right
    ext <;> simp <;> ring
  map_smul' := by
    intro scalar state
    ext <;> simp <;> ring

/-- Projection to the lower CAP coefficient channel. -/
def lowerCAPChannel :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaRoleFiber where
  toFun := fun state => WithLp.ofLp state 0
  map_add' := by intro left right; simp
  map_smul' := by intro scalar state; simp

/-- Projection to the upper CAP coefficient channel. -/
def upperCAPChannel :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaRoleFiber where
  toFun := fun state => WithLp.ofLp state 1
  map_add' := by intro left right; simp
  map_smul' := by intro scalar state; simp

/-- Incoming return trace, carried by the lower chiral CAP channel. -/
def incomingThetaSourceTrace
    (pairDerivative : ℝ) :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ] (ℂ × ℂ) :=
  (thetaSourceReturnTrace pairDerivative).comp lowerCAPChannel

/-- Outgoing return trace, carried by the upper chiral CAP channel. -/
def outgoingThetaSourceTrace
    (pairDerivative : ℝ) :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ] (ℂ × ℂ) :=
  (thetaSourceReturnTrace pairDerivative).comp upperCAPChannel

/-- The fixed identity seam between the oppositely oriented source-return
ports.  Chirality is already represented by which CAP channel supplies the
trace; no spectral parameter occurs in the seam itself. -/
def thetaSourceIdentitySeam :
    (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) :=
  LinearEquiv.refl ℂ (ℂ × ℂ)

/-- The closed source-return domain is fixed before choosing a spectral
parameter. -/
def closedThetaSourceTraceDomain
    (pairDerivative : ℝ) :
    Submodule ℂ ContinuousThetaCAPCoefficientFiber :=
  LinearMap.ker
    (outgoingThetaSourceTrace pairDerivative -
      (thetaSourceIdentitySeam.toLinearMap.comp
        (incomingThetaSourceTrace pairDerivative)))

/-- Membership is exactly equality of the two authenticated return traces. -/
theorem mem_closedThetaSourceTraceDomain_iff
    (pairDerivative : ℝ)
    (state : ContinuousThetaCAPCoefficientFiber) :
    state ∈ closedThetaSourceTraceDomain pairDerivative ↔
      outgoingThetaSourceTrace pairDerivative state =
        incomingThetaSourceTrace pairDerivative state := by
  change
    (outgoingThetaSourceTrace pairDerivative -
      thetaSourceIdentitySeam.toLinearMap.comp
        (incomingThetaSourceTrace pairDerivative)) state = 0 ↔ _
  change
    outgoingThetaSourceTrace pairDerivative state -
        incomingThetaSourceTrace pairDerivative state = 0 ↔ _
  exact sub_eq_zero

/-- The concrete trace agrees with the original record-valued return map. -/
theorem thetaSourceReturnTrace_agrees
    (pairDerivative : ℝ) (state : CoupledThetaSourceState) :
    thetaSourceReturnTrace pairDerivative
        (coupledThetaSourceStateRoleFiber state) =
      diagonalThetaSourceReturn pairDerivative
        state.visible state.source := by
  simp [thetaSourceReturnTrace, diagonalThetaSourceReturn_eq]

/-- On the explicit bilateral theta state, outgoing-minus-incoming is the
negative of the previously constructed bilateral return seam. -/
theorem explicit_trace_difference_eq_negative_seam
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ) :
    outgoingThetaSourceTrace pairDerivative
          (bilateralThetaSourceCoefficientState alpha x) -
        incomingThetaSourceTrace pairDerivative
          (bilateralThetaSourceCoefficientState alpha x) =
      -bilateralThetaSourceReturnSeam pairDerivative alpha x := by
  change
    (Complex.I * ((pairDerivative : ℂ) / 2) *
          centeredThetaUpperMode alpha x -
        Complex.I * ((pairDerivative : ℂ) / 2) *
          centeredThetaMode alpha x,
      -Complex.I * centeredThetaUpperMode alpha x -
        (-Complex.I * centeredThetaMode alpha x)) = _
  rw [bilateralThetaSourceReturnSeam_eq]
  ext <;> simp <;> ring

/-- Every centered Xi zero puts the explicit bilateral theta source profile
in the already-defined, parameter-independent closed trace domain. -/
theorem bilateralThetaSourceState_mem_closedTraceDomain_of_centeredXi
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    bilateralThetaSourceCoefficientState alpha x ∈
      closedThetaSourceTraceDomain pairDerivative := by
  rw [mem_closedThetaSourceTraceDomain_iff]
  have hseam :
      bilateralThetaSourceReturnSeam pairDerivative alpha x = 0 :=
    bilateralThetaSourceReturnSeam_eq_zero_of_centeredXi
      pairDerivative alpha x hzero
  have hdiff := explicit_trace_difference_eq_negative_seam
    pairDerivative alpha x
  rw [hseam, neg_zero] at hdiff
  exact sub_eq_zero.mp hdiff

end

end NativeContinuousThetaPositivePortBoundaryMaps
end AnalyticEEP
end HatHull
end EEPRH
