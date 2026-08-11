import EEPRH.HatHull.CAPFrontierBoundaryCarrier

/-!
# Dimension certificates on the frontier-labelled CAP carrier

The frontier carrier is the first finite contact carrier in this development
whose boundary label is both geometric and symbolically stable.  This file
defines its exact weighted transfer operator and the finite superharmonic
certificate which would prove strict dimension decay.

Unlike the earlier pruned carrier, no independent `NoDiagonalReentry`
premise is needed: `frontierNoExactBranchCoincidence_of_seed` proves that
property from one nonempty component interior.  The remaining data for a
numerical exponent are genuinely finite but still semantic: the productive
physical branch graph and a positive superharmonic weight on that graph.
No such weight or graph is fabricated here.
-/

namespace EEPRH
namespace HatHull
namespace CAPFrontierBoundaryDimensionCertificate

open scoped BigOperators NNReal
open Set
open CAPBoundaryDimensionCertificate
open CAPFrontierBoundaryCarrier

noncomputable section

/-- Weighted one-step transfer on the finite frontier contact graph. -/
def frontierBoundaryTransfer
    (exponent : ℝ)
    (mass : FrontierProductiveContactState → ℝ≥0)
    (source : FrontierProductiveContactState) :
    ℝ≥0 :=
  ∑ target : FrontierProductiveContactState,
    ∑ _edge :
        FrontierProductiveContactEdge source target,
      NNReal.rpow capBoundaryBranchRatio exponent *
        mass target

/-- The frontier transfer is monotone in its terminal mass. -/
theorem frontierBoundaryTransfer_mono
    (exponent : ℝ)
    {left right :
      FrontierProductiveContactState → ℝ≥0}
    (hle : ∀ state, left state ≤ right state)
    (source : FrontierProductiveContactState) :
    frontierBoundaryTransfer exponent left source ≤
      frontierBoundaryTransfer exponent right source := by
  unfold frontierBoundaryTransfer
  apply Finset.sum_le_sum
  intro target _
  apply Finset.sum_le_sum
  intro edge _
  exact
    mul_le_mul_right
      (hle target)
      (NNReal.rpow capBoundaryBranchRatio exponent)

/-- Constant nonnegative scaling commutes with the frontier transfer. -/
theorem frontierBoundaryTransfer_smul
    (exponent : ℝ)
    (scalar : ℝ≥0)
    (mass : FrontierProductiveContactState → ℝ≥0)
    (source : FrontierProductiveContactState) :
    frontierBoundaryTransfer exponent
        (fun state => scalar * mass state) source =
      scalar *
        frontierBoundaryTransfer exponent mass source := by
  unfold frontierBoundaryTransfer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro target _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro edge _
  simp [mul_assoc, mul_comm]

/-- Iterates of the exact finite frontier transfer. -/
def frontierBoundaryTransferIterate
    (exponent : ℝ) :
    ℕ →
      (FrontierProductiveContactState → ℝ≥0) →
        FrontierProductiveContactState → ℝ≥0
  | 0, mass => mass
  | depth + 1, mass =>
      frontierBoundaryTransfer exponent
        (frontierBoundaryTransferIterate
          exponent depth mass)

@[simp] theorem frontierBoundaryTransferIterate_zero
    (exponent : ℝ)
    (mass : FrontierProductiveContactState → ℝ≥0) :
    frontierBoundaryTransferIterate
        exponent 0 mass =
      mass :=
  rfl

@[simp] theorem frontierBoundaryTransferIterate_succ
    (exponent : ℝ)
    (depth : ℕ)
    (mass : FrontierProductiveContactState → ℝ≥0) :
    frontierBoundaryTransferIterate
        exponent (depth + 1) mass =
      frontierBoundaryTransfer exponent
        (frontierBoundaryTransferIterate
          exponent depth mass) :=
  rfl

/--
A strict positive superharmonic certificate for the finite frontier contact
graph.
-/
structure FrontierBoundaryDimensionCertificate where
  exponent : ℝ≥0
  exponent_pos : 0 < exponent
  exponent_lt_two : exponent < 2
  weight : FrontierProductiveContactState → ℝ≥0
  weight_pos : ∀ state, 0 < weight state
  decay : ℝ≥0
  decay_lt_one : decay < 1
  superharmonic :
    ∀ source,
      frontierBoundaryTransfer
          (exponent : ℝ) weight source ≤
        decay * weight source

/-- A frontier certificate gives geometric decay of every transfer iterate. -/
theorem FrontierBoundaryDimensionCertificate.iterate_weight_le
    (certificate : FrontierBoundaryDimensionCertificate)
    (depth : ℕ)
    (source : FrontierProductiveContactState) :
    frontierBoundaryTransferIterate
        (certificate.exponent : ℝ)
        depth certificate.weight source ≤
      certificate.decay ^ depth *
        certificate.weight source := by
  induction depth generalizing source with
  | zero =>
      simp
  | succ depth inductionHypothesis =>
      rw [frontierBoundaryTransferIterate_succ]
      calc
        frontierBoundaryTransfer
              (certificate.exponent : ℝ)
              (frontierBoundaryTransferIterate
                (certificate.exponent : ℝ)
                depth certificate.weight)
              source
            ≤
              frontierBoundaryTransfer
                (certificate.exponent : ℝ)
                (fun state =>
                  certificate.decay ^ depth *
                    certificate.weight state)
                source :=
          frontierBoundaryTransfer_mono
            (certificate.exponent : ℝ)
            (fun state =>
              inductionHypothesis state)
            source
        _ =
            certificate.decay ^ depth *
              frontierBoundaryTransfer
                (certificate.exponent : ℝ)
                certificate.weight source :=
          frontierBoundaryTransfer_smul
            (certificate.exponent : ℝ)
            (certificate.decay ^ depth)
            certificate.weight source
        _ ≤
            certificate.decay ^ depth *
              (certificate.decay *
                certificate.weight source) :=
          mul_le_mul_right
            (certificate.superharmonic source)
            (certificate.decay ^ depth)
        _ =
            certificate.decay ^ (depth + 1) *
              certificate.weight source := by
          rw [pow_succ]
          ac_rfl

end
end CAPFrontierBoundaryDimensionCertificate
end HatHull
end EEPRH
