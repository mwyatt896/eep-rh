import EEPRH.HatHull.CAPPrunedBoundaryCarrier

/-!
# Strict dimension certificates on the pruned CAP boundary carrier

The old `BoundaryDimensionCertificate` is formally uninhabited because its
carrier contains whole-window diagonal states.  This file states the
corresponding finite certificate on the corrected off-diagonal carrier.

The transfer matrix is completely finite and uses the same exact internal
contraction ratio `η₋`.  An explicit certificate still requires the actual
reachable pruned contact graph: in particular, one must settle
`NoDiagonalReentry` and authenticate which productive overlap branches are
physical boundary branches.  Those geometric statements are not implied by
the conservative support-envelope predicate, so no weight vector is invented
here.
-/

namespace EEPRH
namespace HatHull
namespace CAPPrunedBoundaryDimensionCertificate

open scoped BigOperators NNReal
open CAPBoundaryDimensionCertificate
open CAPPrunedBoundaryCarrier

noncomputable section

/-- Weighted one-step transfer on the finite pruned contact graph. -/
def prunedBoundaryTransfer
    (exponent : ℝ)
    (mass : PrunedProductiveContactState → ℝ≥0)
    (source : PrunedProductiveContactState) :
    ℝ≥0 :=
  ∑ target : PrunedProductiveContactState,
    ∑ _edge :
        PrunedProductiveContactEdge source target,
      NNReal.rpow capBoundaryBranchRatio exponent *
        mass target

/-- The pruned transfer is monotone in its terminal mass. -/
theorem prunedBoundaryTransfer_mono
    (exponent : ℝ)
    {left right :
      PrunedProductiveContactState → ℝ≥0}
    (hle : ∀ state, left state ≤ right state)
    (source : PrunedProductiveContactState) :
    prunedBoundaryTransfer exponent left source ≤
      prunedBoundaryTransfer exponent right source := by
  unfold prunedBoundaryTransfer
  apply Finset.sum_le_sum
  intro target _
  apply Finset.sum_le_sum
  intro edge _
  exact
    mul_le_mul_right
      (hle target)
      (NNReal.rpow capBoundaryBranchRatio exponent)

/-- Constant nonnegative scaling commutes with the pruned transfer. -/
theorem prunedBoundaryTransfer_smul
    (exponent : ℝ)
    (scalar : ℝ≥0)
    (mass : PrunedProductiveContactState → ℝ≥0)
    (source : PrunedProductiveContactState) :
    prunedBoundaryTransfer exponent
        (fun state => scalar * mass state) source =
      scalar *
        prunedBoundaryTransfer exponent mass source := by
  unfold prunedBoundaryTransfer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro target _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro edge _
  simp [mul_assoc, mul_comm]

/-- Iterates of the exact finite pruned transfer. -/
def prunedBoundaryTransferIterate
    (exponent : ℝ) :
    ℕ →
      (PrunedProductiveContactState → ℝ≥0) →
        PrunedProductiveContactState → ℝ≥0
  | 0, mass => mass
  | depth + 1, mass =>
      prunedBoundaryTransfer exponent
        (prunedBoundaryTransferIterate
          exponent depth mass)

@[simp] theorem prunedBoundaryTransferIterate_zero
    (exponent : ℝ)
    (mass : PrunedProductiveContactState → ℝ≥0) :
    prunedBoundaryTransferIterate
        exponent 0 mass =
      mass :=
  rfl

@[simp] theorem prunedBoundaryTransferIterate_succ
    (exponent : ℝ)
    (depth : ℕ)
    (mass : PrunedProductiveContactState → ℝ≥0) :
    prunedBoundaryTransferIterate
        exponent (depth + 1) mass =
      prunedBoundaryTransfer exponent
        (prunedBoundaryTransferIterate
          exponent depth mass) :=
  rfl

/--
A strict positive superharmonic certificate for the corrected finite
off-diagonal contact graph.
-/
structure PrunedBoundaryDimensionCertificate where
  exponent : ℝ≥0
  exponent_pos : 0 < exponent
  exponent_lt_two : exponent < 2
  weight : PrunedProductiveContactState → ℝ≥0
  weight_pos : ∀ state, 0 < weight state
  decay : ℝ≥0
  decay_lt_one : decay < 1
  superharmonic :
    ∀ source,
      prunedBoundaryTransfer
          (exponent : ℝ) weight source ≤
        decay * weight source

/-- A pruned certificate gives geometric decay of every transfer iterate. -/
theorem PrunedBoundaryDimensionCertificate.iterate_weight_le
    (certificate : PrunedBoundaryDimensionCertificate)
    (depth : ℕ)
    (source : PrunedProductiveContactState) :
    prunedBoundaryTransferIterate
        (certificate.exponent : ℝ)
        depth certificate.weight source ≤
      certificate.decay ^ depth *
        certificate.weight source := by
  induction depth generalizing source with
  | zero =>
      simp
  | succ depth inductionHypothesis =>
      rw [prunedBoundaryTransferIterate_succ]
      calc
        prunedBoundaryTransfer
              (certificate.exponent : ℝ)
              (prunedBoundaryTransferIterate
                (certificate.exponent : ℝ)
                depth certificate.weight)
              source
            ≤
              prunedBoundaryTransfer
                (certificate.exponent : ℝ)
                (fun state =>
                  certificate.decay ^ depth *
                    certificate.weight state)
                source :=
          prunedBoundaryTransfer_mono
            (certificate.exponent : ℝ)
            (fun state =>
              inductionHypothesis state)
            source
        _ =
            certificate.decay ^ depth *
              prunedBoundaryTransfer
                (certificate.exponent : ℝ)
                certificate.weight source :=
          prunedBoundaryTransfer_smul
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

/--
The diagonal obstruction is absent definitionally from every pruned state.
-/
theorem pruned_state_not_diagonal
    (state : PrunedProductiveContactState) :
    ¬ IsDiagonalContact state.1.1 :=
  state.2

end
end CAPPrunedBoundaryDimensionCertificate
end HatHull
end EEPRH
