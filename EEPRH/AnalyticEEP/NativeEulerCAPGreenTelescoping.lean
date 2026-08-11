import EEPRH.AnalyticEEP.NativeEulerCAPBoundaryGreenIdentity

/-!
# Refinement and telescoping audit for primitive arithmetic CAP routing

The finite Green obstruction is not a depth-zero artifact.  This file follows
the explicit geometry-only closed current through every authenticated CAP
refinement.  After the native reciprocal normalization, its Mellin amplitude
is exactly one at every depth and its outer reciprocal boundary is exactly
zero.  Therefore no finite sum of nonnegative detail energies can repair the
strict-right weighted lossless identity at any hierarchy depth.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPGreenTelescoping

open scoped BigOperators QuadraticAlgebra RealInnerProductSpace
open NativeDirectedEulerCAPCells
open NativeEulerCAPBoundaryGreenIdentity
open NativeEulerCAPTileFirst
open NativeHatFrequencyModule
open NativeIntrinsicEulerCAPCurrent
open NativePrimitiveEulerCAPIntertwining
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiHatOperator
open NativeXiMellinSelectionBoundary

noncomputable section

/-- Decode and sum one reciprocal channel at an arbitrary CAP depth. -/
def decodedFiveCellAt
    (current : CompletedClosedEulerCAPCurrent PhaseScalar)
    (depth : ℕ)
    (channel : Fin 2) : PhaseScalar :=
  ∑ kind : EulerCAPCellKind,
    closedCAPCoordinatesToReciprocal
      ((current.coordinateLayer depth).coordinate kind) channel

/-- Exact coordinate formula for an arbitrary five-cell generated current. -/
theorem arbitraryFiveCellCurrent_coordinateLayer
    (source : EulerCAPCellKind → Fin 2 → PhaseScalar)
    (depth : ℕ)
    (kind : EulerCAPCellKind) :
    ((arbitraryFiveCellCurrent source).coordinateLayer depth).coordinate kind =
      reciprocalToClosedCAPCoordinates
        ((refineReciprocalCAPAmplitude^[depth]) (source kind)) := by
  induction depth with
  | zero =>
      rfl
  | succ depth ih =>
      rw [show
        (arbitraryFiveCellCurrent source).coordinateLayer (depth + 1) =
          ((arbitraryFiveCellCurrent source).coordinateLayer depth).refine by
        exact (arbitraryFiveCellCurrent source).refine_coherent depth]
      change
        refineClosedCoordinates
            (((arbitraryFiveCellCurrent source).coordinateLayer depth)
              |>.coordinate kind) = _
      rw [ih, Function.iterate_succ_apply']
      exact refineClosedCoordinates_reciprocalToClosed _

/-- The decoded aggregate is the sum of the independently refined sources. -/
theorem decodedFiveCellAt_arbitraryFiveCellCurrent
    (source : EulerCAPCellKind → Fin 2 → PhaseScalar)
    (depth : ℕ)
    (channel : Fin 2) :
    decodedFiveCellAt (arbitraryFiveCellCurrent source) depth channel =
      ∑ kind : EulerCAPCellKind,
        ((refineReciprocalCAPAmplitude^[depth]) (source kind)) channel := by
  unfold decodedFiveCellAt
  apply Finset.sum_congr rfl
  intro kind _
  rw [arbitraryFiveCellCurrent_coordinateLayer]
  exact congrFun (closedCAPCoordinatesToReciprocal_roundtrip _) channel

/-- The geometry-only current's aggregate reciprocal pair refines diagonally. -/
theorem decodedFiveCellAt_geometryOnlyClosedCurrent_succ
    (depth : ℕ) :
    (fun channel =>
      decodedFiveCellAt geometryOnlyClosedCurrent (depth + 1) channel) =
      refineReciprocalCAPAmplitude
        (fun channel =>
          decodedFiveCellAt geometryOnlyClosedCurrent depth channel) := by
  funext channel
  fin_cases channel
  · simp [geometryOnlyClosedCurrent,
      decodedFiveCellAt_arbitraryFiveCellCurrent,
      Function.iterate_succ_apply',
      refineReciprocalCAPAmplitude, Finset.mul_sum]
  · simp [geometryOnlyClosedCurrent,
      decodedFiveCellAt_arbitraryFiveCellCurrent,
      Function.iterate_succ_apply',
      refineReciprocalCAPAmplitude, Finset.mul_sum]

/-- The outer reciprocal channel remains zero at every finite depth. -/
theorem decodedFiveCellAt_geometryOnlyClosedCurrent_outer_zero
    (depth : ℕ) :
    decodedFiveCellAt geometryOnlyClosedCurrent depth 0 = 0 := by
  induction depth with
  | zero =>
      simpa [decodedFiveCellAt, decodedFiveCellRoot] using
        geometryOnlyClosedCurrent_outer_zero
  | succ depth ih =>
      have h := congrFun
        (decodedFiveCellAt_geometryOnlyClosedCurrent_succ depth) 0
      simpa [refineReciprocalCAPAmplitude, ih] using h

/-- Remove the native conjugate contraction from the Mellin channel. -/
def normalizedGeometryOnlyMellinAt (depth : ℕ) : PhaseScalar :=
  phaseRealScale (etaReal ^ depth) *
    decodedFiveCellAt geometryOnlyClosedCurrent depth 1

/-- Normalized primitive Mellin transport is the same unit at every depth. -/
theorem normalizedGeometryOnlyMellinAt_eq_one
    (depth : ℕ) :
    normalizedGeometryOnlyMellinAt depth = 1 := by
  induction depth with
  | zero =>
      change
        phaseRealScale 1 *
            decodedFiveCellRoot geometryOnlyClosedCurrent 1 = 1
      rw [show phaseRealScale 1 = 1 by
        simp [phaseRealScale]]
      simpa using geometryOnlyClosedCurrent_mellin_one
  | succ depth ih =>
      rw [normalizedGeometryOnlyMellinAt]
      have h := congrFun
        (decodedFiveCellAt_geometryOnlyClosedCurrent_succ depth) 1
      have hcontracting :
          decodedFiveCellAt geometryOnlyClosedCurrent (depth + 1) 1 =
            phaseRealScale etaConjReal *
              decodedFiveCellAt geometryOnlyClosedCurrent depth 1 := by
        simpa [refineReciprocalCAPAmplitude] using h
      rw [hcontracting]
      rw [phaseRealScale_pow_succ_mul_etaConj]
      exact ih

/-- The normalized read mode at each depth. -/
def normalizedGeometryOnlyMellinModeAt
    (depth : ℕ) : SpectralHatHilbert :=
  spectralHatMultiplicationOperator
    (normalizedGeometryOnlyMellinAt depth)
    xiOperatorTestState

/-- Every depth reads exactly the same nonzero Mellin mode. -/
theorem normalizedGeometryOnlyMellinModeAt_eq
    (depth : ℕ) :
    normalizedGeometryOnlyMellinModeAt depth =
      geometryOnlyClosedMellinMode := by
  rw [normalizedGeometryOnlyMellinModeAt,
    normalizedGeometryOnlyMellinAt_eq_one,
    geometryOnlyClosedMellinMode_eq]
  exact DFunLike.congr_fun spectralHatMultiplicationOperator_one _

/--
No finite hierarchy window can supply nonnegative detail energies whose sum
restores losslessness for the strict-right weighted visible route.
-/
theorem no_finiteWindow_positiveGreenTelescoping
    (window : ℕ) :
    ¬ ∃ detailEnergy : Fin window → ℝ,
      (∀ index, 0 ≤ detailEnergy index) ∧
      ‖spectralForwardHierarchyTransfer strictRightTestPoint
          (normalizedGeometryOnlyMellinModeAt window)‖ ^ 2 +
          ∑ index, detailEnergy index =
        ‖normalizedGeometryOnlyMellinModeAt window‖ ^ 2 := by
  rintro ⟨detailEnergy, hnonnegative, hledger⟩
  have hsum : 0 ≤ ∑ index, detailEnergy index :=
    Finset.sum_nonneg fun index _ => hnonnegative index
  rw [normalizedGeometryOnlyMellinModeAt_eq] at hledger
  have hnegative :
      weightedMellinEnergyDefect strictRightTestPoint
        geometryOnlyClosedMellinMode < 0 :=
    weightedMellinEnergyDefect_neg_of_strictRight
      strictRightTestPoint strictRightTestPoint_gt_half
      geometryOnlyClosedMellinMode_ne_zero
  unfold weightedMellinEnergyDefect at hnegative
  nlinarith

end

end NativeEulerCAPGreenTelescoping
end AnalyticEEP
end HatHull
end EEPRH
