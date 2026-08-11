import EEPRH.AnalyticEEP.NativeDirectedEulerCAPCells

/-!
# Finite CAP boundary Green identity: exact feasibility audit

The intended positive routing proof asks for a finite identity

`input energy = visible energy + positive detail energy + boundary flux`.

For a closed current, the boundary flux must vanish.  This file evaluates
that requirement on the explicit primitive closed current constructed in
`NativeDirectedEulerCAPCells`.  At the strict-right test parameter the
visible weighted Mellin channel already has more energy than its nonzero
input.  Consequently no nonnegative detail term and no boundary functional
vanishing on a closed boundary can satisfy the identity.

This is the finite, symbolic obstruction to deriving the proposed Green
identity from the presently authenticated CAP incidence rules alone.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPBoundaryGreenIdentity

open scoped RealInnerProductSpace
open NativeCriticalStripDependency
open NativeDirectedEulerCAPCells
open NativeEulerCAPTileFirst
open NativeEulerMellinArithmeticCAPScattering
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiMellinSelectionBoundary

noncomputable section

/-- Input-minus-visible energy defect of the weighted hierarchy transfer. -/
def weightedMellinEnergyDefect
    (point : SpectralPoint)
    (state : SpectralHatHilbert) : ℝ :=
  ‖state‖ ^ 2 -
    ‖spectralForwardHierarchyTransfer point state‖ ^ 2

/-- Exact scalar form of the weighted energy defect. -/
theorem weightedMellinEnergyDefect_eq
    (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    weightedMellinEnergyDefect point state =
      (1 - hierarchyMultiplier point ^ 2) * ‖state‖ ^ 2 := by
  rw [weightedMellinEnergyDefect,
    norm_spectralForwardHierarchyTransfer]
  ring

/-- The defect is strictly negative on a nonzero strict-right mode. -/
theorem weightedMellinEnergyDefect_neg_of_strictRight
    (point : SpectralPoint)
    (hpoint : (1 / 2 : ℝ) < point.1)
    {state : SpectralHatHilbert}
    (hstate : state ≠ 0) :
    weightedMellinEnergyDefect point state < 0 := by
  have hnotle :
      ¬ ‖spectralForwardHierarchyTransfer point state‖ ≤ ‖state‖ := by
    rw [norm_spectralForwardHierarchyTransfer_le_iff point hstate]
    exact not_le.mpr hpoint
  have hstrict :
      ‖state‖ < ‖spectralForwardHierarchyTransfer point state‖ :=
    lt_of_not_ge hnotle
  have hstateNorm : 0 ≤ ‖state‖ := norm_nonneg _
  have hvisibleNorm :
      0 ≤ ‖spectralForwardHierarchyTransfer point state‖ :=
    norm_nonneg _
  unfold weightedMellinEnergyDefect
  nlinarith

/-- Primitive reciprocal boundary trace used by the directed audit. -/
def primitiveReciprocalBoundaryTrace
    (current : CompletedClosedEulerCAPCurrent PhaseScalar) : PhaseScalar :=
  decodedFiveCellRoot current 0

@[simp]
theorem primitiveReciprocalBoundaryTrace_geometryOnlyClosedCurrent :
    primitiveReciprocalBoundaryTrace geometryOnlyClosedCurrent = 0 := by
  exact geometryOnlyClosedCurrent_outer_zero

/--
No nonnegative detail energy can satisfy the closed finite Green identity on
the primitive strict-right current.
-/
theorem no_closed_positiveGreenIdentity_at_test :
    ¬ ∃ detailEnergy : ℝ,
      0 ≤ detailEnergy ∧
      ‖spectralForwardHierarchyTransfer strictRightTestPoint
          geometryOnlyClosedMellinMode‖ ^ 2 + detailEnergy =
        ‖geometryOnlyClosedMellinMode‖ ^ 2 := by
  rintro ⟨detailEnergy, hdetail, hledger⟩
  have hnegative :
      weightedMellinEnergyDefect strictRightTestPoint
        geometryOnlyClosedMellinMode < 0 :=
    weightedMellinEnergyDefect_neg_of_strictRight
      strictRightTestPoint strictRightTestPoint_gt_half
      geometryOnlyClosedMellinMode_ne_zero
  unfold weightedMellinEnergyDefect at hnegative
  nlinarith

/--
The conclusion persists for every proposed boundary flux that vanishes when
the primitive reciprocal boundary is zero.  Hence a boundary term cannot
repair the identity unless it uses additional data not contained in the
present closed-current trace.
-/
theorem no_primitiveBoundaryGreenIdentity_at_test
    (boundaryFlux : PhaseScalar → ℝ)
    (boundaryFlux_zero : boundaryFlux 0 = 0) :
    ¬ ∃ detailEnergy : ℝ,
      0 ≤ detailEnergy ∧
      ‖spectralForwardHierarchyTransfer strictRightTestPoint
          geometryOnlyClosedMellinMode‖ ^ 2 + detailEnergy +
          boundaryFlux
            (primitiveReciprocalBoundaryTrace geometryOnlyClosedCurrent) =
        ‖geometryOnlyClosedMellinMode‖ ^ 2 := by
  simp only [primitiveReciprocalBoundaryTrace_geometryOnlyClosedCurrent,
    boundaryFlux_zero, add_zero]
  exact no_closed_positiveGreenIdentity_at_test

/--
Any successful arithmetic Green theorem must exclude the test current by a
new inter-role legality rule.  Existing CAP closedness, occurrence routing,
and refinement coherence do not exclude it.
-/
def RequiresAdditionalArithmeticCAPRouting : Prop :=
  ¬ ∃ detailEnergy : ℝ,
    0 ≤ detailEnergy ∧
    ‖spectralForwardHierarchyTransfer strictRightTestPoint
        geometryOnlyClosedMellinMode‖ ^ 2 + detailEnergy =
      ‖geometryOnlyClosedMellinMode‖ ^ 2

theorem requiresAdditionalArithmeticCAPRouting :
    RequiresAdditionalArithmeticCAPRouting :=
  no_closed_positiveGreenIdentity_at_test

end

end NativeEulerCAPBoundaryGreenIdentity
end AnalyticEEP
end HatHull
end EEPRH
