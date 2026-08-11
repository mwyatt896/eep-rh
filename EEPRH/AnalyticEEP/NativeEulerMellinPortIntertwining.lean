import EEPRH.AnalyticEEP.NativeEulerCAPFiniteColligation
import EEPRH.AnalyticEEP.NativePrimitiveEulerCAPIntertwining

/-!
# Primitive Euler currents through the finite occurrence colligation

The abstract occurrence factorization is applied here to the actual finite
prime, Archimedean, pole, collar, and boundary CAP currents.  At every depth,
lifting a primitive Euler cell to its source-authenticated occurrence ports
and then coarsening by child face gives exactly the next concrete CAP layer.

This is the finite arithmetic--geometry commuting identity.  It does not
compare the geometric substitution with the parameter-weighted Mellin scale
operator; the explicit analytic outer port remains visible for that later
comparison.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerMellinPortIntertwining

open scoped BigOperators QuadraticAlgebra
open NativeEulerCAPFiniteColligation
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPTileFirst
open NativePrimitiveEulerCAPIntertwining
open NativeSpectralEulerHalfPlane

noncomputable section

/-- Concrete face current of one primitive Euler role at one CAP depth. -/
def primitiveEulerCAPFaceCellAt
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) :
    CAPFacePort PhaseScalar :=
  ((primitiveEulerCAPCurrent cutoff s).coordinateLayer depth).toLayer.cell kind

/-- Fully labelled occurrence ports of one primitive Euler cell. -/
def primitiveEulerCAPOccurrencePortsAt
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) :
    OccurrenceCAPPort (AP.XiCoeff PhaseScalar) :=
  orientedOccurrenceLift
    (primitiveEulerCAPFaceCellAt cutoff s depth kind)

/--
Finite commuting identity for one actual arithmetic cell: occurrence routing
and coarsening produce precisely its next authenticated CAP refinement.
-/
theorem coarsen_primitiveEulerCAPOccurrencePortsAt
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) :
    coarsenOccurrencePorts
        (primitiveEulerCAPOccurrencePortsAt
          cutoff s depth kind) =
      refineEulerCAPFaceCurrent
        (primitiveEulerCAPFaceCellAt cutoff s depth kind) := by
  exact
    coarsen_orientedOccurrenceLift
      (primitiveEulerCAPFaceCellAt cutoff s depth kind)

/-- The coarsened occurrence ports are the next inverse-limit cell. -/
theorem coarsen_primitiveEulerCAPOccurrencePortsAt_eq_next
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) :
    coarsenOccurrencePorts
        (primitiveEulerCAPOccurrencePortsAt
          cutoff s depth kind) =
      primitiveEulerCAPFaceCellAt cutoff s (depth + 1) kind := by
  rw [coarsen_primitiveEulerCAPOccurrencePortsAt]
  unfold primitiveEulerCAPFaceCellAt
  rw [(primitiveEulerCAPCurrent cutoff s).refine_coherent depth]
  let coordinates :=
    (primitiveEulerCAPCurrent cutoff s).coordinateLayer depth
  change
    (refineEulerCAPLayer coordinates.toLayer).cell kind =
      coordinates.refine.toLayer.cell kind
  exact
    (congrArg (fun layer : EulerCAPLayer PhaseScalar => layer.cell kind)
      (ClosedCoordinateEulerCAPLayer.toLayer_refine coordinates)).symm

/-- All five arithmetic roles commute through the same finite colligation. -/
theorem coarsen_primitiveEulerCAPOccurrencePortsAt_all
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    (fun kind =>
      coarsenOccurrencePorts
        (primitiveEulerCAPOccurrencePortsAt
          cutoff s depth kind)) =
      fun kind =>
        primitiveEulerCAPFaceCellAt cutoff s (depth + 1) kind := by
  funext kind
  exact
    coarsen_primitiveEulerCAPOccurrencePortsAt_eq_next
      cutoff s depth kind

/-- Total primitive face current at one depth. -/
def primitiveEulerCAPTotalFaceAt
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    CAPFacePort PhaseScalar :=
  ∑ kind, primitiveEulerCAPFaceCellAt cutoff s depth kind

/-- Occurrence routing also commutes with the total five-cell current. -/
theorem coarsen_primitiveEulerCAPTotalFaceAt
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    coarsenOccurrencePorts
        (orientedOccurrenceLift
          (primitiveEulerCAPTotalFaceAt cutoff s depth)) =
      primitiveEulerCAPTotalFaceAt cutoff s (depth + 1) := by
  rw [coarsen_orientedOccurrenceLift]
  unfold primitiveEulerCAPTotalFaceAt
  rw [Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro kind _
  calc
    (capFaceSubstitutionOver PhaseScalar).mulVec
        (primitiveEulerCAPFaceCellAt cutoff s depth kind) =
      coarsenOccurrencePorts
        (primitiveEulerCAPOccurrencePortsAt cutoff s depth kind) :=
      (coarsen_orientedOccurrenceLift
        (primitiveEulerCAPFaceCellAt cutoff s depth kind)).symm
    _ = primitiveEulerCAPFaceCellAt cutoff s (depth + 1) kind :=
      coarsen_primitiveEulerCAPOccurrencePortsAt_eq_next
        cutoff s depth kind

/-- Every primitive Euler layer has zero cellular port after full gluing. -/
theorem primitiveEulerCAPTotalFaceAt_boundary_zero
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    eulerCAPFaceBoundary
        (primitiveEulerCAPTotalFaceAt cutoff s depth) = 0 := by
  exact
    ((primitiveEulerCAPCurrent cutoff s).coordinateLayer depth).toLayer
      |>.total_boundary_zero

end

end NativeEulerMellinPortIntertwining
end AnalyticEEP
end HatHull
end EEPRH
