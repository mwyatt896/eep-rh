import EEPRH.AnalyticEEP.NativeEulerCAPInterRoleJunction
import EEPRH.AnalyticEEP.NativeEulerCAPFiniteColligation

/-!
# Authenticated occurrence routing of the nonlinear Euler--CAP junction

The provisional ten-child carrier proves a useful finite variance identity,
but its row-major role/child dictionary is not part of the published CAP
incidence data.  This file uses the actual carrier instead: twenty-two
labelled parent/child-slot occurrences for each of the five Euler roles.

The five roles are not independent here.  Their root coefficients are the
unique typed source of the nonlinear Euler Fold junction.  Each role is then
lifted through the authenticated occurrence table, and coarsening is proved
to be exactly the next CAP layer.  Conversely, normalized decoding of every
refined layer recovers the same unique Fold source and hence remains typed
legal at every depth.

This is the exact arithmetic--geometry commuting square needed before a
positive Green identity can be stated.  It contains no norm inequality,
Xi-zero hypothesis, critical-line premise, or energy residual.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPAuthenticatedRoleOccurrenceRouting

open NativeEulerCAPFiniteColligation
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPTileFirst
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane

noncomputable section

/-- The genuine labelled CAP occurrence carrier for all five Euler roles. -/
abbrev AuthenticatedEulerRoleOccurrencePorts :=
  EulerCAPCellKind → OccurrenceCAPPort (AP.XiCoeff PhaseScalar)

/-- One concrete Fold-coupled role as a CAP face current at one depth. -/
def finiteEulerCAPJunctionFaceCellAt
    (cutoff : ℕ) (s : ℂ) (depth : ℕ)
    (kind : EulerCAPCellKind) : CAPFacePort PhaseScalar :=
  ((finiteEulerCAPJunctionCurrent cutoff s).coordinateLayer depth).toLayer.cell kind

/-- Lift all five Fold-coupled roles through their twenty-two authenticated
parent/child-slot occurrences. -/
def finiteEulerCAPJunctionOccurrencePortsAt
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    AuthenticatedEulerRoleOccurrencePorts :=
  fun kind =>
    orientedOccurrenceLift
      (finiteEulerCAPJunctionFaceCellAt cutoff s depth kind)

/-- Coarsening one authenticated role occurrence is exactly its published
CAP face refinement. -/
theorem coarsen_finiteEulerCAPJunctionOccurrencePortsAt
    (cutoff : ℕ) (s : ℂ) (depth : ℕ)
    (kind : EulerCAPCellKind) :
    coarsenOccurrencePorts
        (finiteEulerCAPJunctionOccurrencePortsAt
          cutoff s depth kind) =
      refineEulerCAPFaceCurrent
        (finiteEulerCAPJunctionFaceCellAt cutoff s depth kind) := by
  exact
    coarsen_orientedOccurrenceLift
      (finiteEulerCAPJunctionFaceCellAt cutoff s depth kind)

/-- The coarsened labelled occurrence ports are the next concrete layer. -/
theorem coarsen_finiteEulerCAPJunctionOccurrencePortsAt_eq_next
    (cutoff : ℕ) (s : ℂ) (depth : ℕ)
    (kind : EulerCAPCellKind) :
    coarsenOccurrencePorts
        (finiteEulerCAPJunctionOccurrencePortsAt
          cutoff s depth kind) =
      finiteEulerCAPJunctionFaceCellAt cutoff s (depth + 1) kind := by
  rw [coarsen_finiteEulerCAPJunctionOccurrencePortsAt]
  unfold finiteEulerCAPJunctionFaceCellAt
  rw [(finiteEulerCAPJunctionCurrent cutoff s).refine_coherent depth]
  let coordinates :=
    (finiteEulerCAPJunctionCurrent cutoff s).coordinateLayer depth
  change
    (refineEulerCAPLayer coordinates.toLayer).cell kind =
      coordinates.refine.toLayer.cell kind
  exact
    (congrArg (fun layer : EulerCAPLayer PhaseScalar => layer.cell kind)
      (ClosedCoordinateEulerCAPLayer.toLayer_refine coordinates)).symm

/-- The full five-role authenticated occurrence route commutes with one CAP
substitution step. -/
theorem coarsen_finiteEulerCAPJunctionOccurrencePortsAt_all
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    (fun kind =>
      coarsenOccurrencePorts
        (finiteEulerCAPJunctionOccurrencePortsAt
          cutoff s depth kind)) =
      fun kind =>
        finiteEulerCAPJunctionFaceCellAt cutoff s (depth + 1) kind := by
  funext kind
  exact
    coarsen_finiteEulerCAPJunctionOccurrencePortsAt_eq_next
      cutoff s depth kind

/-- Normalize and decode the two reciprocal channels of every role at one
depth. -/
def normalizedAuthenticatedJunctionSourceAt
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    EulerCAPCellKind → Fin 2 → PhaseScalar :=
  fun kind channel =>
    normalizedJunctionCellAt cutoff s depth kind channel

/-- Normalized occurrence transport recovers the original nonlinear Fold
source role by role and channel by channel. -/
theorem normalizedAuthenticatedJunctionSourceAt_eq
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    normalizedAuthenticatedJunctionSourceAt cutoff s depth =
      finiteEulerCAPJunctionSource cutoff s := by
  funext kind channel
  exact normalizedJunctionCellAt_eq_source
    cutoff s depth kind channel

/-- Hence the normalized decoded source satisfies the complete typed
nonlinear Fold junction at every CAP depth. -/
theorem normalizedAuthenticatedJunctionSourceAt_typed_legal
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    SatisfiesTypedEulerCAPJunction cutoff s
      (normalizedAuthenticatedJunctionSourceAt cutoff s depth) := by
  rw [normalizedAuthenticatedJunctionSourceAt_eq]
  exact finiteEulerCAPJunctionSource_typed_legal cutoff s

/-- One theorem packages the authenticated geometric route and the nonlinear
arithmetic legality that it preserves. -/
theorem authenticatedOccurrenceRouting_preservesFoldJunction
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    (fun kind =>
      coarsenOccurrencePorts
        (finiteEulerCAPJunctionOccurrencePortsAt
          cutoff s depth kind)) =
        (fun kind =>
          finiteEulerCAPJunctionFaceCellAt cutoff s (depth + 1) kind) ∧
      SatisfiesTypedEulerCAPJunction cutoff s
        (normalizedAuthenticatedJunctionSourceAt cutoff s (depth + 1)) := by
  exact ⟨
    coarsen_finiteEulerCAPJunctionOccurrencePortsAt_all
      cutoff s depth,
    normalizedAuthenticatedJunctionSourceAt_typed_legal
      cutoff s (depth + 1)⟩

end

end NativeEulerCAPAuthenticatedRoleOccurrenceRouting
end AnalyticEEP
end HatHull
end EEPRH
