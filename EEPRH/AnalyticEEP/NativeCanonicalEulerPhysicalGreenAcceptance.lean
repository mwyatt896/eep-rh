import EEPRH.AnalyticEEP.NativeCanonicalEulerPhase5IncidencePositivityBoundary
import EEPRH.AnalyticEEP.NativeCanonicalEulerPhase5SameCurrentTrace
import EEPRH.AnalyticEEP.NativeCanonicalEulerNormalizedTileCarrier
import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedOccurrenceHilbert

/-!
# Acceptance test for the proposed physical positive Green cell

The corrected canonical carrier and the phase-5 role/scale seam are now
available simultaneously.  This file executes the first positive-cell test
from the finite Green--Stokes blueprint.

The normalized five-role CAP face current has a canonical occurrence lift:
each parent coefficient is copied to its genuine labelled children with the
published orientation and reciprocal-child normalization.  The existing
positive occurrence projection is block diagonal in `(Euler role, parent)`.
Consequently this genuine lift lies exactly in its visible range and has zero
orthogonal occurrence detail.

This is an important finite result.  It shows that the old positive
occurrence detail cannot be reused as the missing *cross-role scale* energy:
it sees ordinary within-role refinement, whereas the corrected Green form
compares the scale-coloured collar role with the boundary-return role.

The final section gives a concrete real local Fold/addition state satisfying
the same primitive algebraic routing laws and carrying a positive multiplier,
but with negative corrected scale/return flux.  Together with the already
constructed phase-5 occurrence certificate, this proves that incidence,
refinement, Fold, and addition alone do not force the desired sign.  A valid
continuation must therefore construct a genuinely cross-role, scale-aware
positive connection; it cannot simply relabel the existing block-diagonal
conditional expectation.

No Xi zero, critical-line statement, admission predicate, or RH premise is
used below.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerPhysicalGreenAcceptance

open scoped RealInnerProductSpace
open NativeCanonicalEulerNormalizedTileCarrier
open NativeCanonicalEulerCAPCoordinates
open NativeCanonicalEulerPhase5AlgebraicCollarBridge
open NativeCanonicalEulerPhase5IncidencePositivityBoundary
open NativeCanonicalEulerPhase5SameCurrentTrace
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
open NativeCanonicalEulerTileCarrier
open NativeEulerCAPAuthenticatedOccurrenceHilbert
open NativeEulerCAPAuthenticatedRoleOccurrenceRouting
open NativeEulerCAPFiniteColligation
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPTileFirst
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The normalized canonical face and occurrence states -/

/-- Re-encode the normalized semantic source at one depth as five concrete
closed CAP face currents.  The values are read from the carrier; no role
amplitude is supplied independently. -/
def normalizedCanonicalFaceCells
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) : EulerCAPCellKind → CAPFacePort PhaseScalar :=
  fun kind =>
    let coordinates := reciprocalToClosedCAPCoordinates
      (normalizedSourceAt carrier depth kind)
    closedFaceCurrent (coordinates 0) (coordinates 1)

/-- Normalized recovery makes the concrete face packet independent of the
chosen finite depth. -/
theorem normalizedCanonicalFaceCells_eq_root
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    normalizedCanonicalFaceCells carrier depth =
      fun kind =>
        let coordinates := reciprocalToClosedCAPCoordinates
          (rootSource carrier kind)
        closedFaceCurrent (coordinates 0) (coordinates 1) := by
  funext kind face
  simp only [normalizedCanonicalFaceCells,
    normalizedSourceAt_eq_rootSource]

/-- The positive five-role parent state obtained from the normalized CAP
faces. -/
def normalizedCanonicalParentState
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) : AuthenticatedEulerParentHilbert :=
  authenticatedEulerParentHilbertState
    (normalizedCanonicalFaceCells carrier depth)

/-- The genuine published occurrence lift of the same normalized CAP faces. -/
def normalizedCanonicalOccurrenceState
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) : AuthenticatedEulerOccurrenceHilbert :=
  authenticatedEulerOccurrenceHilbertState
    (fun kind =>
      orientedOccurrenceLift
        (normalizedCanonicalFaceCells carrier depth kind))

/-- Conditional expectation recovers the normalized parent packet exactly. -/
theorem authenticatedOccurrenceP_normalizedCanonicalOccurrenceState
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    authenticatedOccurrenceP
        (normalizedCanonicalOccurrenceState carrier depth) =
      normalizedCanonicalParentState carrier depth := by
  exact authenticatedOccurrenceP_native_orientedLift _

/-- The canonical occurrence lift is already entirely visible to the
block-diagonal occurrence projection. -/
theorem normalizedCanonicalOccurrenceDetail_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    authenticatedOccurrenceDetail
        (normalizedCanonicalOccurrenceState carrier depth) = 0 := by
  exact authenticatedOccurrenceDetail_native_orientedLift _

/-- The positive bulk energy proposed in the first version of the finite
blueprint, specialized to the actual normalized occurrence lift. -/
def normalizedCanonicalOccurrenceBulkEnergy
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) : ℝ :=
  ‖authenticatedOccurrenceDetail
      (normalizedCanonicalOccurrenceState carrier depth)‖ ^ 2

@[simp]
theorem normalizedCanonicalOccurrenceBulkEnergy_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    normalizedCanonicalOccurrenceBulkEnergy carrier depth = 0 := by
  rw [normalizedCanonicalOccurrenceBulkEnergy,
    normalizedCanonicalOccurrenceDetail_eq_zero]
  norm_num

theorem normalizedCanonicalOccurrenceBulkEnergy_nonnegative
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    0 ≤ normalizedCanonicalOccurrenceBulkEnergy carrier depth := by
  exact sq_nonneg _

/-- The phase-5 same-current trace exists alongside the positive occurrence
lift, but it is not measured by the block-diagonal occurrence detail. -/
structure HasNormalizedPhase5OccurrenceAcceptanceData
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : Prop where
  normalizedCarrier : HasNormalizedAllDepthCarrier carrier
  phase5Trace : HasPhase5SameCurrentRoleScaleTrace carrier
  parentRead : ∀ depth,
    authenticatedOccurrenceP
        (normalizedCanonicalOccurrenceState carrier depth) =
      normalizedCanonicalParentState carrier depth
  ordinaryDetailZero : ∀ depth,
    authenticatedOccurrenceDetail
        (normalizedCanonicalOccurrenceState carrier depth) = 0

/-- Closed construction of every item available before a genuinely
cross-role positive connection is introduced. -/
theorem normalizedPhase5OccurrenceAcceptanceData
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    HasNormalizedPhase5OccurrenceAcceptanceData carrier where
  normalizedCarrier := normalizedAllDepthCarrier carrier
  phase5Trace := hasPhase5SameCurrentRoleScaleTrace carrier
  parentRead := authenticatedOccurrenceP_normalizedCanonicalOccurrenceState
    carrier
  ordinaryDetailZero := normalizedCanonicalOccurrenceDetail_eq_zero carrier

/-! ## A finite local countermodel to incidence-only positivity -/

/-- Abstract real form of the five local Euler/Fold roles together with a
positive hierarchy multiplier.  This deliberately contains only the local
algebraic routing used by the corrected packet. -/
structure LocalEulerFoldScaleState where
  mellin : ℝ
  weight : ℝ
  neutral : ℝ
  collar : ℝ
  boundary : ℝ
  multiplier : ℝ
  collar_fold : collar = weight * mellin
  boundary_sum : boundary = neutral + collar
  multiplier_pos : 0 < multiplier

/-- Corrected scale/return Green polynomial on the scalar local model. -/
def LocalEulerFoldScaleState.greenMismatch
    (state : LocalEulerFoldScaleState) : ℝ :=
  2 * state.multiplier * (1 - state.multiplier) * state.collar ^ 2 -
    2 * state.boundary ^ 2

/-- A completely explicit locally legal closed state with expanding
multiplier.  It is a model of the primitive Fold/addition equations, not a
claim about a zero of the classical Xi function. -/
def expandingClosedLocalState : LocalEulerFoldScaleState where
  mellin := -1
  weight := 1
  neutral := 1
  collar := -1
  boundary := 0
  multiplier := 2
  collar_fold := by norm_num
  boundary_sum := by norm_num
  multiplier_pos := by norm_num

@[simp]
theorem expandingClosedLocalState_greenMismatch :
    expandingClosedLocalState.greenMismatch = -4 := by
  norm_num [LocalEulerFoldScaleState.greenMismatch,
    expandingClosedLocalState]

/-- Primitive local Fold/addition legality and positivity of the scale
parameter do not imply nonnegative corrected Green flux. -/
theorem localFoldAddition_does_not_force_greenNonnegative :
    ¬ (∀ state : LocalEulerFoldScaleState,
        0 ≤ state.greenMismatch) := by
  intro hall
  have h := hall expandingClosedLocalState
  rw [expandingClosedLocalState_greenMismatch] at h
  norm_num at h

/-- Even after retaining the already authenticated phase-5 occurrence
certificate, the incidence-only implication remains false: the certificate
contains geometry and refinement ownership but no metric coupling between
the two Euler roles. -/
theorem phase5Certificate_and_localFold_do_not_force_greenNonnegative :
    ¬ (∀ (_certificate :
          HMiddleRoleScaleOccurrenceCertificate
            Phase5RoleScaleOccurrence
            Phase5AuthenticatedOwns
            Phase5OppositePlacedSides
            Phase5StableUnderRefinement),
        ∀ state : LocalEulerFoldScaleState,
          0 ≤ state.greenMismatch) := by
  intro hall
  have h := hall phase5AlgebraicRoleScaleOccurrenceCertificate
    expandingClosedLocalState
  rw [expandingClosedLocalState_greenMismatch] at h
  norm_num at h

/-! ## Exact consequence for the next construction -/

/-- Any successful positive finite Green construction must use data beyond
the existing within-role occurrence detail.  If that zero detail were
identified directly with the corrected coloured boundary, the boundary
would be forced to vanish. -/
theorem correctedBoundary_eq_zero_of_eq_ordinaryOccurrenceBulk
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ)
    (hidentify :
      roleScaleGreenPairing
          (correctedCarrierRoleScaleGreenLocalSystem carrier)
          hMiddleRoleScaleBoundary =
        normalizedCanonicalOccurrenceBulkEnergy carrier depth) :
    roleScaleGreenPairing
        (correctedCarrierRoleScaleGreenLocalSystem carrier)
        hMiddleRoleScaleBoundary = 0 := by
  rw [hidentify, normalizedCanonicalOccurrenceBulkEnergy_eq_zero]

end

end NativeCanonicalEulerPhysicalGreenAcceptance
end AnalyticEEP
end HatHull
end EEPRH
