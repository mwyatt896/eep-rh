import EEPRH.AnalyticEEP.NativeCanonicalEulerPhase5AlgebraicCollarBridge
import EEPRH.AnalyticEEP.NativeCanonicalEulerNormalizedTileCarrier

/-!
# The canonical Euler current on the phase-5 role/scale occurrences

The phase-5 bridge previously authenticated the algebraic pointed-polygon
owners without assigning arithmetic values to them.  This file performs that
assignment from the normalized canonical carrier itself.  At every hierarchy
depth the scale occurrence reads the corrected Fold collar and the return
occurrence reads the completed exterior boundary.  Normalized recovery proves
that both readings are invariant under refinement.

This closes the algebraic same-current typing problem.  It still makes no
claim that the pointed-polygon pair is a physical Hat/fractile collar and no
claim that its signed Green pairing is nonnegative.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerPhase5SameCurrentTrace

open NativeCanonicalEulerTileCarrier
open NativeCanonicalEulerNormalizedTileCarrier
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
open NativeCanonicalEulerPhase5AlgebraicCollarBridge
open NativeEulerCAPTileFirstLedger
open NativeEulerCAPTileFirst
open NativeEulerCAPAugmentedSignedGreen
open NativeSpectralHatCoupling
open NativeSpectralEulerHalfPlane

noncomputable section

/-- The phase-5 pointed-polygon owner selected by a role. -/
def phase5OccurrenceForRole :
    RoleScaleSeamRole → Phase5RoleScaleOccurrence
  | .scale => phase5ScaleOccurrence
  | .boundaryReturn => phase5BoundaryReturnOccurrence

/-- The normalized source value read by a role at one finite hierarchy
depth. -/
def phase5RoleScaleSourceAt
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) : RoleScaleSeamRole → PhaseScalar
  | .scale => normalizedSourceAt carrier depth collarCell 1
  | .boundaryReturn => normalizedSourceAt carrier depth boundaryCell 0

/-- Faithful Hilbert realization of that same role value. -/
def phase5RoleScaleModeAt
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ)
    (role : RoleScaleSeamRole) : SpectralHatHilbert :=
  traceMode (phase5RoleScaleSourceAt carrier depth role)

@[simp]
theorem phase5RoleScaleSourceAt_scale
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    phase5RoleScaleSourceAt carrier depth .scale =
      carrierCollarSource carrier := by
  change normalizedSourceAt carrier depth collarCell 1 =
    rootSource carrier collarCell 1
  rw [normalizedSourceAt_eq_rootSource]

@[simp]
theorem phase5RoleScaleSourceAt_boundaryReturn
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    phase5RoleScaleSourceAt carrier depth .boundaryReturn =
      carrierBoundarySource carrier := by
  change normalizedSourceAt carrier depth boundaryCell 0 =
    rootSource carrier boundaryCell 0
  rw [normalizedSourceAt_eq_rootSource]

@[simp]
theorem phase5RoleScaleModeAt_scale
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    phase5RoleScaleModeAt carrier depth .scale =
      carrierCollarMode carrier := by
  simp [phase5RoleScaleModeAt, carrierCollarMode]

@[simp]
theorem phase5RoleScaleModeAt_boundaryReturn
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    phase5RoleScaleModeAt carrier depth .boundaryReturn =
      carrierBoundaryReturnMode carrier := by
  simp [phase5RoleScaleModeAt, carrierBoundaryReturnMode]

/-- Normalized role values are exactly invariant under one further
refinement step. -/
theorem phase5RoleScaleSourceAt_succ
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ)
    (role : RoleScaleSeamRole) :
    phase5RoleScaleSourceAt carrier (depth + 1) role =
      phase5RoleScaleSourceAt carrier depth role := by
  cases role <;> simp

/-- The corresponding faithful Hilbert modes are refinement-invariant. -/
theorem phase5RoleScaleModeAt_succ
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ)
    (role : RoleScaleSeamRole) :
    phase5RoleScaleModeAt carrier (depth + 1) role =
      phase5RoleScaleModeAt carrier depth role := by
  rw [phase5RoleScaleModeAt, phase5RoleScaleModeAt,
    phase5RoleScaleSourceAt_succ]

/-- The owner selected by each role is stable along the exact phase-5
pointed-polygon recurrence. -/
theorem phase5OccurrenceForRole_stable
    (role : RoleScaleSeamRole) :
    Phase5StableUnderRefinement
      (phase5OccurrenceForRole role) role := by
  cases role
  · exact phase5ScaleOccurrence_stable
  · exact phase5BoundaryReturnOccurrence_stable

/-- One proposition-valued certificate that arithmetic source, Hilbert mode,
occurrence owner, and refinement address all refer to the same corrected
carrier. -/
structure HasPhase5SameCurrentRoleScaleTrace
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : Prop where
  sourceInvariant :
    ∀ depth role,
      phase5RoleScaleSourceAt carrier (depth + 1) role =
        phase5RoleScaleSourceAt carrier depth role
  modeInvariant :
    ∀ depth role,
      phase5RoleScaleModeAt carrier (depth + 1) role =
        phase5RoleScaleModeAt carrier depth role
  occurrenceStable :
    ∀ role,
      Phase5StableUnderRefinement
        (phase5OccurrenceForRole role) role
  scaleRead :
    ∀ depth,
      phase5RoleScaleModeAt carrier depth .scale =
        carrierCollarMode carrier
  returnRead :
    ∀ depth,
      phase5RoleScaleModeAt carrier depth .boundaryReturn =
        carrierBoundaryReturnMode carrier

/-- Closed construction of the complete algebraic same-current trace. -/
theorem hasPhase5SameCurrentRoleScaleTrace
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    HasPhase5SameCurrentRoleScaleTrace carrier where
  sourceInvariant := phase5RoleScaleSourceAt_succ carrier
  modeInvariant := phase5RoleScaleModeAt_succ carrier
  occurrenceStable := phase5OccurrenceForRole_stable
  scaleRead := phase5RoleScaleModeAt_scale carrier
  returnRead := phase5RoleScaleModeAt_boundaryReturn carrier

end

end NativeCanonicalEulerPhase5SameCurrentTrace
end AnalyticEEP
end HatHull
end EEPRH
