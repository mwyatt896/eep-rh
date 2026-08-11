import EEPRH.HatHull.CAPEEPPhase5CollarConvention
import EEPRH.HatHull.CAPDirectedEdgePairRefinement
import EEPRH.AnalyticEEP.NativeCanonicalEulerRoleScaleColouredOccurrenceGreen

/-!
# The phase-5 algebraic collar bridge

This file joins three finite constructions which were previously checked in
separate modules:

* the phase-5 EEP convention owns the two missing opposite `X` sides;
* the exact pointed-polygon pair recurrence preserves an `F/H` `X` contact at
  every refinement depth; and
* the role/scale-coloured AP boundary distinguishes the positive scale side
  from the negative boundary-return side.

The resulting certificate is unconditional and contains no Mellin zero,
critical-line, passivity, or RH premise.  It is deliberately called an
*algebraic pointed-polygon* certificate: the current project still has no
theorem identifying this pair with a border-forcing physical Hat/fractile
collar.  That semantic realization is not silently added here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerPhase5AlgebraicCollarBridge

open CAPAPDirectedWords
open CAPPlacementInterpreter
open CAPDirectedEdgeCollarAmbiguity
open CAPDirectedEdgePairRefinement
open CAPEEPPhase5CollarConvention
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen

noncomputable section

/-- One of the two exact pointed-polygon sides chosen at the phase-5 seam. -/
structure Phase5RoleScaleOccurrence where
  role : RoleScaleSeamRole
  placement : CAPPlacedMeta
  step : ℕ
  deriving DecidableEq

/-- The positive `X` occurrence, read as the hierarchy-scale trace. -/
def phase5ScaleOccurrence : Phase5RoleScaleOccurrence :=
  { role := .scale
    placement := phase5EEPHMiddleCollarConvention.positivePlacement
    step := phase5EEPHMiddleCollarConvention.positiveStep }

/-- The negative `X` occurrence, read as the boundary-return trace. -/
def phase5BoundaryReturnOccurrence : Phase5RoleScaleOccurrence :=
  { role := .boundaryReturn
    placement := phase5EEPHMiddleCollarConvention.reversePlacement
    step := phase5EEPHMiddleCollarConvention.reverseStep }

/-- Exact ownership of a directed AP letter by one selected occurrence. -/
def Phase5AuthenticatedOwns
    (occurrence : Phase5RoleScaleOccurrence)
    (role : RoleScaleSeamRole)
    (letter : APDirectedEdgeLetter) : Prop :=
  (role = .scale ∧
      occurrence = phase5ScaleOccurrence ∧
      letter = positiveLetter 2 0 ∧
      capPlacedElementarySide? occurrence.placement occurrence.step =
        some hMiddlePositiveSide) ∨
    (role = .boundaryReturn ∧
      occurrence = phase5BoundaryReturnOccurrence ∧
      letter = negativeLetter 2 0 ∧
      capPlacedElementarySide? occurrence.placement occurrence.step =
        some hMiddleReverseSide)

/-- The selected occurrences are the two opposite traversals of one side. -/
def Phase5OppositePlacedSides
    (positive reverse : Phase5RoleScaleOccurrence) : Prop :=
  positive = phase5ScaleOccurrence ∧
    reverse = phase5BoundaryReturnOccurrence ∧
    capPlacedElementarySidesOpposite
      hMiddlePositiveSide hMiddleReverseSide = true

/-- Algebraic stability means that the selected phase-5 pointed pair retains
an exact `X` contact at every depth of its ultimately periodic recurrence. -/
def Phase5StableUnderRefinement
    (occurrence : Phase5RoleScaleOccurrence)
    (role : RoleScaleSeamRole) : Prop :=
  ((occurrence = phase5ScaleOccurrence ∧ role = .scale) ∨
      (occurrence = phase5BoundaryReturnOccurrence ∧
        role = .boundaryReturn)) ∧
    ∀ depth : ℕ,
      capPointedPairHasEdge
        (hMiddleRecurrentOrbit .orientation5 depth).toPointedPair 2 = true

/-- The scale owner carries the exact positive `X` side. -/
theorem phase5ScaleOccurrence_owns_positiveX :
    Phase5AuthenticatedOwns phase5ScaleOccurrence .scale
      (positiveLetter 2 0) := by
  left
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact phase5Convention_positiveSide

/-- The return owner carries the exact negative `X` side. -/
theorem phase5BoundaryReturnOccurrence_owns_negativeX :
    Phase5AuthenticatedOwns phase5BoundaryReturnOccurrence .boundaryReturn
      (negativeLetter 2 0) := by
  right
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact phase5Convention_reverseSide

/-- The two chosen sides coincide with opposite traversal. -/
theorem phase5Occurrences_opposite :
    Phase5OppositePlacedSides
      phase5ScaleOccurrence phase5BoundaryReturnOccurrence := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- The scale-coloured side persists along the exact phase-5 pair orbit. -/
theorem phase5ScaleOccurrence_stable :
    Phase5StableUnderRefinement phase5ScaleOccurrence .scale := by
  refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
  intro depth
  exact hMiddleRecurrentOrbit_has_X_contact .orientation5 depth

/-- The oppositely oriented return side persists along that same pair orbit. -/
theorem phase5BoundaryReturnOccurrence_stable :
    Phase5StableUnderRefinement
      phase5BoundaryReturnOccurrence .boundaryReturn := by
  refine ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
  intro depth
  exact hMiddleRecurrentOrbit_has_X_contact .orientation5 depth

/--
The formerly abstract role/scale ownership interface is inhabited on the
exact phase-5 algebraic pointed-polygon carrier.

This theorem does not upgrade the pair to the physical Hat hull or to the
contracted five-letter fractile edge system.
-/
def phase5AlgebraicRoleScaleOccurrenceCertificate :
    HMiddleRoleScaleOccurrenceCertificate
      Phase5RoleScaleOccurrence
      Phase5AuthenticatedOwns
      Phase5OppositePlacedSides
      Phase5StableUnderRefinement where
  scaleOccurrence := phase5ScaleOccurrence
  boundaryReturnOccurrence := phase5BoundaryReturnOccurrence
  scaleOwnsPositiveX := phase5ScaleOccurrence_owns_positiveX
  boundaryReturnOwnsNegativeX :=
    phase5BoundaryReturnOccurrence_owns_negativeX
  sidesOpposite := phase5Occurrences_opposite
  scaleStable := phase5ScaleOccurrence_stable
  boundaryReturnStable := phase5BoundaryReturnOccurrence_stable

end

end NativeCanonicalEulerPhase5AlgebraicCollarBridge
end AnalyticEEP
end HatHull
end EEPRH
