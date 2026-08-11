import EEPRH.HatHull.AffineGeometry
import EEPRH.HatHull.CAPAPDirectedWords
import EEPRH.HatHull.CAPEEPPhase5CollarConvention

/-!
# The physical H-panel carrier of the middle CAP backtrack

The exact B0/H-panel transcription used by the Hat-QECC reproduction and the
Wave-18b collared transducer assigns the two opposite middle traversals

`[-X,+X]`

to one and the same external-belt `F` occurrence.  This file transcribes the
small finite certificate needed by the EEP Green route:

* source object `infp0-panel-1-H-closed-path-11`;
* physical segment `H-belt-spike-7e9aab0b4de766dca21be0b6`;
* carrier type/orientation/side `(F,2,1)`;
* negative traversal at source slot `1`, local step `4`; and
* positive traversal at source slot `2`, local step `0`.

The endpoints are recorded exactly in `Q(sqrt 3)^2`, not as floating-point
coordinates.  The resulting two-row word is proved to be the formal middle
backtrack already present in `CAPAPDirectedWords`.

This is deliberately a finite physical-panel certificate.  It does not by
itself assert that the B0 panel generates the entire Hat hull or that every
physical collar is classified.  Those stronger statements are not needed to
identify the canonical seam used below.
-/

namespace EEPRH
namespace HatHull
namespace CAPQECCPhysicalHBacktrack

open MetaTile
open CAPAPDirectedWords
open CAPDirectedEdgeCollarAmbiguity
open CAPEEPPhase5CollarConvention

noncomputable section

/-- One exact directed traversal in the reproduced physical B0 panel. -/
structure QECCPanelCarrierStep where
  token : APDirectedEdgeLetter
  start : ExactPoint
  finish : ExactPoint
  sourceObjectId : String
  physicalSegmentId : String
  rootFace : AP.Face
  carrierKind : MetaTile
  carrierOrientation : Fin 6
  carrierAPSlot : Nat
  sourceAPSlot : Nat
  stepIndexInSlot : Nat
  externalBelt : Bool
  deriving DecidableEq

/-- First endpoint of the selected exact physical belt segment. -/
def physicalHMiddleStart : ExactPoint :=
  { x := qroot (-2) 0
    y := qroot 0 (-3) }

/-- Second endpoint of the selected exact physical belt segment. -/
def physicalHMiddleFinish : ExactPoint :=
  { x := qroot (-5 / 2) 0
    y := qroot 0 (-7 / 2) }

/-- Stable source identifier from the exact B0 transcription. -/
def physicalHMiddleSourceObjectId : String :=
  "infp0-panel-1-H-closed-path-11"

/-- Stable undirected segment identifier from the Wave-18b replay. -/
def physicalHMiddleSegmentId : String :=
  "H-belt-spike-7e9aab0b4de766dca21be0b6"

/-- The negative traversal of the physical belt segment. -/
def physicalHMiddleNegativeStep : QECCPanelCarrierStep :=
  { token := negativeLetter 2 0
    start := physicalHMiddleStart
    finish := physicalHMiddleFinish
    sourceObjectId := physicalHMiddleSourceObjectId
    physicalSegmentId := physicalHMiddleSegmentId
    rootFace := 1
    carrierKind := F
    carrierOrientation := 2
    carrierAPSlot := 1
    sourceAPSlot := 1
    stepIndexInSlot := 4
    externalBelt := true }

/-- The immediately following positive traversal of the same segment. -/
def physicalHMiddlePositiveStep : QECCPanelCarrierStep :=
  { token := positiveLetter 2 0
    start := physicalHMiddleFinish
    finish := physicalHMiddleStart
    sourceObjectId := physicalHMiddleSourceObjectId
    physicalSegmentId := physicalHMiddleSegmentId
    rootFace := 1
    carrierKind := F
    carrierOrientation := 2
    carrierAPSlot := 1
    sourceAPSlot := 2
    stepIndexInSlot := 0
    externalBelt := true }

/-- The two consecutive physical traversals, in path order. -/
def physicalHMiddleBacktrack : List QECCPanelCarrierStep :=
  [physicalHMiddleNegativeStep, physicalHMiddlePositiveStep]

/-- Forget the physical carrier while retaining the directed AP word. -/
def physicalHMiddleBacktrackWord : List APDirectedEdgeLetter :=
  physicalHMiddleBacktrack.map QECCPanelCarrierStep.token

/-- The reproduced physical rows carry exactly the formal `[-X,+X]` word. -/
theorem physicalHMiddleBacktrackWord_eq :
    physicalHMiddleBacktrackWord =
      [negativeLetter 2 0, positiveLetter 2 0] := by
  rfl

/-- The physical word is precisely the middle word in the expanded H face. -/
theorem physicalHMiddleBacktrackWord_eq_substitutedH_middle :
    physicalHMiddleBacktrackWord =
      ((substitutedFaceBoundaryWord 1).drop 12).take 2 := by
  rw [physicalHMiddleBacktrackWord_eq,
    substitutedH_middle_backtrack]

/-- Both directions are carried by the same physical metatile occurrence. -/
theorem physicalHMiddle_same_source_object :
    physicalHMiddleNegativeStep.sourceObjectId =
      physicalHMiddlePositiveStep.sourceObjectId := by
  rfl

/-- Both directions are the same undirected physical segment. -/
theorem physicalHMiddle_same_segment :
    physicalHMiddleNegativeStep.physicalSegmentId =
      physicalHMiddlePositiveStep.physicalSegmentId := by
  rfl

/-- The second traversal reverses the exact first traversal endpoints. -/
theorem physicalHMiddle_opposite_endpoints :
    physicalHMiddleNegativeStep.start =
        physicalHMiddlePositiveStep.finish ∧
      physicalHMiddleNegativeStep.finish =
        physicalHMiddlePositiveStep.start := by
  exact ⟨rfl, rfl⟩

/-- The selected physical segment is nondegenerate. -/
theorem physicalHMiddle_endpoints_ne :
    physicalHMiddleStart ≠ physicalHMiddleFinish := by
  intro equality
  have xEquality := congrArg ExactPoint.x equality
  have reEquality := congrArg QuadraticAlgebra.re xEquality
  norm_num [physicalHMiddleStart, physicalHMiddleFinish, qroot] at reEquality

/-- Both traversals use the same external-belt F carrier and AP side. -/
theorem physicalHMiddle_same_F_carrier :
    physicalHMiddleNegativeStep.carrierKind = F ∧
      physicalHMiddlePositiveStep.carrierKind = F ∧
      physicalHMiddleNegativeStep.carrierOrientation = 2 ∧
      physicalHMiddlePositiveStep.carrierOrientation = 2 ∧
      physicalHMiddleNegativeStep.carrierAPSlot = 1 ∧
      physicalHMiddlePositiveStep.carrierAPSlot = 1 ∧
      physicalHMiddleNegativeStep.externalBelt = true ∧
      physicalHMiddlePositiveStep.externalBelt = true := by
  decide

/--
The physical carrier agrees with the positive placement data selected by the
phase-5 convention.  The reverse traversal needs no second physical tile: it
is the opposite orientation of this same side.
-/
theorem physicalHMiddle_matches_phase5_positive_owner :
    physicalHMiddleNegativeStep.carrierKind =
        phase5EEPHMiddleCollarConvention.positivePlacement.kind ∧
      physicalHMiddleNegativeStep.carrierOrientation =
        phase5EEPHMiddleCollarConvention.positivePlacement.orientation ∧
      physicalHMiddleNegativeStep.carrierAPSlot =
        phase5EEPHMiddleCollarConvention.positiveStep := by
  decide

/-- The physical backtrack vanishes after forgetting order. -/
theorem physicalHMiddleBacktrack_abelianizes_zero
    (edge : AP.Edge) :
    abelianizeDirectedWord physicalHMiddleBacktrackWord edge = 0 := by
  rw [physicalHMiddleBacktrackWord_eq]
  exact substitutedH_middle_backtrack_abelianizes_zero edge

/--
The complete finite certificate consumed by the physical Green crosswalk.
It states same-owner, same-segment, opposite traversal and exact AP-word
agreement without introducing a spectral parameter or analytic premise.
-/
structure QECCPhysicalHMiddleBacktrackCertificate : Prop where
  wordAgreement :
    physicalHMiddleBacktrackWord =
      ((substitutedFaceBoundaryWord 1).drop 12).take 2
  sameOwner :
    physicalHMiddleNegativeStep.sourceObjectId =
      physicalHMiddlePositiveStep.sourceObjectId
  sameSegment :
    physicalHMiddleNegativeStep.physicalSegmentId =
      physicalHMiddlePositiveStep.physicalSegmentId
  oppositeEndpoints :
    physicalHMiddleNegativeStep.start =
        physicalHMiddlePositiveStep.finish ∧
      physicalHMiddleNegativeStep.finish =
        physicalHMiddlePositiveStep.start
  nondegenerate : physicalHMiddleStart ≠ physicalHMiddleFinish
  phase5PositiveOwner :
    physicalHMiddleNegativeStep.carrierKind =
        phase5EEPHMiddleCollarConvention.positivePlacement.kind ∧
      physicalHMiddleNegativeStep.carrierOrientation =
        phase5EEPHMiddleCollarConvention.positivePlacement.orientation ∧
      physicalHMiddleNegativeStep.carrierAPSlot =
        phase5EEPHMiddleCollarConvention.positiveStep

/-- The exact reproduced B0/H rows inhabit the finite certificate. -/
theorem qecCPhysicalHMiddleBacktrackCertificate :
    QECCPhysicalHMiddleBacktrackCertificate where
  wordAgreement := physicalHMiddleBacktrackWord_eq_substitutedH_middle
  sameOwner := physicalHMiddle_same_source_object
  sameSegment := physicalHMiddle_same_segment
  oppositeEndpoints := physicalHMiddle_opposite_endpoints
  nondegenerate := physicalHMiddle_endpoints_ne
  phase5PositiveOwner := physicalHMiddle_matches_phase5_positive_owner

end

end CAPQECCPhysicalHBacktrack
end HatHull
end EEPRH
