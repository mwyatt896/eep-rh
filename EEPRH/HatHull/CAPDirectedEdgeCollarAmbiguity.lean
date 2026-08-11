import EEPRH.HatHull.CAPPlacementInterpreter
import EEPRH.HatHull.CAPPointedPatchTower

/-!
# Exact CAP collar-edge geometry and its irreducible phase ambiguity

This module formalizes the strongest source-only continuation of the finite
directed-edge audit.  It uses only the authenticated CAP boundary words,
exact `CAPCoeff` arithmetic, and the official twenty-nine-placement patch.

For the middle out-and-back `X` segment in the contextual `H` boundary, it
proves three separate facts.

* The proposed positive-side `F` placement carries the exact directed edge
  and is the unique fitting placement with five other sides supported by the
  official patch.
* The reverse side has three distinct `H` presentations with the same exact
  unlabelled polygon boundary.  Their typed boundaries and control points are
  different, so coordinates alone cannot choose the AP phase.
* The positive candidate is not one of the canonical one-step `H` children.
  It may be refined as an intrinsic pointed `F` root, but that does not give
  it a canonical address in an enforced `H` collar.

The final structure is deliberately parameterized by external semantic
predicates.  It records the smallest missing interface, but this file does
not define those predicates from geometry and does not construct a value of
the structure.

The authors' separate Hat validation archive does not close that interface.
Its `matching.py:26-54` labels individual Hats by affine-neighbour tests, while
the four `X` checks at lines `173-227` retain two transform alternatives and
non-singleton allowed label sets.  There is also no authenticated map from
the extra CAP placement below to a validation-archive base-Hat transform;
`CAPDisplacementDerivation.lean:26-40` explicitly distinguishes the original
straight-outline affine placements from CAP placements.  These facts are
documented with archive hashes and realized alternative counts in
`audit/11_CAP_DIRECTED_EDGE_CERTIFICATE_WORK.md`, section 6.3.
-/

namespace EEPRH
namespace HatHull
namespace CAPDirectedEdgeCollarAmbiguity

open MetaTile
open CAPReturnFourierModule
open CAPControlPointSource
open CAPDisplacementDerivation
open CAPSourceDisplacementTable
open CAPPlacementInterpreter
open CAPPointedPatchTower

noncomputable section

/-! ## Elementary placed sides in exact coefficient coordinates -/

/-- One AP-typed elementary side of an exactly placed CAP metatile. -/
structure CAPPlacedElementarySide where
  edge : AP.Edge
  start : CAPCoeff
  finish : CAPCoeff
  deriving DecidableEq

/--
The placed coefficient at a natural-number boundary index.  For indices past
the boundary length, `List.take` leaves this at the terminal vertex; callers
which need a side use `capPlacedElementarySide?`, which checks the index.
-/
def capPlacedBoundaryVertexAt
    (placed : CAPPlacedMeta)
    (index : ℕ) : CAPCoeff :=
  placed.apply
    ((((capFigureBoundarySteps placed.kind).take index).map
      capFigureBoundaryStepCoefficient).sum)

/-- Read one elementary placed side, retaining its AP edge type. -/
def capPlacedElementarySide?
    (placed : CAPPlacedMeta)
    (index : ℕ) : Option CAPPlacedElementarySide := do
  let step ← (capFigureBoundarySteps placed.kind)[index]?
  pure
    { edge := step.1
      start := capPlacedBoundaryVertexAt placed index
      finish := capPlacedBoundaryVertexAt placed (index + 1) }

/-- Complete elementary side ledger of one exact placement. -/
def capPlacedElementarySides
    (placed : CAPPlacedMeta) : List CAPPlacedElementarySide :=
  (List.range (capFigureBoundarySteps placed.kind).length).filterMap
    (capPlacedElementarySide? placed)

/-- Two typed sides coincide geometrically, allowing opposite traversal. -/
def capPlacedElementarySidesCoincide
    (left right : CAPPlacedElementarySide) : Bool :=
  decide
    (left.edge = right.edge ∧
      ((left.start = right.start ∧ left.finish = right.finish) ∨
       (left.start = right.finish ∧ left.finish = right.start)))

/-- The complete typed elementary-side ledger of the official CAP patch. -/
def officialCAPElementarySides : List CAPPlacedElementarySide :=
  officialCAPPatch.flatMap capPlacedElementarySides

/-- Whether an exact typed side occurs in the official patch. -/
def capOfficialPatchSupportsSide
    (side : CAPPlacedElementarySide) : Bool :=
  officialCAPElementarySides.any
    (capPlacedElementarySidesCoincide side)

/-- Number of a placement's sides supported by exact typed patch incidence. -/
def capOfficialPatchSupportScore
    (placed : CAPPlacedMeta) : ℕ :=
  ((capPlacedElementarySides placed).filter
    capOfficialPatchSupportsSide).length

/-! ## The missing middle backtrack and its positive `F` candidate -/

/-- Initial endpoint of the missing positive `X` traversal. -/
def hMiddleBacktrackStart : CAPCoeff :=
  capMk 3 (-6) (-1) 1

/-- Terminal endpoint of the missing positive `X` traversal. -/
def hMiddleBacktrackFinish : CAPCoeff :=
  capMk 4 (-6) (-1) 1

/-- The exact positive directed side which is absent from the 29-tile patch. -/
def hMiddlePositiveSide : CAPPlacedElementarySide :=
  { edge := 2
    start := hMiddleBacktrackStart
    finish := hMiddleBacktrackFinish }

/-- The same geometric side with the reverse traversal. -/
def hMiddleReverseSide : CAPPlacedElementarySide :=
  { edge := 2
    start := hMiddleBacktrackFinish
    finish := hMiddleBacktrackStart }

/-- The strongest coordinate-derived positive-side collar candidate. -/
def hMiddlePositiveCandidate : CAPPlacedMeta :=
  { kind := F
    orientation := 2
    translation := capMk 5 (-8) (-1) 1 }

/-- The candidate's local side `1` is exactly the missing `p -> q` edge. -/
theorem hMiddlePositiveCandidate_step_one :
    capPlacedElementarySide? hMiddlePositiveCandidate 1 =
      some hMiddlePositiveSide := by
  native_decide

/-- The missing positive segment has the exact global spatial orientation `0`. -/
theorem hMiddleBacktrack_globalVector_orientation_zero :
    hMiddleBacktrackFinish - hMiddleBacktrackStart =
      capFigureBoundaryStepCoefficient (2, 0) := by
  native_decide

/-- Neither traversal of the missing side occurs in the official patch. -/
theorem hMiddleBacktrack_absent_from_official_patch :
    capOfficialPatchSupportsSide hMiddlePositiveSide = false ∧
      capOfficialPatchSupportsSide hMiddleReverseSide = false := by
  native_decide

/-! ## Exact finite support ledger and uniqueness -/

/-- A natural-number address of one elementary side in the official patch. -/
structure CAPElementarySideAddress where
  placement : ℕ
  step : ℕ
  deriving DecidableEq

/-- Every official elementary side paired with its exact finite address. -/
def officialCAPElementarySideLedger :
    List (CAPElementarySideAddress × CAPPlacedElementarySide) :=
  officialCAPPatch.zipIdx.flatMap fun placedEntry =>
    (capPlacedElementarySides placedEntry.1).zipIdx.map fun sideEntry =>
      ({ placement := placedEntry.2
         step := sideEntry.2 }, sideEntry.1)

/-- The 29 official placements expose exactly 247 elementary side records. -/
theorem officialCAPElementarySideLedger_length :
    officialCAPElementarySideLedger.length = 247 := by
  native_decide

/-- All official addresses coinciding with a given typed side. -/
def capOfficialMatchingSideAddresses
    (side : CAPPlacedElementarySide) : List CAPElementarySideAddress :=
  (officialCAPElementarySideLedger.filter fun entry =>
    capPlacedElementarySidesCoincide side entry.2).map Prod.fst

/-- Exact same-type coincidence specifically with opposite traversal. -/
def capPlacedElementarySidesOpposite
    (left right : CAPPlacedElementarySide) : Bool :=
  decide
    (left.edge = right.edge ∧
      left.start = right.finish ∧ left.finish = right.start)

/-- Official addresses matching a side specifically in reverse direction. -/
def capOfficialOppositeSideAddresses
    (side : CAPPlacedElementarySide) : List CAPElementarySideAddress :=
  (officialCAPElementarySideLedger.filter fun entry =>
    capPlacedElementarySidesOpposite side entry.2).map Prod.fst

/-- Supported local sides retaining the stronger opposite-traversal test. -/
def capOfficialOppositeSupportLedger
    (placed : CAPPlacedMeta) :
    List (ℕ × List CAPElementarySideAddress) :=
  (capPlacedElementarySides placed).zipIdx.filterMap fun entry =>
    let addresses := capOfficialOppositeSideAddresses entry.1
    if addresses.isEmpty then none else some (entry.2, addresses)

/--
Supported local sides of a placement together with every exact official
address that supports them.
-/
def capOfficialSupportLedger
    (placed : CAPPlacedMeta) :
    List (ℕ × List CAPElementarySideAddress) :=
  (capPlacedElementarySides placed).zipIdx.filterMap fun entry =>
    let addresses := capOfficialMatchingSideAddresses entry.1
    if addresses.isEmpty then none else some (entry.2, addresses)

/--
The five further exact contacts of the candidate.  Every listed official
side traverses the common segment in the opposite direction.
-/
theorem hMiddlePositiveCandidate_support_ledger :
    capOfficialSupportLedger hMiddlePositiveCandidate =
      [(2, [{ placement := 26, step := 1 }]),
       (3, [{ placement := 26, step := 0 }]),
       (4, [{ placement := 16, step := 5 }]),
       (5, [{ placement := 15, step := 6 }]),
       (6, [{ placement := 14, step := 5 }])] := by
  native_decide

/-- Every one of the five listed support contacts has opposite traversal. -/
theorem hMiddlePositiveCandidate_opposite_support_ledger :
    capOfficialOppositeSupportLedger hMiddlePositiveCandidate =
      [(2, [{ placement := 26, step := 1 }]),
       (3, [{ placement := 26, step := 0 }]),
       (4, [{ placement := 16, step := 5 }]),
       (5, [{ placement := 15, step := 6 }]),
       (6, [{ placement := 14, step := 5 }])] := by
  native_decide

/-- The candidate has exactly five other sides supported by the patch. -/
theorem hMiddlePositiveCandidate_supportScore :
    capOfficialPatchSupportScore hMiddlePositiveCandidate = 5 := by
  native_decide

/-- The four CAP metatile kinds in source order. -/
def capMetatileKinds : List MetaTile :=
  [H, T, P, F]

/--
Align one local side with a requested directed target when both the AP type
and exact displacement agree.
-/
def alignCAPElementarySide?
    (kind : MetaTile)
    (orientation : Fin 6)
    (localStep : ℕ)
    (target : CAPPlacedElementarySide) : Option CAPPlacedMeta := do
  let localSide ← capPlacedElementarySide?
    { kind := kind
      orientation := orientation
      translation := 0 }
    localStep
  if localSide.edge = target.edge ∧
      localSide.finish - localSide.start = target.finish - target.start then
    pure
      { kind := kind
        orientation := orientation
        translation := target.start - localSide.start }
  else
    none

/--
All exact placements obtained by aligning an elementary source side with
either traversal of the missing segment.  This is finite because kind,
orientation, local side, and direction are all finite source data.
-/
def hMiddleBacktrackFittingPlacements : List CAPPlacedMeta :=
  capMetatileKinds.flatMap fun kind =>
    capOrientations.flatMap fun orientation =>
      (List.range (capFigureBoundarySteps kind).length).flatMap fun step =>
        [hMiddlePositiveSide, hMiddleReverseSide].filterMap
          (alignCAPElementarySide? kind orientation step)

/-- Exactly 28 source placements can carry one of the two traversals. -/
theorem hMiddleBacktrackFittingPlacements_length :
    hMiddleBacktrackFittingPlacements.length = 28 := by
  native_decide

/-- The 28 fitting records are genuinely distinct placements. -/
theorem hMiddleBacktrackFittingPlacements_nodup :
    hMiddleBacktrackFittingPlacements.Nodup := by
  native_decide

/-- Exact support-score distribution of the 28 fitting placements. -/
theorem hMiddleBacktrack_supportScore_distribution :
    ((hMiddleBacktrackFittingPlacements.filter fun placed =>
          capOfficialPatchSupportScore placed = 5).length,
      (hMiddleBacktrackFittingPlacements.filter fun placed =>
          capOfficialPatchSupportScore placed = 3).length,
      (hMiddleBacktrackFittingPlacements.filter fun placed =>
          capOfficialPatchSupportScore placed = 2).length,
      (hMiddleBacktrackFittingPlacements.filter fun placed =>
          capOfficialPatchSupportScore placed = 1).length,
      (hMiddleBacktrackFittingPlacements.filter fun placed =>
          capOfficialPatchSupportScore placed = 0).length) =
      (1, 1, 2, 8, 16) := by
  native_decide

/-- The score-five filter contains exactly the proposed `F/o2` candidate. -/
theorem hMiddlePositiveCandidate_unique_score_five :
    hMiddleBacktrackFittingPlacements.filter
        (fun placed => capOfficialPatchSupportScore placed = 5) =
      [hMiddlePositiveCandidate] := by
  native_decide

/--
Geometry therefore characterizes the candidate uniquely *inside the finite
fitting ledger*.  No claim that maximum support defines collar membership is
made here.
-/
theorem hMiddlePositiveCandidate_unique_of_fitting_of_score_five
    (placed : CAPPlacedMeta)
    (hfit : placed ∈ hMiddleBacktrackFittingPlacements)
    (hscore : capOfficialPatchSupportScore placed = 5) :
    placed = hMiddlePositiveCandidate := by
  have hmem :
      placed ∈
        hMiddleBacktrackFittingPlacements.filter
          (fun candidate => capOfficialPatchSupportScore candidate = 5) :=
    List.mem_filter.mpr ⟨hfit, by simp [hscore]⟩
  rw [hMiddlePositiveCandidate_unique_score_five] at hmem
  simpa using hmem

/-! ## The exact three-phase reverse-side ambiguity -/

/-- First AP phase of the geometrically identical reverse-side `H`. -/
def hMiddleReverseHPhase5 : CAPPlacedMeta :=
  { kind := H
    orientation := 5
    translation := capMk 2 (-3) 1 (-2) }

/-- Second AP phase of the geometrically identical reverse-side `H`. -/
def hMiddleReverseHPhase3 : CAPPlacedMeta :=
  { kind := H
    orientation := 3
    translation := capMk 4 (-6) 0 (-2) }

/-- Third AP phase of the geometrically identical reverse-side `H`. -/
def hMiddleReverseHPhase1 : CAPPlacedMeta :=
  { kind := H
    orientation := 1
    translation := capMk 3 (-6) (-1) 1 }

/-- The three genuinely different AP phase choices. -/
inductive HMiddleReversePhase where
  | orientation5
  | orientation3
  | orientation1
  deriving DecidableEq

instance : Fintype HMiddleReversePhase where
  elems :=
    {.orientation5, .orientation3, .orientation1}
  complete phase := by
    cases phase <;> simp

/-- Exact placed `H` selected by a reverse-side phase. -/
def HMiddleReversePhase.placed :
    HMiddleReversePhase → CAPPlacedMeta
  | .orientation5 => hMiddleReverseHPhase5
  | .orientation3 => hMiddleReverseHPhase3
  | .orientation1 => hMiddleReverseHPhase1

/-- Local elementary step carrying `q -> p` in each phase. -/
def HMiddleReversePhase.localStep :
    HMiddleReversePhase → ℕ
  | .orientation5 => 2
  | .orientation3 => 5
  | .orientation1 => 8

/-- Every one of the three phase choices realizes the exact reverse edge. -/
theorem hMiddleReversePhase_realizes_reverseSide
    (phase : HMiddleReversePhase) :
    capPlacedElementarySide? phase.placed phase.localStep =
      some hMiddleReverseSide := by
  cases phase <;> native_decide

/-- The three phase presentations are pairwise distinct as placed data. -/
theorem hMiddleReverseHPhases_pairwise_ne :
    hMiddleReverseHPhase5 ≠ hMiddleReverseHPhase3 ∧
      hMiddleReverseHPhase5 ≠ hMiddleReverseHPhase1 ∧
      hMiddleReverseHPhase3 ≠ hMiddleReverseHPhase1 := by
  native_decide

/-- Boundary vertices after forgetting all AP edge labels. -/
def capPlacedBoundaryVertexCycle
    (placed : CAPPlacedMeta) : List CAPCoeff :=
  (List.range (capFigureBoundarySteps placed.kind).length).map
    (capPlacedBoundaryVertexAt placed)

/-- Directed geometric boundary segments after forgetting AP edge labels. -/
def capPlacedGeometricBoundarySegments
    (placed : CAPPlacedMeta) : List (CAPCoeff × CAPCoeff) :=
  (capPlacedElementarySides placed).map fun side =>
    (side.start, side.finish)

/-- Geometric boundary segment set after forgetting AP labels. -/
def capPlacedGeometricBoundarySegmentSet
    (placed : CAPPlacedMeta) : Finset (CAPCoeff × CAPCoeff) :=
  (capPlacedGeometricBoundarySegments placed).toFinset

/-- AP-typed boundary segment set of a placement. -/
def capPlacedTypedBoundarySegmentSet
    (placed : CAPPlacedMeta) : Finset CAPPlacedElementarySide :=
  (capPlacedElementarySides placed).toFinset

/--
The phase-3 and phase-1 vertex cycles are exact cyclic shifts of phase 5.
This is stronger than equality after real embedding or drawing tolerance.
-/
theorem hMiddleReverseH_vertexCycles_rotate :
    capPlacedBoundaryVertexCycle hMiddleReverseHPhase3 =
        (capPlacedBoundaryVertexCycle hMiddleReverseHPhase5).rotate 6 ∧
      capPlacedBoundaryVertexCycle hMiddleReverseHPhase1 =
        (capPlacedBoundaryVertexCycle hMiddleReverseHPhase5).rotate 3 := by
  native_decide

/-- The full unlabelled polygon boundary is identical in all three phases. -/
theorem hMiddleReverseH_geometricBoundarySegmentSets_eq :
    capPlacedGeometricBoundarySegmentSet hMiddleReverseHPhase5 =
        capPlacedGeometricBoundarySegmentSet hMiddleReverseHPhase3 ∧
      capPlacedGeometricBoundarySegmentSet hMiddleReverseHPhase5 =
        capPlacedGeometricBoundarySegmentSet hMiddleReverseHPhase1 := by
  native_decide

/-- The AP-typed boundary ledgers are nevertheless pairwise different. -/
theorem hMiddleReverseH_typedBoundarySegmentSets_pairwise_ne :
    capPlacedTypedBoundarySegmentSet hMiddleReverseHPhase5 ≠
        capPlacedTypedBoundarySegmentSet hMiddleReverseHPhase3 ∧
      capPlacedTypedBoundarySegmentSet hMiddleReverseHPhase5 ≠
        capPlacedTypedBoundarySegmentSet hMiddleReverseHPhase1 ∧
      capPlacedTypedBoundarySegmentSet hMiddleReverseHPhase3 ≠
        capPlacedTypedBoundarySegmentSet hMiddleReverseHPhase1 := by
  native_decide

/-! ## Control points and the honest refinement boundary -/

/--
Control-point coefficient belonging to an exact marked-corner placement.
The formula is the coefficient form of the authenticated reference control
offset used by the pointed CAP tower.
-/
def capPlacedMetaControlPoint
    (placed : CAPPlacedMeta) : CAPCoeff :=
  placed.translation +
    rotateCAPCoefficient placed.orientation
      (capPhi * normalizedControlIndex placed.kind)

/-- Convert a marked-corner placement into an intrinsic pointed root. -/
def capPlacedMetaToPointedTile
    (placed : CAPPlacedMeta) : CAPPointedTile :=
  { kind := placed.kind
    orientation := placed.orientation
    controlPoint := capPlacedMetaControlPoint placed }

/-- Exact candidate control point from the source control offset. -/
theorem hMiddlePositiveCandidate_controlPoint :
    capPlacedMetaControlPoint hMiddlePositiveCandidate =
      capMk 6 (-9) (-2) 2 := by
  native_decide

/-- Exact, pairwise different control points of the three `H` phases. -/
theorem hMiddleReverseH_controlPoints :
    capPlacedMetaControlPoint hMiddleReverseHPhase5 =
        capMk 3 (-4) 1 (-2) ∧
      capPlacedMetaControlPoint hMiddleReverseHPhase3 =
        capMk 4 (-6) (-1) (-1) ∧
      capPlacedMetaControlPoint hMiddleReverseHPhase1 =
        capMk 2 (-5) 0 0 := by
  native_decide

/-- The identical unlabelled `H` support carries three distinct control points. -/
theorem hMiddleReverseH_controlPoints_pairwise_ne :
    capPlacedMetaControlPoint hMiddleReverseHPhase5 ≠
        capPlacedMetaControlPoint hMiddleReverseHPhase3 ∧
      capPlacedMetaControlPoint hMiddleReverseHPhase5 ≠
        capPlacedMetaControlPoint hMiddleReverseHPhase1 ∧
      capPlacedMetaControlPoint hMiddleReverseHPhase3 ≠
        capPlacedMetaControlPoint hMiddleReverseHPhase1 := by
  native_decide

/-- The positive candidate, viewed only as an intrinsic pointed `F` root. -/
def hMiddlePositivePointedCandidate : CAPPointedTile :=
  { kind := F
    orientation := 2
    controlPoint :=
      capPlacedMetaControlPoint hMiddlePositiveCandidate }

/-- Follow an intrinsic `F` address without asserting collar membership. -/
def hMiddlePositiveIntrinsicDescendant
    (depth : ℕ)
    (path : CAPChildPath F depth) : CAPPointedTile :=
  descendantTile hMiddlePositivePointedCandidate depth path

/-- The candidate is absent from the ten canonical one-step `H` children. -/
theorem hMiddlePositiveCandidate_ne_canonicalHChild
    (slot : ChildSlot H) :
    capRecipePlacedChild H slot ≠ hMiddlePositiveCandidate := by
  fin_cases slot <;> native_decide

/-! ## Minimal external semantic certificate — intentionally uninhabited -/

universe uAddress uSide uRefinement

/--
The smallest interface still needed to turn the exact geometry above into an
authenticated `H`-collar occurrence.

`AuthenticatedIncident` must come from labelled collar source data: it is not
defined here by endpoint equality, support-score maximization, polygon
nonoverlap, or visual containment.  Likewise `StableRefinement` must identify
an actual collar transition, rather than merely refining the candidate as an
arbitrary pointed `F` root.

No declaration in this module constructs this structure.
-/
structure HMiddleBacktrackCollarCertificate
    (CollarAddress : Type uAddress)
    (IncidentSide : Type uSide)
    (RefinementAddress : Type uRefinement)
    (AuthenticatedIncident :
      CollarAddress → IncidentSide → CAPPlacedMeta → Prop)
    (OppositeIncidentSides : IncidentSide → IncidentSide → Prop)
    (StableRefinement :
      CollarAddress → RefinementAddress → Prop) where
  collarAddress : CollarAddress
  positiveSide : IncidentSide
  reverseSide : IncidentSide
  reversePhase : HMiddleReversePhase
  refinementAddress : RefinementAddress
  positiveIncident :
    AuthenticatedIncident collarAddress positiveSide
      hMiddlePositiveCandidate
  reverseIncident :
    AuthenticatedIncident collarAddress reverseSide
      reversePhase.placed
  sidesOpposite : OppositeIncidentSides positiveSide reverseSide
  refinementStable :
    StableRefinement collarAddress refinementAddress

end

end CAPDirectedEdgeCollarAmbiguity
end HatHull
end EEPRH
