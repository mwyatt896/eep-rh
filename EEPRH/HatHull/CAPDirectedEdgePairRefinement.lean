import EEPRH.HatHull.CAPDirectedEdgeCollarAmbiguity

/-!
# Exact finite refinement of the missing CAP directed-edge pair

`CAPDirectedEdgeCollarAmbiguity` isolates an `F/o2` placement on the positive
side of the missing middle `X` backtrack and three AP phases of the reverse
`H` placement.  The `F` placement is not a canonical one-step child of an
`H`, so it has no single-tile `H` address.  This file follows the weaker and
correctly typed object: the *incident pair* of pointed tiles.

Everything below is a finite calculation from

* the authenticated CAP boundary words;
* the twenty-two source child occurrences; and
* exact arithmetic in `CAPCoeff = Z[xi,eta]`.

The result is a small collared-pair automaton.  After one transition, the
three reverse phases enter one of two normalized `F/H` states.  Each state
has an exact self-loop, so the corresponding refinement address is
ultimately periodic:

* phase `o5`: `(F0,H2)`, then `(F4,H0)` forever;
* phase `o3`: `(F0,H0)`, then `(F4,H0)` forever;
* phase `o1`: `(F0,H1)`, then `(F4,H1)` forever.

This closes the *algebraic pointed-polygon seam-address* question.  It does
not prove that the initial extra placement occurs in the physical Hat hull,
that it belongs to an enforced `H` belt, or that this polygonal pair is the
full five-letter fractile `X` edge substitution.  The source pointed tower
explicitly does not prove coverage/nonoverlap/recognizability, and the
polygonal CAP substitution is not stone inflation.  A physical-hull or
fractile crosswalk therefore remains a separate interface at the end of the
file.
-/

namespace EEPRH
namespace HatHull
namespace CAPDirectedEdgePairRefinement

open MetaTile
open CAPReturnFourierModule
open CAPControlPointSource
open CAPDisplacementDerivation
open CAPSourceDisplacementTable
open CAPPlacementInterpreter
open CAPPointedPatchTower
open CAPDirectedEdgeCollarAmbiguity

noncomputable section

/-! ## Pointed pairs and exact boundary contacts -/

/-- Two exact pointed occurrences, before quotienting by a common rigid move. -/
structure CAPPointedTilePair where
  left : CAPPointedTile
  right : CAPPointedTile
  deriving DecidableEq

/-- The inverse of the marked-control-point placement convention. -/
def capPointedTileToPlacedMeta
    (tile : CAPPointedTile) : CAPPlacedMeta :=
  { kind := tile.kind
    orientation := tile.orientation
    translation :=
      tile.controlPoint -
        rotateCAPCoefficient tile.orientation
          (capPhi * normalizedControlIndex tile.kind) }

/-- Converting an exact placed metatile to a pointed tile and back is exact. -/
theorem capPointedTileToPlacedMeta_toPointed
    (placed : CAPPlacedMeta) :
    capPointedTileToPlacedMeta
        (capPlacedMetaToPointedTile placed) = placed := by
  cases placed
  simp [capPointedTileToPlacedMeta,
    capPlacedMetaToPointedTile,
    capPlacedMetaControlPoint]

/-- One exact opposite-traversal contact between two pointed polygons. -/
structure CAPPointedSideContact where
  leftStep : ℕ
  rightStep : ℕ
  edge : AP.Edge
  deriving DecidableEq, Repr

/-- All exact, AP-typed, opposite-traversal contacts of a pointed pair. -/
def capPointedPairContactLedger
    (pair : CAPPointedTilePair) : List CAPPointedSideContact :=
  (capPlacedElementarySides
      (capPointedTileToPlacedMeta pair.left)).zipIdx.flatMap
    fun leftEntry =>
      (capPlacedElementarySides
          (capPointedTileToPlacedMeta pair.right)).zipIdx.filterMap
        fun rightEntry =>
          if capPlacedElementarySidesOpposite
              leftEntry.1 rightEntry.1 then
            some
              { leftStep := leftEntry.2
                rightStep := rightEntry.2
                edge := leftEntry.1.edge }
          else
            none

/-- Whether a pair has at least one authenticated typed polygonal contact. -/
def capPointedPairHasOppositeContact
    (pair : CAPPointedTilePair) : Bool :=
  !(capPointedPairContactLedger pair).isEmpty

/-- Whether the contact ledger exposes at least one side of a fixed AP type. -/
def capPointedPairHasEdge
    (pair : CAPPointedTilePair)
    (edge : AP.Edge) : Bool :=
  (capPointedPairContactLedger pair).any
    (fun contact => decide (contact.edge = edge))

/-! ## Quotient by a common translation and sixfold rotation -/

/-- Inverse sixfold orientation. -/
def reverseCAPOrientation
    (orientation : Fin 6) : Fin 6 :=
  ⟨(6 - orientation.1) % 6,
    Nat.mod_lt _ (by decide)⟩

/-- Right orientation measured in the reference frame of the left tile. -/
def relativeCAPOrientation
    (left right : Fin 6) : Fin 6 :=
  addOrientation (reverseCAPOrientation left) right

/-- Normalize a pair by moving the left control point to zero and orientation zero. -/
def normalizeCAPPointedTilePair
    (pair : CAPPointedTilePair) : CAPPointedTilePair :=
  { left :=
      { kind := pair.left.kind
        orientation := 0
        controlPoint := 0 }
    right :=
      { kind := pair.right.kind
        orientation :=
          relativeCAPOrientation
            pair.left.orientation pair.right.orientation
        controlPoint :=
          rotateCAPCoefficient
            (reverseCAPOrientation pair.left.orientation)
            (pair.right.controlPoint - pair.left.controlPoint) } }

/-- All child pairs before testing their polygonal contacts. -/
def capPointedPairChildCandidates
    (pair : CAPPointedTilePair) : List CAPPointedTilePair :=
  (List.finRange
      (substitutionWord pair.left.kind).length).flatMap
    fun leftSlot =>
      (List.finRange
          (substitutionWord pair.right.kind).length).map
        fun rightSlot =>
          { left := pair.left.refine leftSlot
            right := pair.right.refine rightSlot }

/-- Exact contact successors, modulo one common rigid normalization. -/
def normalizedContactSuccessors
    (pair : CAPPointedTilePair) : List CAPPointedTilePair :=
  (((capPointedPairChildCandidates pair).filter
      (fun candidate =>
        capPointedPairHasOppositeContact candidate = true)).map
      normalizeCAPPointedTilePair).eraseDups

/-! ## The three seeds and their unique `F/H` first transitions -/

/-- The exact `F/o2`--reverse-`H` pointed pair in one of the three phases. -/
def hMiddleSeedPair
    (phase : HMiddleReversePhase) : CAPPointedTilePair :=
  { left :=
      capPlacedMetaToPointedTile hMiddlePositiveCandidate
    right :=
      capPlacedMetaToPointedTile phase.placed }

/-- Every seed realizes the missing typed `X` seam. -/
theorem hMiddleSeedPair_has_X_contact
    (phase : HMiddleReversePhase) :
    capPointedPairHasEdge (hMiddleSeedPair phase) 2 = true := by
  cases phase <;> native_decide

/-- All first-generation child pairs which retain an opposite typed side. -/
def hMiddleFirstChildContactPairs
    (phase : HMiddleReversePhase) : List CAPPointedTilePair :=
  (capPointedPairChildCandidates
      (hMiddleSeedPair phase)).filter
    (fun candidate =>
      capPointedPairHasOppositeContact candidate = true)

/-- First-generation contacts which still expose an `X` side. -/
def hMiddleFirstXContactPairs
    (phase : HMiddleReversePhase) : List CAPPointedTilePair :=
  (hMiddleFirstChildContactPairs phase).filter
    (fun candidate =>
      capPointedPairHasEdge candidate 2 = true)

/-- First-generation contacts whose terminal kinds are exactly `F/H`. -/
def hMiddleFirstFHContactPairs
    (phase : HMiddleReversePhase) : List CAPPointedTilePair :=
  (hMiddleFirstChildContactPairs phase).filter
    (fun candidate =>
      candidate.left.kind = F ∧ candidate.right.kind = H)

/-- Each phase has three contacting child pairs. -/
theorem hMiddleFirstChildContactPairs_length
    (phase : HMiddleReversePhase) :
    (hMiddleFirstChildContactPairs phase).length = 3 := by
  cases phase <;> native_decide

/--
`X` typing alone does not select a unique continuation: an `F/H` and an
`F/P` child pair both expose `X` at the first refinement.
-/
theorem hMiddleFirstXContactPairs_length
    (phase : HMiddleReversePhase) :
    (hMiddleFirstXContactPairs phase).length = 2 := by
  cases phase <;> native_decide

/-- Adding the terminal-kind requirement `F/H` selects exactly one child pair. -/
theorem hMiddleFirstFHContactPairs_length
    (phase : HMiddleReversePhase) :
    (hMiddleFirstFHContactPairs phase).length = 1 := by
  cases phase <;> native_decide

/-- Source slots used by the ultimately periodic pair addresses. -/
def pairFSlot0 : ChildSlot F := ⟨0, by decide⟩
def pairFSlot4 : ChildSlot F := ⟨4, by decide⟩
def pairHSlot0 : ChildSlot H := ⟨0, by decide⟩
def pairHSlot1 : ChildSlot H := ⟨1, by decide⟩
def pairHSlot2 : ChildSlot H := ⟨2, by decide⟩

/-- One paired `F/H` source address. -/
structure CAPFHAddressStep where
  leftSlot : ChildSlot F
  rightSlot : ChildSlot H
  deriving DecidableEq, Repr

/-- The first paired source address selected by each reverse phase. -/
def hMiddleFirstAddressStep :
    HMiddleReversePhase → CAPFHAddressStep
  | .orientation5 =>
      { leftSlot := pairFSlot0, rightSlot := pairHSlot2 }
  | .orientation3 =>
      { leftSlot := pairFSlot0, rightSlot := pairHSlot0 }
  | .orientation1 =>
      { leftSlot := pairFSlot0, rightSlot := pairHSlot1 }

/-- The recurrent paired source address selected by each reverse phase. -/
def hMiddleLoopAddressStep :
    HMiddleReversePhase → CAPFHAddressStep
  | .orientation5 =>
      { leftSlot := pairFSlot4, rightSlot := pairHSlot0 }
  | .orientation3 =>
      { leftSlot := pairFSlot4, rightSlot := pairHSlot0 }
  | .orientation1 =>
      { leftSlot := pairFSlot4, rightSlot := pairHSlot1 }

/-- Both sides of every selected pair address retain terminal types `F/H`. -/
def CAPFHAddressStep.preservesFH
    (step : CAPFHAddressStep) : Prop :=
  childType F step.leftSlot = F ∧
    childType H step.rightSlot = H

theorem hMiddleFirstAddressStep_preservesFH
    (phase : HMiddleReversePhase) :
    (hMiddleFirstAddressStep phase).preservesFH := by
  cases phase <;> constructor <;> rfl

theorem hMiddleLoopAddressStep_preservesFH
    (phase : HMiddleReversePhase) :
    (hMiddleLoopAddressStep phase).preservesFH := by
  cases phase <;> constructor <;> rfl

/-- The explicit ultimately periodic address stream. -/
def hMiddlePairAddress
    (phase : HMiddleReversePhase) : ℕ → CAPFHAddressStep
  | 0 => hMiddleFirstAddressStep phase
  | _ + 1 => hMiddleLoopAddressStep phase

/-- After the first entry, the paired address is literally constant. -/
theorem hMiddlePairAddress_eventually_constant
    (phase : HMiddleReversePhase)
    (depth : ℕ) :
    hMiddlePairAddress phase (depth + 1) =
      hMiddleLoopAddressStep phase := by
  rfl

/-! ## Two exact recurrent normalized `F/H` states -/

/-- A pointed pair whose terminal types are fixed to `F/H` by construction. -/
structure CAPFHPointedPair where
  leftOrientation : Fin 6
  leftControlPoint : CAPCoeff
  rightOrientation : Fin 6
  rightControlPoint : CAPCoeff
  deriving DecidableEq

/-- Forget the fixed `F/H` wrapper. -/
def CAPFHPointedPair.toPointedPair
    (pair : CAPFHPointedPair) : CAPPointedTilePair :=
  { left :=
      { kind := F
        orientation := pair.leftOrientation
        controlPoint := pair.leftControlPoint }
    right :=
      { kind := H
        orientation := pair.rightOrientation
        controlPoint := pair.rightControlPoint } }

/-- Seed data in the fixed `F/H` wrapper. -/
def hMiddleSeedFHPair
    (phase : HMiddleReversePhase) : CAPFHPointedPair :=
  { leftOrientation :=
      (hMiddleSeedPair phase).left.orientation
    leftControlPoint :=
      (hMiddleSeedPair phase).left.controlPoint
    rightOrientation :=
      (hMiddleSeedPair phase).right.orientation
    rightControlPoint :=
      (hMiddleSeedPair phase).right.controlPoint }

/-- Refine both components by one selected paired source address. -/
def CAPFHPointedPair.refine
    (pair : CAPFHPointedPair)
    (step : CAPFHAddressStep) : CAPFHPointedPair :=
  let refinedLeft :=
    pair.toPointedPair.left.refine step.leftSlot
  let refinedRight :=
    pair.toPointedPair.right.refine step.rightSlot
  { leftOrientation := refinedLeft.orientation
    leftControlPoint := refinedLeft.controlPoint
    rightOrientation := refinedRight.orientation
    rightControlPoint := refinedRight.controlPoint }

/-- The selected actual first child pair, before common rigid normalization. -/
def hMiddleSelectedFirstChildPair
    (phase : HMiddleReversePhase) : CAPPointedTilePair :=
  ((hMiddleSeedFHPair phase).refine
    (hMiddleFirstAddressStep phase)).toPointedPair

/-- The unique first-generation `F/H` contact is exactly the selected pair. -/
theorem hMiddleFirstFHContactPairs_eq_selected
    (phase : HMiddleReversePhase) :
    hMiddleFirstFHContactPairs phase =
      [hMiddleSelectedFirstChildPair phase] := by
  cases phase <;> native_decide

/-- Normalize a fixed-type pair by the same common rigid move. -/
def CAPFHPointedPair.normalize
    (pair : CAPFHPointedPair) : CAPFHPointedPair :=
  { leftOrientation := 0
    leftControlPoint := 0
    rightOrientation :=
      relativeCAPOrientation
        pair.leftOrientation pair.rightOrientation
    rightControlPoint :=
      rotateCAPCoefficient
        (reverseCAPOrientation pair.leftOrientation)
        (pair.rightControlPoint - pair.leftControlPoint) }

/-- First recurrent normalized state. -/
def hMiddleRecurrentStateA : CAPFHPointedPair :=
  { leftOrientation := 0
    leftControlPoint := 0
    rightOrientation := 2
    rightControlPoint := capMk 1 (-1) 1 (-4) }

/-- Second recurrent normalized state. -/
def hMiddleRecurrentStateB : CAPFHPointedPair :=
  { leftOrientation := 0
    leftControlPoint := 0
    rightOrientation := 0
    rightControlPoint := capMk 0 1 3 (-5) }

/-- Recurrent state selected by the initial reverse phase. -/
def hMiddleRecurrentState :
    HMiddleReversePhase → CAPFHPointedPair
  | .orientation5 => hMiddleRecurrentStateA
  | .orientation3 => hMiddleRecurrentStateA
  | .orientation1 => hMiddleRecurrentStateB

/-- The exact first paired refinement enters state `A` or `B`. -/
theorem hMiddleFirstRefinement_eq_recurrentState
    (phase : HMiddleReversePhase) :
    ((hMiddleSeedFHPair phase).refine
        (hMiddleFirstAddressStep phase)).normalize =
      hMiddleRecurrentState phase := by
  cases phase <;> native_decide

/-- Each recurrent state is an exact self-loop under its phase address. -/
theorem hMiddleRecurrentState_refines_to_self
    (phase : HMiddleReversePhase) :
    ((hMiddleRecurrentState phase).refine
        (hMiddleLoopAddressStep phase)).normalize =
      hMiddleRecurrentState phase := by
  cases phase <;> decide

/- Both recurrent states retain an exact opposite `X` contact. -/
set_option maxHeartbeats 1000000 in
theorem hMiddleRecurrentState_has_X_contact
    (phase : HMiddleReversePhase) :
    capPointedPairHasEdge
        (hMiddleRecurrentState phase).toPointedPair 2 = true := by
  cases phase <;> decide

/-- Exact local side address of the state-`A` recurrent `X` seam. -/
theorem hMiddleRecurrentStateA_contactLedger :
    capPointedPairContactLedger
        hMiddleRecurrentStateA.toPointedPair =
      [{ leftStep := 4, rightStep := 5, edge := 2 }] := by
  native_decide

/-- Exact local side address of the state-`B` recurrent `X` seam. -/
theorem hMiddleRecurrentStateB_contactLedger :
    capPointedPairContactLedger
        hMiddleRecurrentStateB.toPointedPair =
      [{ leftStep := 4, rightStep := 8, edge := 2 }] := by
  native_decide

/-- The normalized recurrent orbit obtained after the first transition. -/
def hMiddleRecurrentOrbit
    (phase : HMiddleReversePhase) : ℕ → CAPFHPointedPair
  | 0 => hMiddleRecurrentState phase
  | depth + 1 =>
      ((hMiddleRecurrentOrbit phase depth).refine
        (hMiddleLoopAddressStep phase)).normalize

/-- Every depth of the normalized recurrent orbit is the same exact state. -/
theorem hMiddleRecurrentOrbit_eq
    (phase : HMiddleReversePhase)
    (depth : ℕ) :
    hMiddleRecurrentOrbit phase depth =
      hMiddleRecurrentState phase := by
  induction depth with
  | zero => rfl
  | succ depth inductionHypothesis =>
      rw [hMiddleRecurrentOrbit, inductionHypothesis]
      exact hMiddleRecurrentState_refines_to_self phase

/-- Consequently the exact recurrent `X` contact persists at every depth. -/
theorem hMiddleRecurrentOrbit_has_X_contact
    (phase : HMiddleReversePhase)
    (depth : ℕ) :
    capPointedPairHasEdge
        (hMiddleRecurrentOrbit phase depth).toPointedPair 2 = true := by
  rw [hMiddleRecurrentOrbit_eq]
  exact hMiddleRecurrentState_has_X_contact phase

/-! ## Complete finite normalized contact carrier -/

/--
Compact constructor for a normalized pair state.  Every carrier state has
left orientation/control point `(0,0)`, so only its two types and the right
relative data need to be stored in the finite table.
-/
def normalizedContactState
    (leftKind rightKind : MetaTile)
    (rightOrientation : Fin 6)
    (rightControlPoint : CAPCoeff) : CAPPointedTilePair :=
  { left :=
      { kind := leftKind
        orientation := 0
        controlPoint := 0 }
    right :=
      { kind := rightKind
        orientation := rightOrientation
        controlPoint := rightControlPoint } }

/-- Three normalized roots of the phase-ambiguous seed pair. -/
def hMiddleInitialNormalizedContactStates :
    List CAPPointedTilePair :=
  [normalizeCAPPointedTilePair
      (hMiddleSeedPair .orientation5),
    normalizeCAPPointedTilePair
      (hMiddleSeedPair .orientation3),
    normalizeCAPPointedTilePair
      (hMiddleSeedPair .orientation1)].eraseDups

/-- Add one complete generation of exact normalized contact successors. -/
def expandNormalizedContactStates
    (states : List CAPPointedTilePair) :
    List CAPPointedTilePair :=
  (states ++ states.flatMap normalizedContactSuccessors).eraseDups

/--
The exact fifteen-state carrier, written extensionally.

An earlier implementation defined this list by sixteen nested closure
iterations.  Although the evaluated set was tiny, repeated reduction of the
same nested expression made the native certificate unnecessarily expensive.
This table is the identical finite result; the three-generation reachability
and one-step closure checks below authenticate it directly.
-/
def hMiddleNormalizedContactCarrier : List CAPPointedTilePair :=
  [normalizedContactState F H 3 (capMk 3 (-4) 0 (-1)),
   normalizedContactState F H 1 (capMk 1 (-3) 1 0),
   normalizedContactState F H 5 (capMk 2 (-2) 2 (-2)),
   normalizedContactState F H 2 (capMk 1 (-1) 1 (-4)),
   normalizedContactState F P 4 (capMk 0 1 3 (-5)),
   normalizedContactState F F 2 (capMk 2 0 2 (-6)),
   normalizedContactState F H 0 (capMk 0 1 3 (-5)),
   normalizedContactState F P 1 (capMk 3 (-4) 0 (-1)),
   normalizedContactState F F 4 (capMk (-2) 6 4 (-6)),
   normalizedContactState H F 4 (capMk (-1) 4 2 (-5)),
   normalizedContactState P F 2 (capMk 3 (-4) 0 (-1)),
   normalizedContactState H F 3 (capMk 3 (-4) 0 (-1)),
   normalizedContactState F F 3 (capMk 2 (-2) 2 (-2)),
   normalizedContactState F F 2 (capMk 3 (-4) 0 (-1)),
   normalizedContactState F F 4 (capMk 0 1 3 (-5))]

/-- Boolean extensional equality of two finite state lists. -/
def sameNormalizedContactStates
    (left right : List CAPPointedTilePair) : Bool :=
  left.all (fun state => decide (state ∈ right)) &&
    right.all (fun state => decide (state ∈ left))

/-- Three exact child-contact generations reach every listed carrier state. -/
theorem hMiddleNormalizedContactCarrier_reachable_in_three :
    sameNormalizedContactStates
        (expandNormalizedContactStates
          (expandNormalizedContactStates
            (expandNormalizedContactStates
              hMiddleInitialNormalizedContactStates)))
        hMiddleNormalizedContactCarrier = true := by
  native_decide

/-- The complete reachable normalized pair carrier has fifteen states. -/
theorem hMiddleNormalizedContactCarrier_length :
    hMiddleNormalizedContactCarrier.length = 15 := by
  native_decide

/-- The explicit carrier table contains no duplicate normalized state. -/
theorem hMiddleNormalizedContactCarrier_nodup :
    hMiddleNormalizedContactCarrier.Nodup := by
  native_decide

/-- Executable finite closure predicate for the normalized contact carrier. -/
def hMiddleNormalizedContactCarrierClosed : Bool :=
  hMiddleNormalizedContactCarrier.all fun state =>
    (normalizedContactSuccessors state).all fun successor =>
      decide (successor ∈ hMiddleNormalizedContactCarrier)

/-- The fifteen-state carrier is closed under every exact child contact. -/
theorem hMiddleNormalizedContactCarrier_closed :
    hMiddleNormalizedContactCarrierClosed = true := by
  native_decide

/-- Exactly four states in the finite carrier have a one-step self-loop. -/
theorem hMiddleNormalizedContactCarrier_selfLoop_count :
    (hMiddleNormalizedContactCarrier.filter
      (fun state =>
        state ∈ normalizedContactSuccessors state)).length = 4 := by
  native_decide

/-- Executable certificate for the terminal-kind support of the carrier. -/
def hMiddleNormalizedContactCarrierKindPairsValid : Bool :=
  hMiddleNormalizedContactCarrier.all fun state =>
    decide
      ((state.left.kind, state.right.kind) ∈
        ([(F, F), (F, H), (F, P), (H, F), (P, F)] :
          List (MetaTile × MetaTile)))

/-- Only the five observed ordered terminal-kind pairs occur in the carrier. -/
theorem hMiddleNormalizedContactCarrier_kind_pairs :
    hMiddleNormalizedContactCarrierKindPairsValid = true := by
  native_decide

/-! ## What this finite construction deliberately does not assert -/

/--
Additional data needed to promote the algebraic pair automaton to a physical
Hat-hull/fractile collar theorem.

No value of this structure is defined here.  `SeedOccurs` must authenticate
the extra `F/H` pair in the physical hull rather than infer it from endpoint
coincidence.  `FractileRefines` must connect the polygonal pair transition to
the ordered contracted fractile edge substitution.  Those are precisely the
crosswalks absent from the current finite source tables.
-/
structure CAPDirectedEdgePairPhysicalCrosswalk
    (SeedOccurs : HMiddleReversePhase → Prop)
    (FractileRefines :
      HMiddleReversePhase →
        CAPFHAddressStep → Prop) where
  seedOccurs : ∀ phase, SeedOccurs phase
  firstRefines :
    ∀ phase,
      FractileRefines phase
        (hMiddleFirstAddressStep phase)
  loopRefines :
    ∀ phase,
      FractileRefines phase
        (hMiddleLoopAddressStep phase)

end

end CAPDirectedEdgePairRefinement
end HatHull
end EEPRH
