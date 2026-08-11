import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroAugmentedAffineEdgeCarrier

/-!
# Gate A4: generator-local alternate-H path transport

The primitive CAP tables expose three exact reverse-side `H` phases.  Their
first legal source addresses use slots `H2`, `H0`, and `H1`; after one paired
refinement, phases five and three enter recurrent contact state `A`, while
phase one enters state `B`.

This file evaluates the requested path comparison without unfolding the
180-face carrier globally.  It proves four facts.

* The three raw legal occurrence addresses are genuinely distinct.
* The existing diagonal role transport does not move occurrence support and
  therefore cannot by itself establish path independence.
* A generator-local coordinate permutation moves each selected occurrence to
  the published stationary-H source coordinate without changing any profile
  coefficient.  After the existing role transport and positive CAP lift, all
  three transported analytic reads equal the compiled A3 read.
* The common rigid normalization of the exact pointed pairs gives the same
  oriented global left-F seam read for all three phases, although the complete
  recurrent contact ledgers remain different (`rightStep = 5` versus `8`).

Thus the generator-level A4 equality is a structural coordinate/common-frame
transport theorem, not an equality of raw child occurrences or full collars.
The coordinate permutation is deliberately left unbundled: continuity, norm
bounds, rectangular refinement naturality, and the missing physical
hull/fractile crosswalk belong to later gates and are not asserted here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroAugmentedAffinePathTransportA4

open CAPDirectedEdgeCollarAmbiguity
open CAPDirectedEdgePairRefinement
open MetaTile
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerXiZeroAugmentedAffineEdgeCarrier
open NativeHilbertFoldObstruction
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceSystemNode

noncomputable section

local instance a4LegalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-! ## Exact finite path ledger -/

/-- The right-child slots selected by phases five, three, and one. -/
def stationaryHAlternatePathSlotLedger : List ℕ :=
  [ (hMiddleFirstAddressStep .orientation5).rightSlot.1,
    (hMiddleFirstAddressStep .orientation3).rightSlot.1,
    (hMiddleFirstAddressStep .orientation1).rightSlot.1 ]

@[simp] theorem stationaryHAlternatePathSlotLedger_eq :
    stationaryHAlternatePathSlotLedger = [2, 0, 1] :=
  rfl

/-- The corresponding exact reverse-side orientation frames. -/
def stationaryHAlternatePathFrameLedger : List ℕ :=
  [ HMiddleReversePhase.placed .orientation5 |>.orientation.1,
    HMiddleReversePhase.placed .orientation3 |>.orientation.1,
    HMiddleReversePhase.placed .orientation1 |>.orientation.1 ]

@[simp] theorem stationaryHAlternatePathFrameLedger_eq :
    stationaryHAlternatePathFrameLedger = [5, 3, 1] :=
  rfl

/-- Legal occurrence selected by the right-H component of one exact paired
path. -/
def stationaryHAlternatePathOccurrence
    (phase : HMiddleReversePhase) : hierarchySystem.LegalPatch 2 :=
  (legalPatchSuccEquiv 0).symm
    ⟨stationaryHLegalPatchOne,
      (hMiddleFirstAddressStep phase).rightSlot⟩

@[simp]
theorem stationaryHAlternatePathOccurrence_address
    (phase : HMiddleReversePhase) :
    legalPatchSuccEquiv 0
        (stationaryHAlternatePathOccurrence phase) =
      ⟨stationaryHLegalPatchOne,
        (hMiddleFirstAddressStep phase).rightSlot⟩ :=
  (legalPatchSuccEquiv 0).apply_symm_apply _

/-- Phase three is the existing published stationary-H source coordinate. -/
theorem stationaryHAlternatePathOccurrence_orientation3 :
    stationaryHAlternatePathOccurrence .orientation3 =
      thetaSourceOccurrencePatch := by
  apply (legalPatchSuccEquiv 0).injective
  rw [stationaryHAlternatePathOccurrence_address,
    thetaSourceOccurrencePatch_address]
  rfl

/-- Phase five uses `H2`, not the published `H0` coordinate. -/
theorem stationaryHAlternatePathOccurrence_orientation5_ne_orientation3 :
    stationaryHAlternatePathOccurrence .orientation5 ≠
      stationaryHAlternatePathOccurrence .orientation3 := by
  intro h
  have haddress := congrArg (legalPatchSuccEquiv 0) h
  rw [stationaryHAlternatePathOccurrence_address,
    stationaryHAlternatePathOccurrence_address] at haddress
  have hslot := congrArg (fun address => address.2.1) haddress
  norm_num [hMiddleFirstAddressStep, pairHSlot2, pairHSlot0] at hslot

/-- Phase one uses `H1`, not the published `H0` coordinate. -/
theorem stationaryHAlternatePathOccurrence_orientation1_ne_orientation3 :
    stationaryHAlternatePathOccurrence .orientation1 ≠
      stationaryHAlternatePathOccurrence .orientation3 := by
  intro h
  have haddress := congrArg (legalPatchSuccEquiv 0) h
  rw [stationaryHAlternatePathOccurrence_address,
    stationaryHAlternatePathOccurrence_address] at haddress
  have hslot := congrArg (fun address => address.2.1) haddress
  norm_num [hMiddleFirstAddressStep, pairHSlot1, pairHSlot0] at hslot

/-! ## Raw path seeds and the diagonal-transport stop check -/

/-- Put the complete source fibre at one path-selected legal coordinate. -/
def stationaryHAlternatePathSeed
    (phase : HMiddleReversePhase)
    (profile :
      NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert) :
    ThetaProfileOccurrenceHilbert 0 :=
  PiLp.single 2 (stationaryHAlternatePathOccurrence phase) profile

@[simp]
theorem stationaryHAlternatePathSeed_orientation3
    (profile :
      NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert) :
    stationaryHAlternatePathSeed .orientation3 profile =
      thetaSourceOccurrenceSeed profile := by
  unfold stationaryHAlternatePathSeed thetaSourceOccurrenceSeed
  rw [stationaryHAlternatePathOccurrence_orientation3]

/-- Nonzero raw generator seeds at `H2` and `H0` are not equal. -/
theorem stationaryHAlternatePathSeed_orientation5_ne_orientation3
    {profile :
      NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert}
    (hprofile : profile ≠
      (0 : NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert)) :
    stationaryHAlternatePathSeed .orientation5 profile ≠
      stationaryHAlternatePathSeed .orientation3 profile := by
  intro h
  have hvalue := congrArg
    (fun state : ThetaProfileOccurrenceHilbert 0 =>
      state (stationaryHAlternatePathOccurrence .orientation5)) h
  have hne :=
    stationaryHAlternatePathOccurrence_orientation5_ne_orientation3
  have hzero : profile = 0 := by
    simpa [stationaryHAlternatePathSeed, PiLp.single_apply, hne] using hvalue
  exact hprofile hzero

/-- Existing arithmetic-role transport is diagonal in occurrence support. -/
def stationaryHAlternateBoundaryRoleRead
    (phase : HMiddleReversePhase)
    (profile :
      NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert) :
    ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileArithmeticScaleRoleTransport
    0 .archimedean .boundary
      (stationaryHAlternatePathSeed phase profile)

/-- Therefore the old role transport alone cannot be misreported as the A4
path transport. -/
theorem stationaryHExistingRoleTransport_not_pathIndependent
    {profile :
      NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert}
    (hprofile : profile ≠
      (0 : NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert)) :
    stationaryHAlternateBoundaryRoleRead .orientation5 profile ≠
      stationaryHAlternateBoundaryRoleRead .orientation3 profile := by
  intro h
  apply stationaryHAlternatePathSeed_orientation5_ne_orientation3 hprofile
  exact (thetaProfileArithmeticScaleRoleTransport
    0 .archimedean .boundary).injective h

/-! ## Generator-local coordinate transport -/

/-- Minimal finite coordinate permutation taking the selected legal H-child
occurrence to the published stationary-H source occurrence. -/
def stationaryHAlternatePathOccurrenceEquiv
    (phase : HMiddleReversePhase) :
    hierarchySystem.LegalPatch 2 ≃ hierarchySystem.LegalPatch 2 :=
  Equiv.swap (stationaryHAlternatePathOccurrence phase)
    thetaSourceOccurrencePatch

/-- Reindex the complete multi-port profile.  Every fibre coefficient is
unchanged; continuity and norm packaging are intentionally deferred. -/
def stationaryHAlternatePathCoordinateTransport
    (phase : HMiddleReversePhase)
    (state : ThetaProfileOccurrenceHilbert 0) :
    ThetaProfileOccurrenceHilbert 0 :=
  WithLp.toLp 2 fun patch =>
    state (stationaryHAlternatePathOccurrenceEquiv phase patch)

/-- The structural coordinate transport sends every selected path singleton
to the same published stationary-H singleton. -/
theorem stationaryHAlternatePathCoordinateTransport_seed
    (phase : HMiddleReversePhase)
    (profile :
      NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert) :
    stationaryHAlternatePathCoordinateTransport phase
        (stationaryHAlternatePathSeed phase profile) =
      thetaSourceOccurrenceSeed profile := by
  apply PiLp.ext
  intro patch
  classical
  simp only [stationaryHAlternatePathCoordinateTransport,
    stationaryHAlternatePathOccurrenceEquiv,
    stationaryHAlternatePathSeed, thetaSourceOccurrenceSeed,
    PiLp.single_apply, Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_left]

/-- Existing boundary-role transport and positive CAP promotion applied only
after the structural occurrence reindexing. -/
def stationaryHAlternateTransportedPositiveBoundaryRead
    (phase : HMiddleReversePhase)
    (profile :
      NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  positiveThetaProfileOccurrenceCLM 0
    (thetaProfileArithmeticScaleRoleTransport
      0 .archimedean .boundary
        (stationaryHAlternatePathCoordinateTransport phase
          (stationaryHAlternatePathSeed phase profile)))

/-- Every transported analytic generator read is exactly the compiled A3
boundary read. -/
theorem stationaryHAlternateTransportedPositiveBoundaryRead_eq_A3
    (phase : HMiddleReversePhase)
    (profile :
      NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert) :
    stationaryHAlternateTransportedPositiveBoundaryRead phase profile =
      stationaryHPositiveBoundaryRead profile := by
  rw [stationaryHAlternateTransportedPositiveBoundaryRead,
    stationaryHAlternatePathCoordinateTransport_seed]
  rfl

/-- Analytic generator read is path independent after the explicit
coordinate transport. -/
theorem stationaryHAlternateTransportedPositiveBoundaryRead_pathIndependent
    (profile :
      NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert)
    (p q : HMiddleReversePhase) :
    stationaryHAlternateTransportedPositiveBoundaryRead p profile =
      stationaryHAlternateTransportedPositiveBoundaryRead q profile := by
  rw [stationaryHAlternateTransportedPositiveBoundaryRead_eq_A3,
    stationaryHAlternateTransportedPositiveBoundaryRead_eq_A3]

/-! ## Full contact memory versus the oriented global seam read -/

/-- Exact recurrent contact ledger of one alternate phase. -/
def stationaryHRecurrentContactLedger
    (phase : HMiddleReversePhase) : List CAPPointedSideContact :=
  capPointedPairContactLedger
    (hMiddleRecurrentState phase).toPointedPair

set_option maxHeartbeats 1000000 in
@[simp] theorem stationaryHRecurrentContactLedger_orientation5 :
    stationaryHRecurrentContactLedger .orientation5 =
      [{ leftStep := 4, rightStep := 5, edge := 2 }] := by
  decide

set_option maxHeartbeats 1000000 in
@[simp] theorem stationaryHRecurrentContactLedger_orientation3 :
    stationaryHRecurrentContactLedger .orientation3 =
      [{ leftStep := 4, rightStep := 5, edge := 2 }] := by
  decide

set_option maxHeartbeats 1000000 in
@[simp] theorem stationaryHRecurrentContactLedger_orientation1 :
    stationaryHRecurrentContactLedger .orientation1 =
      [{ leftStep := 4, rightStep := 8, edge := 2 }] := by
  decide

theorem stationaryHRecurrentContactLedger_orientation5_eq_orientation3 :
    stationaryHRecurrentContactLedger .orientation5 =
      stationaryHRecurrentContactLedger .orientation3 := by
  rw [stationaryHRecurrentContactLedger_orientation5,
    stationaryHRecurrentContactLedger_orientation3]

/-- Full contact memory distinguishes the phase-one recurrent collar. -/
theorem stationaryHRecurrentContactLedger_orientation5_ne_orientation1 :
    stationaryHRecurrentContactLedger .orientation5 ≠
      stationaryHRecurrentContactLedger .orientation1 := by
  rw [stationaryHRecurrentContactLedger_orientation5,
    stationaryHRecurrentContactLedger_orientation1]
  decide

/-- Exact first child pair after the same common rigid normalization used by
the contact automaton. -/
def stationaryHCanonicalTransportedPair
    (phase : HMiddleReversePhase) : CAPFHPointedPair :=
  ((hMiddleSeedFHPair phase).refine
    (hMiddleFirstAddressStep phase)).normalize

set_option maxHeartbeats 1000000 in
@[simp]
theorem stationaryHCanonicalTransportedPair_eq_recurrent
    (phase : HMiddleReversePhase) :
    stationaryHCanonicalTransportedPair phase =
      hMiddleRecurrentState phase := by
  cases phase <;> decide

/-- Oriented global seam read from the normalized left-F boundary.  The
contact ledgers authenticate local left step four in both recurrent states. -/
def stationaryHCanonicalGlobalSeamRead
    (phase : HMiddleReversePhase) : Option CAPPlacedElementarySide :=
  capPlacedElementarySide?
    (capPointedTileToPlacedMeta
      (stationaryHCanonicalTransportedPair phase).toPointedPair.left) 4

set_option maxHeartbeats 1000000 in
/-- Common-frame transport makes the oriented geometric seam read identical
across all alternate paths. -/
theorem stationaryHCanonicalGlobalSeamRead_pathIndependent
    (p q : HMiddleReversePhase) :
    stationaryHCanonicalGlobalSeamRead p =
      stationaryHCanonicalGlobalSeamRead q := by
  cases p <;> cases q <;> decide

/-- Complete local A4 read: exact oriented seam and full positive multi-port
analytic boundary current travel together. -/
def stationaryHTransportedGlobalBoundaryRead
    (phase : HMiddleReversePhase)
    (profile :
      NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert) :=
  (stationaryHCanonicalGlobalSeamRead phase,
    stationaryHAlternateTransportedPositiveBoundaryRead phase profile)

/-- Generator-level A4 path independence.  Raw occurrence addresses and
full contact ledgers are not equated. -/
theorem stationaryHTransportedGlobalBoundaryRead_pathIndependent
    (profile :
      NativeContinuousThetaCAPHilbertCarrier.ContinuousThetaCAPCoefficientHilbert)
    (p q : HMiddleReversePhase) :
    stationaryHTransportedGlobalBoundaryRead p profile =
      stationaryHTransportedGlobalBoundaryRead q profile := by
  apply Prod.ext
  · exact stationaryHCanonicalGlobalSeamRead_pathIndependent p q
  · exact
      stationaryHAlternateTransportedPositiveBoundaryRead_pathIndependent
        profile p q

/-! ## Exact scope boundary -/

/-- A read which changes only the global frame but retains every local
contact address. -/
def IsStationaryHGlobalFrameOnlyRead
    (read : HMiddleReversePhase → List CAPPointedSideContact) : Prop :=
  ∀ phase, read phase = stationaryHRecurrentContactLedger phase

/-- Global frame rotation alone cannot identify the full A/B contact ledgers;
an eventual full-collar transport must also account for the right-side
address permutation. -/
theorem no_stationaryH_globalFrameOnly_pathIndependent_read :
    ¬ ∃ read : HMiddleReversePhase → List CAPPointedSideContact,
        IsStationaryHGlobalFrameOnlyRead read ∧
          ∀ p q, read p = read q := by
  rintro ⟨read, hframe, hindependent⟩
  apply stationaryHRecurrentContactLedger_orientation5_ne_orientation1
  rw [← hframe .orientation5, ← hframe .orientation1]
  exact hindependent .orientation5 .orientation1

end

end NativeCanonicalEulerXiZeroAugmentedAffinePathTransportA4
end AnalyticEEP
end HatHull
end EEPRH
