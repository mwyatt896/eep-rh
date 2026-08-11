import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPDuhamelShallowCarrierK60B
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
import EEPRH.HatHull.CAPQECCPhysicalHBacktrackRefinement

/-!
# Gate K6.0C: one authenticated collared--Duhamel generator

This file performs the bounded generator test required before constructing
the global K6 synthesis.  The selected cell is the existing phase-5
collared face: contact state zero, ambient frame zero, and positive side.
Its continuous source is the published stationary-`H` child already used by
the profile-faithful theta system node.

The construction proves, without an arbitrary scalar:

* the continuous source address is the exact stationary-`H` child address;
* the collared parent is the physical QECC phase-5 `F/H` seam;
* its selected state-three child has the exact sixfold refinement frame;
* the two-ended role phase is the product of the left transition and the
  conjugate right transition, so chirality is retained;
* the affine theta source at the legal occurrence is exactly the source
  stored at the selected collared face; and
* every positive natural cutoff gives a strictly nonzero local source norm.

This is a one-generator feasibility certificate only.  It does not define
the global K6 synthesis, a completion, or an RH-strength statement.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPDuhamelGeneratorFeasibilityK60C

open CAPDirectedEdgePairRefinement
open CAPAPOrientedCellularChains
open CAPQECCPhysicalHBacktrack
open NativeCanonicalEulerClosedFormCrossRoleStructuralCommutation
open NativeCanonicalEulerCollaredAPDuhamelShallowCarrierK60B
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerCollaredAPTwoComplex
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeCanonicalEulerPhysicalCollarFiberExtension
open NativeCanonicalEulerPhysicalCollarInclusionGate
open NativeContinuousThetaCAPHilbertCarrier
open NativeEEPRoleLabelledHyperseam
open NativeHilbertFoldObstruction
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeProfileFaithfulHatThetaSourceSystemNode
open MetaTile

noncomputable section

/-! ## The selected parent, exact child, and sixfold frame -/

/-- The already authenticated phase-5 parent face. -/
abbrev primaryK60CParentFace : CollaredAP2FaceGenerator :=
  canonicalPhase5CollaredAPFace

/-- State three is the recurrent `F/H` child of the phase-5 seed. -/
def primaryK60CChildState : PhysicalCollarState :=
  ⟨3, by decide⟩

/-- The common sixfold frame discarded by normalization of that child. -/
def primaryK60CChildFrame : Fin 6 :=
  ⟨5, by decide⟩

/-- The positive-side child face in the recovered ambient frame. -/
def primaryK60CChildFace : CollaredAP2FaceGenerator :=
  ((primaryK60CChildState, primaryK60CChildFrame), 0)

/-- The parent state is exactly the normalized physical phase-5 seed. -/
theorem primaryK60CParentFace_physical :
    physicalCollarPair primaryK60CParentFace.1.1 =
      normalizeCAPPointedTilePair
        (hMiddleSeedPair .orientation5) :=
  canonicalPhase5CollaredAPFace_state

/-- The selected child is exactly the normalized first `F/H` child of the
same physical phase-5 seed. -/
theorem primaryK60CChildState_physical :
    physicalCollarPair primaryK60CChildState =
      normalizeCAPPointedTilePair
        (hMiddleSelectedFirstChildPair .orientation5) := by
  decide

/- The explicit state-zero to state-three transition carries frame five.
This is a finite theorem over the authenticated contact and AP tables. -/
set_option maxHeartbeats 1000000 in
theorem primaryK60CRefinementFrame_legal :
    PhysicalCollarRefinementFrame
      primaryK60CChildState primaryK60CParentFace.1.1
        primaryK60CChildFrame := by
  constructor
  · decide
  · intro side
    fin_cases side <;> decide

/-- The selected child is a genuine collared AP refinement occurrence. -/
theorem primaryK60CChildFace_refines :
    CollaredAP2FaceRefines primaryK60CChildFace
      primaryK60CParentFace := by
  refine ⟨rfl, primaryK60CChildFrame,
    primaryK60CRefinementFrame_legal, ?_⟩
  decide

/-- The exact collared substitution coefficient of the selected child is
one; no analytic or adjustable scalar occurs. -/
@[simp] theorem collaredSubstitution2Integral_primaryK60CChild_parent :
    collaredSubstitution2Integral primaryK60CChildFace
        primaryK60CParentFace = 1 := by
  simp [collaredSubstitution2Integral,
    primaryK60CChildFace_refines]

/-- Forgetting collar memory leaves a genuine raw AP face substitution. -/
theorem primaryK60CChildFace_raw_refinement :
    substitution2Integral
        (forgetCollaredAPFace primaryK60CChildFace)
        (forgetCollaredAPFace primaryK60CParentFace) ≠ 0 :=
  collaredAP2FaceRefines_forget primaryK60CChildFace_refines

/-! ## Exact orientation and chirality compatibility -/

/-- The two-ended physical collar transition is exactly the left raw AP
transition phase times the conjugate right transition phase.  This is the
formal chirality sign: the second incident face is read oppositely. -/
theorem physicalCollarRoleTransitionPhase_eq_sideTransitions
    (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (child parent : PhysicalCollarState) :
    physicalCollarRoleTransitionPhase role child parent =
      apFaceRoleTransitionPhase role
          (physicalCollarAPSignature child).1
          (physicalCollarAPSignature parent).1 *
        star (apFaceRoleTransitionPhase role
          (physicalCollarAPSignature child).2
          (physicalCollarAPSignature parent).2) := by
  unfold physicalCollarRoleTransitionPhase
    physicalCollarRoleCharacter apFaceRoleTransitionPhase
  simp only [star_mul, star_star]
  ring

/-- Generator specialization of the exact chirality formula. -/
theorem primaryK60C_orientation_chirality_agree
    (role : NativeEEPRoleLabelledHyperseam.EEPPortRole) :
    physicalCollarRoleTransitionPhase role
        primaryK60CChildState primaryK60CParentFace.1.1 =
      apFaceRoleTransitionPhase role
          (physicalCollarAPSignature primaryK60CChildState).1
          (physicalCollarAPSignature primaryK60CParentFace.1.1).1 *
        star (apFaceRoleTransitionPhase role
          (physicalCollarAPSignature primaryK60CChildState).2
          (physicalCollarAPSignature primaryK60CParentFace.1.1).2) :=
  physicalCollarRoleTransitionPhase_eq_sideTransitions role _ _

/-- The structurally forced generator phase is unitary. -/
@[simp] theorem norm_primaryK60C_roleTransitionPhase
    (role : NativeEEPRoleLabelledHyperseam.EEPPortRole) :
    ‖physicalCollarRoleTransitionPhase role
        primaryK60CChildState primaryK60CParentFace.1.1‖ = 1 :=
  norm_physicalCollarRoleTransitionPhase role _ _

/-! ## Legal continuous occurrence and fixed source retention -/

/-- The continuous source occurrence used by this generator is the existing
published stationary-`H` child.  Its type itself records legality. -/
def primaryK60CContinuousOccurrenceAddress :
    hierarchySystem.LegalPatch 2 :=
  thetaSourceOccurrencePatch

/-- Exact parent/slot address of the selected legal continuous occurrence. -/
theorem primaryK60CContinuousOccurrenceAddress_legal :
    legalPatchSuccEquiv 0 primaryK60CContinuousOccurrenceAddress =
      ⟨stationaryHLegalPatchOne, hSlotZero⟩ :=
  by
    simpa [primaryK60CContinuousOccurrenceAddress] using
      thetaSourceOccurrencePatch_address

/-- One-generator synthesis from the continuous profile into the selected
collared face.  It is the existing canonical singleton insertion, not a
basis chosen by classical choice. -/
def primaryK60CGeneratorSynthesis :
    ContinuousThetaCAPCoefficientHilbert →ₗ[ℂ]
      CollaredAPSourceProfileState where
  toFun := canonicalCollaredAPSingleton
  map_add' left right := by
    funext face
    by_cases hface : face = primaryK60CParentFace
    · simp [canonicalCollaredAPSingleton, hface]
    · simp [canonicalCollaredAPSingleton, hface]
  map_smul' scalar profile := by
    funext face
    by_cases hface : face = primaryK60CParentFace
    · simp [canonicalCollaredAPSingleton, hface]
    · simp [canonicalCollaredAPSingleton, hface]

/-- Reading the synthesized collared parent is literally reading the
complete profile at the legal stationary-`H` occurrence. -/
theorem primaryK60CGeneratorSynthesis_parent_eq_occurrence
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    primaryK60CGeneratorSynthesis profile primaryK60CParentFace =
      thetaSourceOccurrenceSeed profile
        primaryK60CContinuousOccurrenceAddress := by
  simp [primaryK60CGeneratorSynthesis,
    canonicalCollaredAPSingleton,
    primaryK60CContinuousOccurrenceAddress,
    thetaSourceOccurrenceSeed]

/-- The one-generator synthesis has the exact finite counting energy of its
continuous input. -/
theorem primaryK60CGeneratorSynthesis_energy
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    (∑ face : CollaredAP2FaceGenerator,
        ‖primaryK60CGeneratorSynthesis profile face‖ ^ 2) =
      ‖profile‖ ^ 2 :=
  canonicalCollaredAPSingleton_energy profile

/-- The K6.0B canonical current visibly retains the same fixed affine source
at the selected collared generator. -/
theorem canonicalCollaredDuhamelCurrent_primaryThetaSource
    (sigma tau : ℝ) (radius depth : ℕ) :
    (canonicalCollaredDuhamelCurrent sigma tau radius depth).thetaSourcePort
        primaryK60CParentFace =
      fusedThetaSourceProfile
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius) := by
  simp [canonicalCollaredDuhamelCurrent,
    canonicalCollaredAPSingleton]

/-- At every positive natural cutoff the selected generator carries a
strictly nonzero local theta-source norm. -/
theorem canonicalCollaredDuhamelCurrent_primaryThetaSource_norm_pos
    (sigma tau : ℝ) (radius depth : ℕ) :
    0 < ‖(CollaredDuhamelCurrent.thetaSourcePort
      (canonicalCollaredDuhamelCurrent sigma tau (radius + 1) depth))
        primaryK60CParentFace‖ := by
  rw [canonicalCollaredDuhamelCurrent_primaryThetaSource]
  apply norm_pos_iff.mpr
  have hradius :
      (0 : ℝ) < (radius + 1 : ℕ) := by
    exact_mod_cast Nat.succ_pos radius
  simpa [fusedThetaSourceProfile, cutoffThetaSourceProfile,
    canonicalFusedHodgeThetaCutoffNat,
    FusedHodgeThetaCutoff.toThetaCutoff] using
      (thetaKernelSourceCutoffProfile_ne_zero hradius)

/-! ## One bundled feasibility checkpoint -/

/-- All finite facts needed to permit K6.1 to attempt the global physical
synthesis.  No global synthesis or inverse is asserted here. -/
structure K60CGeneratorFeasibilityCertificate : Prop where
  continuousAddress :
    legalPatchSuccEquiv 0 primaryK60CContinuousOccurrenceAddress =
      ⟨stationaryHLegalPatchOne, hSlotZero⟩
  physicalParent :
    physicalCollarPair primaryK60CParentFace.1.1 =
      normalizeCAPPointedTilePair
        (hMiddleSeedPair .orientation5)
  physicalChild :
    physicalCollarPair primaryK60CChildState =
      normalizeCAPPointedTilePair
        (hMiddleSelectedFirstChildPair .orientation5)
  collaredRefinement :
    CollaredAP2FaceRefines primaryK60CChildFace
      primaryK60CParentFace
  rawRefinement :
    substitution2Integral
        (forgetCollaredAPFace primaryK60CChildFace)
        (forgetCollaredAPFace primaryK60CParentFace) ≠ 0
  sourceRetention :
    ∀ profile : ContinuousThetaCAPCoefficientHilbert,
      primaryK60CGeneratorSynthesis profile primaryK60CParentFace =
        thetaSourceOccurrenceSeed profile
          primaryK60CContinuousOccurrenceAddress
  sourceEnergy :
    ∀ profile : ContinuousThetaCAPCoefficientHilbert,
      (∑ face : CollaredAP2FaceGenerator,
          ‖primaryK60CGeneratorSynthesis profile face‖ ^ 2) =
        ‖profile‖ ^ 2
  orientationChirality :
    ∀ role : NativeEEPRoleLabelledHyperseam.EEPPortRole,
      physicalCollarRoleTransitionPhase role
          primaryK60CChildState primaryK60CParentFace.1.1 =
        apFaceRoleTransitionPhase role
            (physicalCollarAPSignature primaryK60CChildState).1
            (physicalCollarAPSignature primaryK60CParentFace.1.1).1 *
          star (apFaceRoleTransitionPhase role
            (physicalCollarAPSignature primaryK60CChildState).2
            (physicalCollarAPSignature primaryK60CParentFace.1.1).2)
  canonicalLocalNorm :
    ∀ sigma tau : ℝ, ∀ radius depth : ℕ,
      0 < ‖(CollaredDuhamelCurrent.thetaSourcePort
        (canonicalCollaredDuhamelCurrent sigma tau (radius + 1) depth))
          primaryK60CParentFace‖

theorem k60CGeneratorFeasibilityCertificate :
    K60CGeneratorFeasibilityCertificate where
  continuousAddress := primaryK60CContinuousOccurrenceAddress_legal
  physicalParent := primaryK60CParentFace_physical
  physicalChild := primaryK60CChildState_physical
  collaredRefinement := primaryK60CChildFace_refines
  rawRefinement := primaryK60CChildFace_raw_refinement
  sourceRetention := primaryK60CGeneratorSynthesis_parent_eq_occurrence
  sourceEnergy := primaryK60CGeneratorSynthesis_energy
  orientationChirality := primaryK60C_orientation_chirality_agree
  canonicalLocalNorm :=
    canonicalCollaredDuhamelCurrent_primaryThetaSource_norm_pos

end

end NativeCanonicalEulerCollaredAPDuhamelGeneratorFeasibilityK60C
end AnalyticEEP
end HatHull
end EEPRH
