import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPDuhamelGeneratorFeasibilityK60C

/-!
# Gate K6.1 stop condition: the local synthesis does not extend injectively

Wave K6.0C authenticates one continuous occurrence address and one collared
phase-5 face.  The only global continuous linear map determined by that data
is therefore the composite

* read the positive profile at the authenticated occurrence;
* project the positive four-channel fibre to its native two-channel fibre;
* insert that fibre at the authenticated phase-5 collared face.

This file proves that composite is bounded and complex linear, but is not
injective on the stated K6.1 domain.  A profile supported at the distinct,
equally legal stationary-`H` slot one is a nonzero kernel vector.

Consequently K6.1 may not define the requested inverse on the full positive
occurrence space from the K6.0C certificate alone.  Continuing requires a
new authenticated global collar-aware occurrence crosswalk (and proofs that
the scale, return, and fixed source ports all lie in its range).  Choosing an
arbitrary assignment or Hilbert basis would violate the K6 plan's stop
conditions.

No Xi zero, admission premise, critical-line law, or RH statement is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPDuhamelPhysicalSynthesisK61Obstruction

open MetaTile
open NativeCanonicalEulerCollaredAPDuhamelGeneratorFeasibilityK60C
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerCollaredAPTwoComplex
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeContinuousThetaCAPHilbertCarrier
open NativeHilbertFoldObstruction
open NativeProfileFaithfulHatThetaSourceSystemNode

noncomputable section

local instance legalPatchTwoDecidableEq :
    DecidableEq (hierarchySystem.LegalPatch 2) :=
  Classical.decEq _

/-! ## A second exact legal continuous occurrence -/

/-- Slot one of the same published stationary-`H` substitution. -/
def k61AlternateHSlot : ChildSlot H :=
  ⟨1, by decide⟩

/-- The legal child occurrence adjacent in the typed substitution list to
the source occurrence selected in K6.0C. -/
def k61AlternateContinuousOccurrenceAddress :
    hierarchySystem.LegalPatch 2 :=
  (legalPatchSuccEquiv 0).symm
    ⟨stationaryHLegalPatchOne, k61AlternateHSlot⟩

/-- The alternate address has its declared exact parent and slot. -/
theorem k61AlternateContinuousOccurrenceAddress_legal :
    legalPatchSuccEquiv 0 k61AlternateContinuousOccurrenceAddress =
      ⟨stationaryHLegalPatchOne, k61AlternateHSlot⟩ :=
  (legalPatchSuccEquiv 0).apply_symm_apply _

/-- Slot one and the authenticated source slot zero are distinct legal
occurrences. -/
theorem k61AlternateContinuousOccurrenceAddress_ne_primary :
    k61AlternateContinuousOccurrenceAddress ≠
      primaryK60CContinuousOccurrenceAddress := by
  intro heq
  have haddress := congrArg (legalPatchSuccEquiv 0) heq
  rw [k61AlternateContinuousOccurrenceAddress_legal,
    primaryK60CContinuousOccurrenceAddress_legal] at haddress
  have hslot : k61AlternateHSlot = hSlotZero :=
    eq_of_heq (Sigma.mk.inj_iff.mp haddress).2
  exact (by decide : k61AlternateHSlot ≠ hSlotZero) hslot

/-! ## The maximal synthesis determined by the K6.0C data -/

/-- Read the one authenticated occurrence and forget only the redundant
positive channels through the already-proved split projection. -/
def k61Phase5OccurrenceRead :
    PositiveThetaProfileOccurrenceHilbert 0 →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  continuousThetaCAPPositiveProjection.comp
    (PiLp.proj (𝕜 := ℂ) 2
      (fun _ : hierarchySystem.LegalPatch 2 ↦
        ContinuousThetaCAPPositiveHilbert)
      primaryK60CContinuousOccurrenceAddress)

/-- The bounded phase-5-only extension forced by the currently
authenticated K6.0C data. -/
def k61Phase5OnlySynthesis :
    PositiveThetaProfileOccurrenceHilbert 0 →L[ℂ]
      CollaredAPSourceProfileState :=
  (ContinuousLinearMap.single ℂ
      (fun _ : CollaredAP2FaceGenerator ↦
        ContinuousThetaCAPCoefficientHilbert)
      primaryK60CParentFace).comp
    k61Phase5OccurrenceRead

/-- The composite has the explicit operator-norm bound inherited from its
three already-bounded factors. -/
theorem norm_k61Phase5OnlySynthesis_le :
    ‖k61Phase5OnlySynthesis‖ ≤
      ‖continuousThetaCAPPositiveProjection‖ *
        ‖PiLp.proj (𝕜 := ℂ) 2
          (fun _ : hierarchySystem.LegalPatch 2 ↦
            ContinuousThetaCAPPositiveHilbert)
          primaryK60CContinuousOccurrenceAddress‖ := by
  unfold k61Phase5OnlySynthesis k61Phase5OccurrenceRead
  calc
    _ ≤ ‖ContinuousLinearMap.single ℂ
          (fun _ : CollaredAP2FaceGenerator ↦
            ContinuousThetaCAPCoefficientHilbert)
          primaryK60CParentFace‖ *
        ‖continuousThetaCAPPositiveProjection.comp
          (PiLp.proj (𝕜 := ℂ) 2
            (fun _ : hierarchySystem.LegalPatch 2 ↦
              ContinuousThetaCAPPositiveHilbert)
            primaryK60CContinuousOccurrenceAddress)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 *
        (‖continuousThetaCAPPositiveProjection‖ *
          ‖PiLp.proj (𝕜 := ℂ) 2
            (fun _ : hierarchySystem.LegalPatch 2 ↦
              ContinuousThetaCAPPositiveHilbert)
            primaryK60CContinuousOccurrenceAddress‖) := by
      gcongr
      · exact ContinuousLinearMap.norm_single_le_one _ _ _
      · exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = _ := one_mul _

/-! ## Exact nonzero kernel vector -/

/-- Put one positive continuous fibre at the distinct legal slot-one
occurrence. -/
def k61AlternateOccurrenceVector
    (value : ContinuousThetaCAPPositiveHilbert) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  PiLp.single 2 k61AlternateContinuousOccurrenceAddress value

/-- A nonzero fibre gives a nonzero alternate occurrence vector. -/
theorem k61AlternateOccurrenceVector_ne_zero
    {value : ContinuousThetaCAPPositiveHilbert}
    (hvalue : value ≠ 0) :
    k61AlternateOccurrenceVector value ≠ 0 := by
  intro hzero
  have hcoordinate := congrArg
    (fun state : PositiveThetaProfileOccurrenceHilbert 0 =>
      state k61AlternateContinuousOccurrenceAddress) hzero
  simp [k61AlternateOccurrenceVector] at hcoordinate
  exact hvalue hcoordinate

/-- The K6.0C-determined synthesis cannot see the alternate legal
occurrence. -/
@[simp] theorem k61Phase5OnlySynthesis_alternate_eq_zero
    (value : ContinuousThetaCAPPositiveHilbert) :
    k61Phase5OnlySynthesis
        (k61AlternateOccurrenceVector value) = 0 := by
  have hread :
      k61Phase5OccurrenceRead
          (k61AlternateOccurrenceVector value) = 0 := by
    change continuousThetaCAPPositiveProjection
      ((PiLp.single 2 k61AlternateContinuousOccurrenceAddress value :
          PositiveThetaProfileOccurrenceHilbert 0)
        primaryK60CContinuousOccurrenceAddress) = 0
    rw [PiLp.single_eq_of_ne' (p := 2)
      k61AlternateContinuousOccurrenceAddress_ne_primary]
    exact map_zero continuousThetaCAPPositiveProjection
  change (ContinuousLinearMap.single ℂ
      (fun _ : CollaredAP2FaceGenerator ↦
        ContinuousThetaCAPCoefficientHilbert)
      primaryK60CParentFace)
        (k61Phase5OccurrenceRead
          (k61AlternateOccurrenceVector value)) = 0
  rw [hread]
  exact map_zero _

/-- A concrete nonzero native coefficient profile, at fixed radius one,
used only to witness the kernel. -/
def k61ConcreteNonzeroCoefficientProfile :
    ContinuousThetaCAPCoefficientHilbert :=
  fusedThetaSourceProfile
    (canonicalFusedHodgeThetaCutoffNat 0 0 1)

theorem k61ConcreteNonzeroCoefficientProfile_ne_zero :
    k61ConcreteNonzeroCoefficientProfile ≠ 0 := by
  have hnorm :=
    canonicalCollaredDuhamelCurrent_primaryThetaSource_norm_pos
      0 0 0 0
  rw [canonicalCollaredDuhamelCurrent_primaryThetaSource] at hnorm
  apply norm_pos_iff.mp
  simpa [k61ConcreteNonzeroCoefficientProfile] using hnorm

/-- Its canonical positive lift is likewise nonzero because the positive
embedding has the proved left inverse. -/
def k61ConcreteNonzeroPositiveProfile :
    ContinuousThetaCAPPositiveHilbert :=
  continuousThetaCAPPositiveEmbedding
    k61ConcreteNonzeroCoefficientProfile

theorem k61ConcreteNonzeroPositiveProfile_ne_zero :
    k61ConcreteNonzeroPositiveProfile ≠ 0 := by
  intro hzero
  apply k61ConcreteNonzeroCoefficientProfile_ne_zero
  have hleft := continuousThetaCAPPositiveProjection_leftInverse
    k61ConcreteNonzeroCoefficientProfile
  rw [show continuousThetaCAPPositiveEmbedding
      k61ConcreteNonzeroCoefficientProfile = 0 from hzero,
    map_zero] at hleft
  exact hleft.symm

/-- The exact K6.1 stop condition: the only bounded global extension
determined by K6.0C is not injective on the requested occurrence space. -/
theorem not_injective_k61Phase5OnlySynthesis :
    ¬ Function.Injective k61Phase5OnlySynthesis := by
  intro hinjective
  apply k61AlternateOccurrenceVector_ne_zero
    k61ConcreteNonzeroPositiveProfile_ne_zero
  apply hinjective
  simp

/-! ## Bundled obstruction checkpoint -/

/-- Machine-checked K6.1 obstruction: boundedness succeeds, but injectivity
fails before a physical range inverse can be defined. -/
structure K61PhysicalSynthesisObstructionCertificate : Prop where
  alternateLegal :
    legalPatchSuccEquiv 0 k61AlternateContinuousOccurrenceAddress =
      ⟨stationaryHLegalPatchOne, k61AlternateHSlot⟩
  alternateDistinct :
    k61AlternateContinuousOccurrenceAddress ≠
      primaryK60CContinuousOccurrenceAddress
  bounded :
    ‖k61Phase5OnlySynthesis‖ ≤
      ‖continuousThetaCAPPositiveProjection‖ *
        ‖PiLp.proj (𝕜 := ℂ) 2
          (fun _ : hierarchySystem.LegalPatch 2 ↦
            ContinuousThetaCAPPositiveHilbert)
          primaryK60CContinuousOccurrenceAddress‖
  noninjective : ¬ Function.Injective k61Phase5OnlySynthesis

theorem k61PhysicalSynthesisObstructionCertificate :
    K61PhysicalSynthesisObstructionCertificate where
  alternateLegal := k61AlternateContinuousOccurrenceAddress_legal
  alternateDistinct :=
    k61AlternateContinuousOccurrenceAddress_ne_primary
  bounded := norm_k61Phase5OnlySynthesis_le
  noninjective := not_injective_k61Phase5OnlySynthesis

end

end NativeCanonicalEulerCollaredAPDuhamelPhysicalSynthesisK61Obstruction
end AnalyticEEP
end HatHull
end EEPRH
