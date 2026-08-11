import EEPRH.AnalyticEEP.NativeCanonicalEulerClosedFormCrossRoleStructuralCommutation
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeCarrier
import EEPRH.HatHull.CAPDirectedEdgePairRefinement
import EEPRH.HatHull.CAPQECCPhysicalHBacktrackRefinement

/-!
# Gate K3: the physical-collar inclusion variance check

Gate K2 acts on the twenty-four oriented AP faces.  The proposed Gate K3
asked for an isometric *inclusion* of the fifteen-state normalized contact
automaton into that raw AP carrier.

This file performs the first mandatory finite check before defining such an
operator.  The check is decisive: the contact automaton retains relative
control-point/collar memory which the raw AP face labels forget.  In
particular, carrier states `5` and `13` are distinct exact pointed pairs, but
have the same ordered pair of oriented AP terminal-face labels.  The same
phenomenon also occurs for states `8` and `14`.

Consequently the canonical forgetful map from collared states to raw AP
labels is not injective.  Any map derived only from those AP labels also
fails to be injective, and therefore cannot be the requested isometric
embedding.  The correct variance is a collared AP *cover* equipped with a
forgetful projection to the raw AP complex.  An isometric inclusion can only
target a carrier which retains the collar fibre; assigning arbitrary
orthogonal raw-AP labels would not be authenticated geometry.

No spectral parameter, Xi zero, desired Green sign, admission premise,
critical-line law, or RH theorem occurs here.  Gate K4 is not entered.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerPhysicalCollarInclusionGate

open MetaTile
open CAPAPFaceSubstitution
open CAPAPOrientedCellularChains
open CAPDirectedEdgePairRefinement
open CAPPointedPatchTower
open NativeCanonicalEulerClosedFormCrossRoleStructuralCommutation

noncomputable section

/-! ## The exact fifteen-state carrier and its raw AP label -/

/-- Index type of the exact normalized contact carrier. -/
abbrev PhysicalCollarState := Fin 15

/-- The exact pointed pair stored at one carrier index. -/
def physicalCollarPair
    (state : PhysicalCollarState) : CAPPointedTilePair :=
  hMiddleNormalizedContactCarrier.get
    (Fin.cast (by decide) state)

/-- Oriented AP face label obtained by forgetting the control point of one
pointed metatile. -/
def pointedTileAPFace
    (tile : CAPPointedTile) : OrientedFaceGenerator :=
  (metaTileFace tile.kind, tile.orientation)

/-- The strongest raw terminal-face label available for one contact state:
retain both incident face types and both sixfold orientations, but forget
their relative control point. -/
def physicalCollarAPSignature
    (state : PhysicalCollarState) :
    OrientedFaceGenerator × OrientedFaceGenerator :=
  (pointedTileAPFace (physicalCollarPair state).left,
    pointedTileAPFace (physicalCollarPair state).right)

/-! ## Two exact label collisions -/

/-- First state in the orientation-two `F/F` collision. -/
def collarCollisionStateA : PhysicalCollarState := ⟨5, by decide⟩

/-- Second state in the orientation-two `F/F` collision. -/
def collarCollisionStateB : PhysicalCollarState := ⟨13, by decide⟩

/-- The two exact pointed pairs are distinct because their relative control
points differ. -/
theorem collarCollision_pair_ne :
    physicalCollarPair collarCollisionStateA ≠
      physicalCollarPair collarCollisionStateB := by
  decide

/-- The raw AP complex assigns the two distinct states the same complete
ordered pair of terminal face/orientation labels. -/
theorem collarCollision_signature_eq :
    physicalCollarAPSignature collarCollisionStateA =
      physicalCollarAPSignature collarCollisionStateB := by
  decide

/-- The two indices themselves are distinct. -/
theorem collarCollision_state_ne :
    collarCollisionStateA ≠ collarCollisionStateB := by
  decide

/-- The canonical forgetful map to raw AP terminal labels is not injective. -/
theorem not_injective_physicalCollarAPSignature :
    ¬ Function.Injective physicalCollarAPSignature := by
  intro hinjective
  exact collarCollision_state_ne
    (hinjective collarCollision_signature_eq)

/-! ## No AP-label-derived inclusion can be an embedding -/

/-- A state map is raw-AP-label-derived when it factors through the complete
ordered terminal-face signature above. -/
def FactorsThroughRawAPSignature
    {Target : Type*}
    (candidate : PhysicalCollarState → Target) : Prop :=
  ∃ read :
      (OrientedFaceGenerator × OrientedFaceGenerator) → Target,
    candidate = read ∘ physicalCollarAPSignature

/-- Every raw-AP-label-derived state map collapses the explicit pair of
distinct collar states. -/
theorem not_injective_of_factorsThroughRawAPSignature
    {Target : Type*}
    (candidate : PhysicalCollarState → Target)
    (hfactor : FactorsThroughRawAPSignature candidate) :
    ¬ Function.Injective candidate := by
  rcases hfactor with ⟨read, rfl⟩
  intro hinjective
  apply collarCollision_state_ne
  apply hinjective
  simp only [Function.comp_apply]
  rw [collarCollision_signature_eq]

/-- The exact data required by the originally proposed raw-AP inclusion. -/
structure RawAPPhysicalCollarInclusion where
  includeState : PhysicalCollarState →
    OrientedFaceGenerator × OrientedFaceGenerator
  labelDerived : FactorsThroughRawAPSignature includeState
  injective : Function.Injective includeState

/-- Gate K3 cannot be inhabited with the proposed raw AP codomain. -/
theorem no_rawAPPhysicalCollarInclusion :
    ¬ Nonempty RawAPPhysicalCollarInclusion := by
  rintro ⟨inclusion⟩
  exact
    (not_injective_of_factorsThroughRawAPSignature
      inclusion.includeState inclusion.labelDerived)
      inclusion.injective

/-! ## What remains lossless and what the repair must retain -/

/-- The selected physical seam itself still refines by exact reversal at
every depth.  The obstruction is not loss of that theorem; it is loss of the
additional collar-state fibre under raw AP projection. -/
theorem selectedPhysicalSeam_refinesByReversal
    (depth : ℕ) :
    CAPQECCPhysicalHBacktrackRefinement.negativeXRefinementPath depth =
      CAPQECCPhysicalHBacktrackRefinement.reverseDirectedWord
        (CAPQECCPhysicalHBacktrackRefinement.positiveXRefinementPath depth) :=
  CAPQECCPhysicalHBacktrackRefinement.negativeXRefinementPath_eq_reverse depth

/-- A corrected target must retain both an authenticated raw AP label and
the finite collar-memory fibre.  This is a type-level statement only; it does
not manufacture the still-missing physical/fractile crosswalk. -/
abbrev CollaredAPGenerator :=
  (OrientedFaceGenerator × OrientedFaceGenerator) × PhysicalCollarState

/-- Lossless tagged embedding into the corrected collared AP carrier. -/
def includeCollarMemory
    (state : PhysicalCollarState) : CollaredAPGenerator :=
  (physicalCollarAPSignature state, state)

/-- Retaining the collar tag makes the corrected embedding injective. -/
theorem includeCollarMemory_injective :
    Function.Injective includeCollarMemory := by
  intro left right equality
  exact congrArg Prod.snd equality

/-- Forgetting the collar tag recovers exactly the raw AP signature. -/
theorem includeCollarMemory_forget :
    (fun entry : CollaredAPGenerator => entry.1) ∘
        includeCollarMemory =
      physicalCollarAPSignature := by
  rfl

/-!
The next K3 repair must define the collared substitution on
`CollaredAPGenerator`, prove that `includeCollarMemory` intertwines it with
the existing AP substitution after `includeCollarMemory_forget`, and then
construct `K_cross,n` on that retained-fibre carrier.  The current source
does not provide the physical/fractile crosswalk needed for that theorem,
and the independent fixed-source Weyl response is not yet identified with
the fused theta response.  Those facts are deliberately not encoded as
fields or assumptions here.
-/

end

end NativeCanonicalEulerPhysicalCollarInclusionGate
end AnalyticEEP
end HatHull
end EEPRH
