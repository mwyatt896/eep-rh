import EEPRH.AnalyticEEP.NativeCanonicalEulerPhysicalCollarFiberExtension

/-!
# Gate K3: the memory-retaining collared AP two-complex

The raw oriented AP complex remembers an oriented face but forgets which
normalized contact state supplied that face.  The previous K3 audit proved
that this loss is dynamic: contact states `5` and `13` have the same raw AP
signature and different contact refinements.

This file constructs the corrected finite cover.  A collared two-cell keeps

* one of the fifteen exact contact states;
* which of its two incident faces is being read; and
* the common sixfold frame removed by rigid normalization.

A collared one-cell keeps the same contact state and frame together with an
integral oriented AP edge generator.  The boundary is the raw integral AP
boundary inside each retained fibre.  Explicit forgetful matrices erase the
contact tag and global frame.  A finite theorem proves the degree-one/
degree-two chain-map square.

The exact contact transition is then refined by a sixfold frame cocycle.  A
second finite theorem proves that every retained contact transition admits a
frame and that every collared refinement occurrence projects to a genuine
raw AP face occurrence.  This is the structural collared AP layer only: no
`K_cross`, analytic readout, Gate K4, Xi zero, or critical-line premise is
introduced.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPTwoComplex

open scoped BigOperators
open CAPAPDirectedWords
open CAPAPOrientedCellularChains
open CAPDirectedEdgePairRefinement
open NativeCanonicalEulerPhysicalCollarInclusionGate
open NativeCanonicalEulerPhysicalCollarFiberExtension

noncomputable section

/-! ## The collared cellular generators -/

/-- One of the two oriented AP faces incident to a retained contact state. -/
def physicalCollarSideFace
    (state : PhysicalCollarState) (side : Fin 2) :
    OrientedFaceGenerator :=
  if side = 0 then
    (physicalCollarAPSignature state).1
  else
    (physicalCollarAPSignature state).2

/-- Rotate an integral oriented AP face by a common sixfold frame. -/
def rotateOrientedFaceGenerator
    (frame : Fin 6) (face : OrientedFaceGenerator) :
    OrientedFaceGenerator :=
  (face.1, addLetterRotation frame face.2)

/-- A collared AP two-cell is a contact state, common frame, and incident
face side.  The actual oriented AP face is recovered by
`forgetCollaredAPFace`. -/
abbrev CollaredAP2FaceGenerator :=
  (PhysicalCollarState × Fin 6) × Fin 2

/-- A collared AP one-cell retains the same contact state/common frame and
one integral oriented AP edge generator. -/
abbrev CollaredAP2EdgeGenerator :=
  (PhysicalCollarState × Fin 6) × OrientedEdgeGenerator

theorem card_collaredAP2FaceGenerator :
    Fintype.card CollaredAP2FaceGenerator = 180 := by
  native_decide

theorem card_collaredAP2EdgeGenerator :
    Fintype.card CollaredAP2EdgeGenerator = 2430 := by
  native_decide

/-- Forget collar memory while retaining the physical oriented AP face. -/
def forgetCollaredAPFace
    (face : CollaredAP2FaceGenerator) : OrientedFaceGenerator :=
  rotateOrientedFaceGenerator face.1.2
    (physicalCollarSideFace face.1.1 face.2)

/-! ## Integral cellular boundary and forgetful chain map -/

/-- Integral boundary inside a fixed contact-state/common-frame fibre.  The
edge coordinate is already expressed in the global oriented AP frame. -/
def collaredBoundary2Integral :
    Matrix CollaredAP2EdgeGenerator CollaredAP2FaceGenerator ℤ :=
  fun edge face =>
    if edge.1 = face.1 then
      boundary2Integral edge.2
        (forgetCollaredAPFace face)
    else
      0

/-- Degree-one forgetful matrix.  The global oriented edge is unchanged;
only its contact-state/frame tag is erased. -/
def forgetCollaredAPEdgeIntegral :
    Matrix OrientedEdgeGenerator CollaredAP2EdgeGenerator ℤ :=
  fun rawEdge edge =>
    if rawEdge = edge.2 then 1 else 0

/-- Degree-two forgetful matrix. -/
def forgetCollaredAPFaceIntegral :
    Matrix OrientedFaceGenerator CollaredAP2FaceGenerator ℤ :=
  fun rawFace face =>
    if rawFace = forgetCollaredAPFace face then 1 else 0

/-- Basis form of the forgetful cellular chain-map square.  The proof first
collapses the unique contact-state/frame fibre and the unique global raw
edge/face coordinates; it does not enumerate the full 2,430-by-180 matrix. -/
theorem forgetCollaredAP_boundary_chainMap_entry
    (rawEdge : OrientedEdgeGenerator)
    (face : CollaredAP2FaceGenerator) :
    (forgetCollaredAPEdgeIntegral * collaredBoundary2Integral)
        rawEdge face =
      (boundary2Integral * forgetCollaredAPFaceIntegral)
        rawEdge face := by
  classical
  calc
    (forgetCollaredAPEdgeIntegral * collaredBoundary2Integral)
        rawEdge face =
        boundary2Integral rawEdge (forgetCollaredAPFace face) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Fintype.sum_eq_single face.1]
      · simp only [forgetCollaredAPEdgeIntegral,
          collaredBoundary2Integral, if_pos]
        rw [Fintype.sum_eq_single rawEdge]
        · simp
        · intro other hne
          simp [Ne.symm hne]
      · intro other hne
        simp [collaredBoundary2Integral, hne]
    _ = (boundary2Integral * forgetCollaredAPFaceIntegral)
        rawEdge face := by
      rw [Matrix.mul_apply]
      rw [Fintype.sum_eq_single (forgetCollaredAPFace face)]
      · simp [forgetCollaredAPFaceIntegral]
      · intro other hne
        simp [forgetCollaredAPFaceIntegral, hne]

/-- The memory-rich cellular boundary projects exactly to the raw AP
boundary: `forget₁ ∂ᶜᵒˡ = ∂ forget₂`. -/
theorem forgetCollaredAP_boundary_chainMap :
    forgetCollaredAPEdgeIntegral * collaredBoundary2Integral =
      boundary2Integral * forgetCollaredAPFaceIntegral := by
  funext rawEdge face
  exact forgetCollaredAP_boundary_chainMap_entry rawEdge face

/-! ## The exact refinement frame cocycle -/

/-- A common frame which makes both incident child faces genuine raw AP
children of their respective parent faces. -/
def PhysicalCollarRefinementFrame
    (child parent : PhysicalCollarState) (frame : Fin 6) : Prop :=
  physicalCollarTransition child parent ∧
    ∀ side : Fin 2,
      substitution2Integral
          (rotateOrientedFaceGenerator frame
            (physicalCollarSideFace child side))
          (physicalCollarSideFace parent side) ≠ 0

instance physicalCollarRefinementFrameDecidable
    (child parent : PhysicalCollarState) (frame : Fin 6) :
    Decidable (PhysicalCollarRefinementFrame child parent frame) := by
  unfold PhysicalCollarRefinementFrame
  infer_instance

/-- Select the left or right pointed tile of one incident pair. -/
def pointedPairSideTile
    (pair : CAPPointedTilePair) (side : Fin 2) :
    CAPPointedPatchTower.CAPPointedTile :=
  if side = 0 then pair.left else pair.right

@[simp]
theorem physicalCollarSideFace_eq_pointedPairSideTile
    (state : PhysicalCollarState) (side : Fin 2) :
    physicalCollarSideFace state side =
      pointedTileAPFace
        (pointedPairSideTile (physicalCollarPair state) side) := by
  fin_cases side <;>
    simp [physicalCollarSideFace, pointedPairSideTile,
      physicalCollarAPSignature]

/-- Exact slot presentation of membership in the normalized contact
successor list. -/
theorem mem_normalizedContactSuccessors_iff_slots
    (child parent : CAPPointedTilePair) :
    child ∈ normalizedContactSuccessors parent ↔
      ∃ (leftSlot : ChildSlot parent.left.kind)
        (rightSlot : ChildSlot parent.right.kind),
        capPointedPairHasOppositeContact
            { left := parent.left.refine leftSlot
              right := parent.right.refine rightSlot } = true ∧
          normalizeCAPPointedTilePair
              { left := parent.left.refine leftSlot
                right := parent.right.refine rightSlot } = child := by
  simp [normalizedContactSuccessors,
    capPointedPairChildCandidates]

/-- A pointed child occurrence is a nonzero entry of the integral oriented
AP face substitution. -/
theorem substitution2Integral_pointed_refine_ne_zero
    (parent : CAPPointedPatchTower.CAPPointedTile)
    (slot : ChildSlot parent.kind) :
    substitution2Integral
        (pointedTileAPFace (parent.refine slot))
        (pointedTileAPFace parent) ≠ 0 := by
  rcases parent with ⟨kind, orientation, controlPoint⟩
  change ChildSlot kind at slot
  simp only [pointedTileAPFace,
    CAPPointedPatchTower.CAPPointedTile.refine]
  cases kind <;>
    clear controlPoint <;>
      fin_cases orientation <;>
        fin_cases slot <;>
          decide

/-- Undoing normalization by the discarded common frame recovers both
incident oriented faces exactly. -/
theorem rotate_normalized_pair_side_face
    (pair : CAPPointedTilePair) (side : Fin 2) :
    rotateOrientedFaceGenerator pair.left.orientation
        (pointedTileAPFace
          (pointedPairSideTile
            (normalizeCAPPointedTilePair pair) side)) =
      pointedTileAPFace (pointedPairSideTile pair side) := by
  rcases pair with
    ⟨⟨leftKind, leftOrientation, leftControlPoint⟩,
      ⟨rightKind, rightOrientation, rightControlPoint⟩⟩
  fin_cases side <;>
    fin_cases leftOrientation <;>
      fin_cases rightOrientation <;>
        simp [pointedPairSideTile, normalizeCAPPointedTilePair,
          rotateOrientedFaceGenerator, pointedTileAPFace,
          relativeCAPOrientation, reverseCAPOrientation,
          CAPSourceDisplacementTable.addOrientation,
          addLetterRotation]

/-- Every exact retained contact transition has at least one common
sixfold AP refinement frame.  This is the finite bridge which raw rigid
normalization had discarded. -/
theorem physicalCollarTransition_iff_exists_refinementFrame
    (child parent : PhysicalCollarState) :
    physicalCollarTransition child parent ↔
      ∃ frame : Fin 6,
        PhysicalCollarRefinementFrame child parent frame := by
  constructor
  · intro htransition
    have hmembership :
        physicalCollarPair child ∈
          normalizedContactSuccessors (physicalCollarPair parent) :=
      htransition
    rcases
        (mem_normalizedContactSuccessors_iff_slots
          (physicalCollarPair child)
          (physicalCollarPair parent)).mp hmembership with
      ⟨leftSlot, rightSlot, _, hnormalized⟩
    let candidate : CAPPointedTilePair :=
      { left := (physicalCollarPair parent).left.refine leftSlot
        right := (physicalCollarPair parent).right.refine rightSlot }
    refine ⟨candidate.left.orientation, htransition, ?_⟩
    intro side
    rw [physicalCollarSideFace_eq_pointedPairSideTile,
      physicalCollarSideFace_eq_pointedPairSideTile]
    have hchildPair :
        physicalCollarPair child =
          normalizeCAPPointedTilePair candidate := by
      exact hnormalized.symm
    rw [hchildPair]
    rw [rotate_normalized_pair_side_face]
    fin_cases side
    · exact
        substitution2Integral_pointed_refine_ne_zero
          (physicalCollarPair parent).left leftSlot
    · exact
        substitution2Integral_pointed_refine_ne_zero
          (physicalCollarPair parent).right rightSlot
  · rintro ⟨frame, hframe⟩
    exact hframe.1

/-- A collared refinement occurrence, including the common frame cocycle
rather than only its normalized child state. -/
structure CollaredAPRefinementOccurrence where
  child : PhysicalCollarState
  parent : PhysicalCollarState
  frame : Fin 6
  legal : PhysicalCollarRefinementFrame child parent frame

/-- The common-frame cocycle transported into an arbitrary parent frame. -/
def transportCollaredRefinementFrame
    (parentFrame : Fin 6)
    (occurrence : CollaredAPRefinementOccurrence) : Fin 6 :=
  addLetterRotation parentFrame occurrence.frame

set_option maxHeartbeats 1000000 in
/-- Simultaneous rotation preserves every raw oriented face-substitution
coefficient. -/
theorem substitution2Integral_rotate_both
    (frame : Fin 6)
    (child parent : OrientedFaceGenerator) :
    substitution2Integral
        (rotateOrientedFaceGenerator frame child)
        (rotateOrientedFaceGenerator frame parent) =
      substitution2Integral child parent := by
  rcases child with ⟨childFace, childOrientation⟩
  rcases parent with ⟨parentFace, parentOrientation⟩
  fin_cases frame <;>
    fin_cases childFace <;>
      fin_cases childOrientation <;>
        fin_cases parentFace <;>
          fin_cases parentOrientation <;>
            decide

set_option maxHeartbeats 1000000 in
/-- The sixfold frame transport is associative. -/
theorem rotateOrientedFaceGenerator_comp
    (first second : Fin 6)
    (face : OrientedFaceGenerator) :
    rotateOrientedFaceGenerator first
        (rotateOrientedFaceGenerator second face) =
      rotateOrientedFaceGenerator
        (addLetterRotation first second) face := by
  rcases face with ⟨faceKind, faceOrientation⟩
  fin_cases first <;>
    fin_cases second <;>
      fin_cases faceKind <;>
        fin_cases faceOrientation <;>
          decide

/-- One legal collared occurrence with an ambient parent frame. -/
def CollaredAP2FaceRefines
    (child parent : CollaredAP2FaceGenerator) : Prop :=
  child.2 = parent.2 ∧
    ∃ frame : Fin 6,
      PhysicalCollarRefinementFrame child.1.1 parent.1.1 frame ∧
        child.1.2 = addLetterRotation parent.1.2 frame

instance collaredAP2FaceRefinesDecidable
    (child parent : CollaredAP2FaceGenerator) :
    Decidable (CollaredAP2FaceRefines child parent) := by
  unfold CollaredAP2FaceRefines
  infer_instance

/-- Incidence matrix of the memory-retaining collared face refinement. -/
def collaredSubstitution2Integral :
    Matrix CollaredAP2FaceGenerator CollaredAP2FaceGenerator ℤ :=
  fun child parent =>
    if CollaredAP2FaceRefines child parent then 1 else 0

/-- The refinement frame is a genuine cocycle on global sixfold frames. -/
theorem transportCollaredRefinementFrame_comp
    (base first second : Fin 6) :
    addLetterRotation
        (addLetterRotation base first) second =
      addLetterRotation base
        (addLetterRotation first second) := by
  fin_cases base <;>
    fin_cases first <;>
      fin_cases second <;>
        decide

/-- Every collared face-refinement occurrence projects to a nonzero raw AP
face-substitution occurrence.  No parameter or scalar correction absorbs
the orientation signs. -/
theorem collaredAP2FaceRefines_forget
    {child parent : CollaredAP2FaceGenerator}
    (hrefines : CollaredAP2FaceRefines child parent) :
    substitution2Integral
        (forgetCollaredAPFace child)
        (forgetCollaredAPFace parent) ≠ 0 := by
  rcases hrefines with ⟨hside, frame, hframe, hglobal⟩
  rcases hframe with ⟨_, hraw⟩
  unfold forgetCollaredAPFace
  rw [hside, hglobal,
    ← rotateOrientedFaceGenerator_comp,
    substitution2Integral_rotate_both]
  exact hraw parent.2

/-- Exact structural content completed by this Gate-K3 wave. -/
structure CollaredAPTwoComplexCertificate : Prop where
  boundaryChainMap :
    forgetCollaredAPEdgeIntegral * collaredBoundary2Integral =
      boundary2Integral * forgetCollaredAPFaceIntegral
  everyContactHasFrame :
    ∀ child parent,
      physicalCollarTransition child parent →
        ∃ frame,
          PhysicalCollarRefinementFrame child parent frame
  everyCollaredOccurrenceProjects :
    ∀ {child parent},
      CollaredAP2FaceRefines child parent →
        substitution2Integral
          (forgetCollaredAPFace child)
          (forgetCollaredAPFace parent) ≠ 0

theorem collaredAPTwoComplexCertificate :
    CollaredAPTwoComplexCertificate where
  boundaryChainMap := forgetCollaredAP_boundary_chainMap
  everyContactHasFrame := by
    intro child parent htransition
    exact
      (physicalCollarTransition_iff_exists_refinementFrame
        child parent).mp htransition
  everyCollaredOccurrenceProjects :=
    collaredAP2FaceRefines_forget

end

end NativeCanonicalEulerCollaredAPTwoComplex
end AnalyticEEP
end HatHull
end EEPRH
