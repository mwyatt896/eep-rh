import EEPRH.HatHull.CAPFWindowFirstReturnPackingReduction
import EEPRH.HatHull.CAPFWindowFirstReturnSeparation
import EEPRH.HatHull.CAPFWindowAsynchronousContactFinite
import EEPRH.HatHull.CAPRegularHexagonUpperBound
import EEPRH.HatHull.CAPFWindowFiniteTerminalPacking

/-!
# A finite stopped-contact interface for first-divergent CAP returns

The three-support Bellman carrier is too coarse: two distinct incoming
`H` occurrences have identical transported three-support bodies.  This file
therefore uses two strictly sharper pieces of information.

* Every reachable tail is retained inside the componentwise six-support CAP
  polyhedron, and this containment is propagated through the exact typed
  finite word.
* Branch pairs not eliminated by those polyhedra are represented by the
  finite stopped-contact coefficient carrier proved in
  `CAPFWindowAsynchronousContactFinite`.

The finite carrier is proof-theoretic: it follows from the full rank-four
Minkowski lattice and contains all depths.  No cutoff or sampled theorem is
used.  As a first nontrivial elimination, the complete `H⁰`-head and
`P¹`-head return languages are separated below, for arbitrary tail depths.
-/

namespace EEPRH.HatHull.CAPFWindowFirstDivergentPacking

open Set
open MetaTile
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPFWindowTriangleVertices
open CAPFWindowTriangleUpperBound
open CAPFWindowTriangleReturnCover
open CAPFWindowFirstReturn
open CAPFWindowFirstReturnTopology
open CAPFWindowFirstReturnPacking
open CAPFWindowFirstReturnPackingReduction
open CAPFWindowFirstReturnSeparation
open CAPWindowContactScaffold
open CAPFWindowSynchronousContactFinite
open CAPFWindowAsynchronousContactFinite
open CAPFWindowFiniteTerminalPacking
open CAPRegularHexagonUpperBound
open CAPSourceDisplacementTable
open CAPDensityAlgebra
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

set_option maxHeartbeats 2500000
set_option maxRecDepth 100000

/-! ## The finite all-depth stopped-contact carrier -/

/-- Coefficient shifts that can occur at a stopped synchronous or
asynchronous triangle contact. -/
def stoppedContactShiftCarrier : Set CAPCoeff :=
  {shift |
    SynchronouslyReachableShift shift ∧
      StoppedTriangleContact shift}

theorem stoppedContactShiftCarrier_finite :
    stoppedContactShiftCarrier.Finite := by
  exact finite_stoppedTriangleContactShifts

/--
Finite first-divergent state interface.  The two head edges are retained as
finite tags; the coefficient coordinate ranges over the exact all-depth
stopped-contact carrier.
-/
def firstDivergentStoppedStateCarrier :
    Set ((CAPWindowEdge × CAPWindowEdge) × CAPCoeff) :=
  {state |
    state.1.1 ≠ state.1.2 ∧
      state.2 ∈ stoppedContactShiftCarrier}

theorem firstDivergentStoppedStateCarrier_finite :
    firstDivergentStoppedStateCarrier.Finite := by
  let productCarrier :
      Set ((CAPWindowEdge × CAPWindowEdge) × CAPCoeff) :=
    (Set.univ ×ˢ Set.univ) ×ˢ stoppedContactShiftCarrier
  have hproduct : productCarrier.Finite :=
    (Set.finite_univ.prod Set.finite_univ).prod
      stoppedContactShiftCarrier_finite
  apply hproduct.subset
  rintro ⟨⟨leftHead, rightHead⟩, shift⟩ membership
  exact ⟨⟨Set.mem_univ leftHead,
      Set.mem_univ rightHead⟩, membership.2⟩

/-! ## A six-support reachable-tail carrier -/

theorem convex_capComponentUpperPolyhedron
    (component : CAPWindowClass) :
    Convex ℝ (capComponentUpperPolyhedron component) := by
  intro left leftMembership right rightMembership
    a b ha hb hab direction
  rw [capHexSupport_add,
    capHexSupport_smul, capHexSupport_smul]
  have hleft := leftMembership direction
  have hright := rightMembership direction
  calc
    a * capHexSupport direction left +
          b * capHexSupport direction right ≤
        a * capComponentSupportBound component direction +
          b * capComponentSupportBound component direction :=
      add_le_add
        (mul_le_mul_of_nonneg_left hleft ha)
        (mul_le_mul_of_nonneg_left hright hb)
    _ = (a + b) *
          capComponentSupportBound component direction := by ring
    _ = capComponentSupportBound component direction := by
      rw [hab, one_mul]

/-- The source triangle is contained in the sharper six-support `F⁰`
carrier. -/
theorem sourceT_subset_f0ComponentUpperPolyhedron :
    sourceT ⊆
      capComponentUpperPolyhedron f0WindowClass := by
  apply convexHull_min
  · intro point pointMembership
    exact
      capInternalWindows_subset_componentUpperPolyhedron
        f0WindowClass
        (f0SourceTriangle_subset_window pointMembership)
  · exact convex_capComponentUpperPolyhedron f0WindowClass

/-- Every exact finite word transports the six-support carrier of its
terminal component into the carrier of its initial component. -/
theorem windowWordAffine_mem_componentUpperPolyhedron
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word : CAPWindowFiniteWord depth initial terminal)
    (point : CAPProjectionPlane)
    (membership :
      point ∈ capComponentUpperPolyhedron terminal) :
    windowWordAffine word point ∈
      capComponentUpperPolyhedron initial := by
  induction word with
  | nil component =>
      simpa [windowWordAffine] using membership
  | @cons depth initial next terminal edge
      target_eq source_eq tail inductionHypothesis =>
      change
        edgeAffine edge (windowWordAffine tail point) ∈
          capComponentUpperPolyhedron initial
      have tailMembership :
          windowWordAffine tail point ∈
            capComponentUpperPolyhedron (edgeSource edge) := by
        rw [source_eq]
        exact inductionHypothesis membership
      have imageMembership :=
        edgeAffine_mem_componentUpperPolyhedron edge _ tailMembership
      simpa only [target_eq] using imageMembership

/-- Every authenticated first-passage triangle lies in the sharper
six-support carrier of its initial component. -/
theorem firstPassageTriangle_subset_componentUpperPolyhedron
    {depth : ℕ}
    {initial : CAPWindowClass}
    (word : CAPF0FirstPassageWord depth initial) :
    firstPassageTriangle word ⊆
      capComponentUpperPolyhedron initial := by
  rintro point ⟨sourcePoint, sourceMembership, rfl⟩
  exact
    windowWordAffine_mem_componentUpperPolyhedron
      word.toFiniteWord sourcePoint
      (sourceT_subset_f0ComponentUpperPolyhedron
        sourceMembership)

/-! ## Transported six-support bounds -/

/-- Six-support ledger of one affine image of one component carrier. -/
def edgeHexImageSupportBound
    (edge : CAPWindowEdge)
    (direction : Fin 6) : ℝ :=
  capHexSupport direction (edgeInternalTranslation edge) +
    etaConjReal *
      capComponentSupportBound
        (edgeSource edge) direction

theorem capHexSupport_le_edgeHexImageSupportBound_of_mem
    (edge : CAPWindowEdge)
    (direction : Fin 6)
    {point : CAPProjectionPlane}
    (membership :
      point ∈ edgeAffine edge ''
        capComponentUpperPolyhedron (edgeSource edge)) :
    capHexSupport direction point ≤
      edgeHexImageSupportBound edge direction := by
  rcases membership with ⟨sourcePoint, sourceMembership, rfl⟩
  rw [edgeAffine, capHexSupport_add,
    capHexSupport_smul]
  calc
    etaConjReal * capHexSupport direction sourcePoint +
          capHexSupport direction (edgeInternalTranslation edge) ≤
        etaConjReal *
            capComponentSupportBound (edgeSource edge) direction +
          capHexSupport direction (edgeInternalTranslation edge) :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          (sourceMembership direction)
          etaConjReal_pos.le)
        le_rfl
    _ = edgeHexImageSupportBound edge direction := by
      rw [edgeHexImageSupportBound]
      ring

/-! ## An all-depth `H⁰` versus `P¹` branch elimination -/

/-- Slot five of `H⁰`, an incoming occurrence for `F⁰`. -/
def h0HeadEdge : CAPWindowEdge :=
  ⟨(H, 0), ⟨5, by decide⟩⟩

/-- Slot zero of `P¹`, another incoming occurrence for `F⁰`. -/
def p1HeadEdge : CAPWindowEdge :=
  ⟨(P, 1), ⟨0, by decide⟩⟩

/-- Slot seven of `H⁴`, an incoming occurrence for `F⁰`. -/
def h4HeadEdge : CAPWindowEdge :=
  ⟨(H, 4), ⟨7, by decide⟩⟩

/-- Slot nine of `H²`, an incoming occurrence for `F⁰`. -/
def h2HeadEdge : CAPWindowEdge :=
  ⟨(H, 2), ⟨9, by decide⟩⟩

/-- Slot four of `P⁴`, an incoming occurrence for `F⁰`. -/
def p4HeadEdge : CAPWindowEdge :=
  ⟨(P, 4), ⟨4, by decide⟩⟩

/-- Slot zero of `F¹`, an incoming occurrence for `F⁰`. -/
def f1HeadEdge : CAPWindowEdge :=
  ⟨(F, 1), ⟨0, by decide⟩⟩

/-- Slot four of `F⁰`, the immediate first-return loop. -/
def f0HeadEdge : CAPWindowEdge :=
  ⟨(F, 0), ⟨4, by decide⟩⟩

/-- Slot five of `F⁴`, an incoming occurrence for `F⁰`. -/
def f4HeadEdge : CAPWindowEdge :=
  ⟨(F, 4), ⟨5, by decide⟩⟩

/-- The exact eight-element incoming-head carrier of `F⁰`. -/
def f0IncomingHeadSet : Finset CAPWindowEdge :=
  {h0HeadEdge, h4HeadEdge, h2HeadEdge,
    p1HeadEdge, p4HeadEdge,
    f1HeadEdge, f0HeadEdge, f4HeadEdge}

/-- Exhaustive source-table classification of every incoming edge of `F⁰`.
This is an exact finite theorem over all 132 oriented occurrence edges, not
a search cutoff. -/
theorem f0IncomingHeadSet_exact :
    ∀ edge : CAPWindowEdge,
      edge ∈ f0IncomingHeadSet ↔
        edgeTarget edge = f0WindowClass := by
  decide

theorem card_f0IncomingHeadSet :
    f0IncomingHeadSet.card = 8 := by
  decide

@[simp] theorem h0HeadEdge_source :
    edgeSource h0HeadEdge = (H, 0) := rfl

@[simp] theorem p1HeadEdge_source :
    edgeSource p1HeadEdge = (P, 1) := rfl

@[simp] theorem h0HeadEdge_target :
    edgeTarget h0HeadEdge = f0WindowClass := by decide

@[simp] theorem p1HeadEdge_target :
    edgeTarget p1HeadEdge = f0WindowClass := by decide

theorem h0HeadEdge_translation :
    edgeInternalTranslation h0HeadEdge =
      capInternalProjection (capMk 0 (-2) 0 (-2)) := by
  unfold edgeInternalTranslation h0HeadEdge
  congr 1

theorem p1HeadEdge_translation :
    edgeInternalTranslation p1HeadEdge =
      capInternalProjection (capMk (-2) 3 1 (-3)) := by
  unfold edgeInternalTranslation p1HeadEdge
  congr 1

theorem h0HeadEdge_supportBound_three :
    edgeHexImageSupportBound h0HeadEdge 3 =
      Real.sqrt 3 * (4 - 11 * etaConjReal) := by
  rw [edgeHexImageSupportBound, h0HeadEdge_source,
    h0HeadEdge_translation]
  have hphi : capPhiReal = 2 - etaConjReal := by
    linarith [etaConjReal_eq_two_sub_capPhiReal]
  simp [capComponentSupportBound,
    capReferenceSupportValue,
    referenceSupportDirection,
    capHexSupport,
    capInternalProjection_apply,
    CAPMinkowskiTorus.internalRealEmbedding,
    CAPMinkowskiTorus.internalImagEmbedding,
    CAPMinkowskiTorus.capRealFrequency,
    CAPMinkowskiTorus.capXiFrequency,
    contractingCoordinate, capMk]
  rw [hphi]
  ring_nf
  rw [show etaConjReal ^ 2 = 3 * etaConjReal - 1 by
    nlinarith [etaConjReal_relation]]
  ring

theorem h0HeadEdge_supportBound_two :
    edgeHexImageSupportBound h0HeadEdge 2 =
      Real.sqrt 3 * (4 - 14 * etaConjReal) := by
  rw [edgeHexImageSupportBound, h0HeadEdge_source,
    h0HeadEdge_translation]
  have hphi : capPhiReal = 2 - etaConjReal := by
    linarith [etaConjReal_eq_two_sub_capPhiReal]
  simp [capComponentSupportBound,
    capReferenceSupportValue,
    referenceSupportDirection,
    capHexSupport,
    capInternalProjection_apply,
    CAPMinkowskiTorus.internalRealEmbedding,
    CAPMinkowskiTorus.internalImagEmbedding,
    CAPMinkowskiTorus.capRealFrequency,
    CAPMinkowskiTorus.capXiFrequency,
    contractingCoordinate, capMk]
  rw [hphi]
  ring_nf
  rw [show etaConjReal ^ 2 = 3 * etaConjReal - 1 by
    nlinarith [etaConjReal_relation]]
  ring

theorem p1HeadEdge_supportBound_zero :
    edgeHexImageSupportBound p1HeadEdge 0 =
      Real.sqrt 3 * (3 - 6 * etaConjReal) := by
  rw [edgeHexImageSupportBound, p1HeadEdge_source,
    p1HeadEdge_translation]
  have hphi : capPhiReal = 2 - etaConjReal := by
    linarith [etaConjReal_eq_two_sub_capPhiReal]
  simp [capComponentSupportBound,
    capReferenceSupportValue,
    referenceSupportDirection,
    capHexSupport,
    capInternalProjection_apply,
    CAPMinkowskiTorus.internalRealEmbedding,
    CAPMinkowskiTorus.internalImagEmbedding,
    CAPMinkowskiTorus.capRealFrequency,
    CAPMinkowskiTorus.capXiFrequency,
    contractingCoordinate, capMk]
  rw [hphi]
  ring_nf
  rw [show etaConjReal ^ 2 = 3 * etaConjReal - 1 by
    nlinarith [etaConjReal_relation]]
  ring

theorem p1HeadEdge_supportBound_five :
    edgeHexImageSupportBound p1HeadEdge 5 =
      Real.sqrt 3 * (11 * etaConjReal - 3) := by
  rw [edgeHexImageSupportBound, p1HeadEdge_source,
    p1HeadEdge_translation]
  have hphi : capPhiReal = 2 - etaConjReal := by
    linarith [etaConjReal_eq_two_sub_capPhiReal]
  simp [capComponentSupportBound,
    capReferenceSupportValue,
    referenceSupportDirection,
    capHexSupport,
    capInternalProjection_apply,
    CAPMinkowskiTorus.internalRealEmbedding,
    CAPMinkowskiTorus.internalImagEmbedding,
    CAPMinkowskiTorus.capRealFrequency,
    CAPMinkowskiTorus.capXiFrequency,
    contractingCoordinate, capMk]
  rw [hphi]
  ring_nf
  rw [show etaConjReal ^ 2 = 3 * etaConjReal - 1 by
    nlinarith [etaConjReal_relation]]
  ring

@[simp] theorem p4HeadEdge_sourceCoefficient :
    sourceChildDisplacementCoefficient P p4HeadEdge.2 =
      capMk 0 3 3 (-9) := by
  decide

@[simp] theorem f4HeadEdge_sourceCoefficient :
    sourceChildDisplacementCoefficient F f4HeadEdge.2 =
      capMk 0 3 3 (-9) := by
  decide

@[simp] theorem h4HeadEdge_sourceCoefficient :
    sourceChildDisplacementCoefficient H h4HeadEdge.2 =
      capMk 2 (-1) (-1) (-1) := by
  decide

@[simp] theorem f0HeadEdge_sourceCoefficient :
    sourceChildDisplacementCoefficient F f0HeadEdge.2 =
      capMk (-1) 2 2 (-7) := by
  decide

@[simp] theorem f1HeadEdge_sourceCoefficient :
    sourceChildDisplacementCoefficient F f1HeadEdge.2 =
      capMk (-1) 0 2 (-3) := by
  decide

@[simp] theorem sourceCoefficient_P_slot_four :
    sourceChildDisplacementCoefficient P ⟨4, by decide⟩ =
      capMk 0 3 3 (-9) := by
  decide

@[simp] theorem sourceCoefficient_F_slot_five :
    sourceChildDisplacementCoefficient F ⟨5, by decide⟩ =
      capMk 0 3 3 (-9) := by
  decide

@[simp] theorem sourceCoefficient_H_slot_seven :
    sourceChildDisplacementCoefficient H ⟨7, by decide⟩ =
      capMk 2 (-1) (-1) (-1) := by
  decide

@[simp] theorem sourceCoefficient_F_slot_four :
    sourceChildDisplacementCoefficient F ⟨4, by decide⟩ =
      capMk (-1) 2 2 (-7) := by
  decide

@[simp] theorem sourceCoefficient_F_slot_zero :
    sourceChildDisplacementCoefficient F ⟨0, by decide⟩ =
      capMk (-1) 0 2 (-3) := by
  decide

theorem p4HeadEdge_supportBound_five :
    edgeHexImageSupportBound p4HeadEdge 5 =
      Real.sqrt 3 * (5 - 10 * etaConjReal) := by
  rw [edgeHexImageSupportBound,
    edgeInternalTranslation_eq_rotated_reference,
    capHexSupport_internalStarRotation]
  dsimp [p4HeadEdge]
  rw [sourceCoefficient_P_slot_four]
  norm_num [p4HeadEdge, edgeSource,
    capComponentSupportBound,
    capReferenceSupportValue,
    referenceSupportDirection,
    capHexSupport,
    capInternalProjection_apply,
    CAPMinkowskiTorus.internalRealEmbedding,
    CAPMinkowskiTorus.internalImagEmbedding,
    CAPMinkowskiTorus.capRealFrequency,
    CAPMinkowskiTorus.capXiFrequency,
    contractingCoordinate,
    sourceChildDisplacementCoefficient,
    capQCoefficient, capMk, Matrix.cons_val_two,
    etaConjReal_eq_two_sub_capPhiReal]
  ring_nf
  rw [capPhiReal_relation]
  ring

theorem f4HeadEdge_supportBound_five :
    edgeHexImageSupportBound f4HeadEdge 5 =
      Real.sqrt 3 := by
  rw [edgeHexImageSupportBound,
    edgeInternalTranslation_eq_rotated_reference,
    capHexSupport_internalStarRotation]
  dsimp [f4HeadEdge]
  rw [sourceCoefficient_F_slot_five]
  norm_num [f4HeadEdge, edgeSource,
    capComponentSupportBound,
    capReferenceSupportValue,
    referenceSupportDirection,
    capHexSupport,
    capInternalProjection_apply,
    CAPMinkowskiTorus.internalRealEmbedding,
    CAPMinkowskiTorus.internalImagEmbedding,
    CAPMinkowskiTorus.capRealFrequency,
    CAPMinkowskiTorus.capXiFrequency,
    contractingCoordinate,
    sourceChildDisplacementCoefficient,
    capQCoefficient, capMk, Matrix.cons_val_two,
    etaConjReal_eq_two_sub_capPhiReal]
  ring_nf
  rw [capPhiReal_relation]
  ring

theorem h4HeadEdge_supportBound_zero :
    edgeHexImageSupportBound h4HeadEdge 0 =
      Real.sqrt 3 * (5 - 12 * etaConjReal) := by
  rw [edgeHexImageSupportBound,
    edgeInternalTranslation_eq_rotated_reference,
    capHexSupport_internalStarRotation]
  dsimp [h4HeadEdge]
  rw [sourceCoefficient_H_slot_seven]
  norm_num [h4HeadEdge, edgeSource,
    capComponentSupportBound,
    capReferenceSupportValue,
    referenceSupportDirection,
    capHexSupport,
    capInternalProjection_apply,
    CAPMinkowskiTorus.internalRealEmbedding,
    CAPMinkowskiTorus.internalImagEmbedding,
    CAPMinkowskiTorus.capRealFrequency,
    CAPMinkowskiTorus.capXiFrequency,
    contractingCoordinate,
    sourceChildDisplacementCoefficient,
    capQCoefficient, capMk, Matrix.cons_val_two,
    etaConjReal_eq_two_sub_capPhiReal]
  ring_nf
  rw [capPhiReal_relation]
  ring

theorem f0HeadEdge_supportBound_three :
    edgeHexImageSupportBound f0HeadEdge 3 =
      Real.sqrt 3 * (-3 + 6 * etaConjReal) := by
  rw [edgeHexImageSupportBound,
    edgeInternalTranslation_eq_rotated_reference,
    capHexSupport_internalStarRotation]
  dsimp [f0HeadEdge]
  rw [sourceCoefficient_F_slot_four]
  norm_num [f0HeadEdge, edgeSource,
    capComponentSupportBound,
    capReferenceSupportValue,
    referenceSupportDirection,
    capHexSupport,
    capInternalProjection_apply,
    CAPMinkowskiTorus.internalRealEmbedding,
    CAPMinkowskiTorus.internalImagEmbedding,
    CAPMinkowskiTorus.capRealFrequency,
    CAPMinkowskiTorus.capXiFrequency,
    contractingCoordinate,
    sourceChildDisplacementCoefficient,
    capQCoefficient, capMk, Matrix.cons_val_two,
    etaConjReal_eq_two_sub_capPhiReal]
  ring_nf
  rw [capPhiReal_relation]
  ring

theorem f1HeadEdge_supportBound_two :
    edgeHexImageSupportBound f1HeadEdge 2 =
      -3 * Real.sqrt 3 * etaConjReal := by
  rw [edgeHexImageSupportBound,
    edgeInternalTranslation_eq_rotated_reference,
    capHexSupport_internalStarRotation]
  dsimp [f1HeadEdge]
  rw [sourceCoefficient_F_slot_zero]
  norm_num [f1HeadEdge, edgeSource,
    capComponentSupportBound,
    capReferenceSupportValue,
    referenceSupportDirection,
    capHexSupport,
    capInternalProjection_apply,
    CAPMinkowskiTorus.internalRealEmbedding,
    CAPMinkowskiTorus.internalImagEmbedding,
    CAPMinkowskiTorus.capRealFrequency,
    CAPMinkowskiTorus.capXiFrequency,
    contractingCoordinate,
    sourceChildDisplacementCoefficient,
    capQCoefficient, capMk, Matrix.cons_val_two,
    etaConjReal_eq_two_sub_capPhiReal]
  ring_nf
  rw [capPhiReal_relation]
  ring

theorem f4HeadEdge_supportBound_zero :
    edgeHexImageSupportBound f4HeadEdge 0 =
      Real.sqrt 3 * (2 - 4 * etaConjReal) := by
  rw [edgeHexImageSupportBound,
    edgeInternalTranslation_eq_rotated_reference,
    capHexSupport_internalStarRotation]
  dsimp [f4HeadEdge]
  rw [sourceCoefficient_F_slot_five]
  norm_num [f4HeadEdge, edgeSource,
    capComponentSupportBound,
    capReferenceSupportValue,
    referenceSupportDirection,
    capHexSupport,
    capInternalProjection_apply,
    CAPMinkowskiTorus.internalRealEmbedding,
    CAPMinkowskiTorus.internalImagEmbedding,
    CAPMinkowskiTorus.capRealFrequency,
    CAPMinkowskiTorus.capXiFrequency,
    contractingCoordinate,
    sourceChildDisplacementCoefficient,
    capQCoefficient, capMk, Matrix.cons_val_two,
    etaConjReal_eq_two_sub_capPhiReal]
  ring_nf
  rw [capPhiReal_relation]
  ring

/-! ## Exact separating directions and their packing consequence -/

theorem capHexSupport_five_eq_neg_two
    (point : CAPProjectionPlane) :
    capHexSupport 5 point = -capHexSupport 2 point := by
  rcases point with ⟨x, y⟩
  simp [capHexSupport]

theorem capHexSupport_three_eq_neg_zero
    (point : CAPProjectionPlane) :
    capHexSupport 3 point = -capHexSupport 0 point := by
  rcases point with ⟨x, y⟩
  simp [capHexSupport]

/-- A strict support gap in directions two/five separates the complete
transported six-support carriers. -/
theorem edgeCarriers_disjoint_of_two_five_gap
    (leftEdge rightEdge : CAPWindowEdge)
    (gap :
      edgeHexImageSupportBound leftEdge 2 <
        -edgeHexImageSupportBound rightEdge 5) :
    Disjoint
      (edgeAffine leftEdge ''
        capComponentUpperPolyhedron (edgeSource leftEdge))
      (edgeAffine rightEdge ''
        capComponentUpperPolyhedron (edgeSource rightEdge)) := by
  rw [Set.disjoint_left]
  intro point leftMembership rightMembership
  have leftBound :=
    capHexSupport_le_edgeHexImageSupportBound_of_mem
      leftEdge 2 leftMembership
  have rightBound :=
    capHexSupport_le_edgeHexImageSupportBound_of_mem
      rightEdge 5 rightMembership
  rw [capHexSupport_five_eq_neg_two] at rightBound
  linarith

/-- The analogous strict gap in directions zero/three. -/
theorem edgeCarriers_disjoint_of_zero_three_gap
    (leftEdge rightEdge : CAPWindowEdge)
    (gap :
      edgeHexImageSupportBound leftEdge 0 <
        -edgeHexImageSupportBound rightEdge 3) :
    Disjoint
      (edgeAffine leftEdge ''
        capComponentUpperPolyhedron (edgeSource leftEdge))
      (edgeAffine rightEdge ''
        capComponentUpperPolyhedron (edgeSource rightEdge)) := by
  rw [Set.disjoint_left]
  intro point leftMembership rightMembership
  have leftBound :=
    capHexSupport_le_edgeHexImageSupportBound_of_mem
      leftEdge 0 leftMembership
  have rightBound :=
    capHexSupport_le_edgeHexImageSupportBound_of_mem
      rightEdge 3 rightMembership
  rw [capHexSupport_three_eq_neg_zero] at rightBound
  linarith

/-- Every first-passage triangle lies in the carrier of its first edge. -/
theorem firstPassageTriangle_subset_headCarrier
    {depth : ℕ}
    {initial : CAPWindowClass}
    (word : CAPF0FirstPassageWord depth initial) :
    firstPassageTriangle word ⊆
      edgeAffine (firstPassageHeadEdge word) ''
        capComponentUpperPolyhedron
          (edgeSource (firstPassageHeadEdge word)) := by
  cases word with
  | finish edge target_eq source_eq =>
      rintro point ⟨sourcePoint, sourceMembership, rfl⟩
      exact
        ⟨sourcePoint,
          source_eq ▸
            sourceT_subset_f0ComponentUpperPolyhedron
              sourceMembership,
          rfl⟩
  | step edge target_eq source_eq next_ne tail =>
      rw [firstPassageTriangle_step]
      exact Set.image_mono
        (source_eq ▸
          firstPassageTriangle_subset_componentUpperPolyhedron tail)

/-- Disjoint first-head carriers rule out the canonical interior overlap
created by any strict normalized-`L¹` packing failure. -/
theorem firstPassageLowerL1Packing_of_headCarrier_disjoint
    {leftDepth rightDepth : ℕ}
    {initial : CAPWindowClass}
    (left : CAPF0FirstPassageWord leftDepth initial)
    (right : CAPF0FirstPassageWord rightDepth initial)
    (carrierDisjoint :
      Disjoint
        (edgeAffine (firstPassageHeadEdge left) ''
          capComponentUpperPolyhedron
            (edgeSource (firstPassageHeadEdge left)))
        (edgeAffine (firstPassageHeadEdge right) ''
          capComponentUpperPolyhedron
            (edgeSource (firstPassageHeadEdge right)))) :
    etaConjReal ^ leftDepth + etaConjReal ^ rightDepth ≤
      finiteWordLowerL1 left.toFiniteWord right.toFiniteWord := by
  by_contra packingFailure
  have strictFailure :
      finiteWordLowerL1 left.toFiniteWord right.toFiniteWord <
        etaConjReal ^ leftDepth + etaConjReal ^ rightDepth :=
    lt_of_not_ge packingFailure
  have overlap :=
    interiorOverlap_of_finiteWordLowerL1_failure
      left.toFiniteWord right.toFiniteWord strictFailure
  rcases overlap with
    ⟨leftPoint, leftInterior,
      rightPoint, rightInterior, pointEquation⟩
  simp only [map_zero, add_zero] at pointEquation
  have leftMembership :
      windowWordAffine left.toFiniteWord leftPoint ∈
        edgeAffine (firstPassageHeadEdge left) ''
          capComponentUpperPolyhedron
            (edgeSource (firstPassageHeadEdge left)) :=
    firstPassageTriangle_subset_headCarrier left
      ⟨leftPoint, interior_subset leftInterior, rfl⟩
  have rightMembership :
      windowWordAffine left.toFiniteWord leftPoint ∈
        edgeAffine (firstPassageHeadEdge right) ''
          capComponentUpperPolyhedron
            (edgeSource (firstPassageHeadEdge right)) := by
    rw [pointEquation]
    exact
      firstPassageTriangle_subset_headCarrier right
        ⟨rightPoint, interior_subset rightInterior, rfl⟩
  exact
    Set.disjoint_left.mp carrierDisjoint
      leftMembership rightMembership

/-- Opposite direction in the exact six-support ledger. -/
def oppositeHexDirection (direction : Fin 6) : Fin 6 :=
  ⟨(direction.1 + 3) % 6, Nat.mod_lt _ (by decide)⟩

theorem capHexSupport_opposite
    (direction : Fin 6)
    (point : CAPProjectionPlane) :
    capHexSupport (oppositeHexDirection direction) point =
      -capHexSupport direction point := by
  rcases point with ⟨x, y⟩
  fin_cases direction <;>
    simp [oppositeHexDirection, capHexSupport]

/-- A finite direction witness that separates two transported head
carriers. -/
structure HeadSupportSeparationCertificate
    (leftEdge rightEdge : CAPWindowEdge) where
  direction : Fin 6
  gap :
    edgeHexImageSupportBound leftEdge direction <
      -edgeHexImageSupportBound rightEdge
        (oppositeHexDirection direction)

theorem edgeCarriers_disjoint_of_supportCertificate
    (leftEdge rightEdge : CAPWindowEdge)
    (certificate :
      HeadSupportSeparationCertificate leftEdge rightEdge) :
    Disjoint
      (edgeAffine leftEdge ''
        capComponentUpperPolyhedron (edgeSource leftEdge))
      (edgeAffine rightEdge ''
        capComponentUpperPolyhedron (edgeSource rightEdge)) := by
  rw [Set.disjoint_left]
  intro point leftMembership rightMembership
  have leftBound :=
    capHexSupport_le_edgeHexImageSupportBound_of_mem
      leftEdge certificate.direction leftMembership
  have rightBound :=
    capHexSupport_le_edgeHexImageSupportBound_of_mem
      rightEdge (oppositeHexDirection certificate.direction)
      rightMembership
  rw [capHexSupport_opposite] at rightBound
  linarith [certificate.gap]

/-- A direction certificate for the two actual head edges of a pair of
first-passage words proves the normalized packing inequality at arbitrary
tail depths. -/
theorem firstPassageLowerL1Packing_of_supportCertificate
    {leftDepth rightDepth : ℕ}
    {initial : CAPWindowClass}
    (left : CAPF0FirstPassageWord leftDepth initial)
    (right : CAPF0FirstPassageWord rightDepth initial)
    (certificate :
      HeadSupportSeparationCertificate
        (firstPassageHeadEdge left)
        (firstPassageHeadEdge right)) :
    etaConjReal ^ leftDepth + etaConjReal ^ rightDepth ≤
      finiteWordLowerL1
        left.toFiniteWord right.toFiniteWord := by
  exact
    firstPassageLowerL1Packing_of_headCarrier_disjoint
      left right
      (edgeCarriers_disjoint_of_supportCertificate
        _ _ certificate)

theorem oppositeHexDirection_involutive
    (direction : Fin 6) :
    oppositeHexDirection (oppositeHexDirection direction) =
      direction := by
  fin_cases direction <;>
    rfl

/-- Support separation is symmetric.  Reversing a certificate reverses its
support direction by three hexagonal sectors. -/
def HeadSupportSeparationCertificate.symm
    {leftEdge rightEdge : CAPWindowEdge}
    (certificate :
      HeadSupportSeparationCertificate leftEdge rightEdge) :
    HeadSupportSeparationCertificate rightEdge leftEdge := by
  refine ⟨oppositeHexDirection certificate.direction, ?_⟩
  rw [oppositeHexDirection_involutive]
  linarith [certificate.gap]

theorem three_eighths_lt_etaConjReal :
    (3 : ℝ) / 8 < etaConjReal := by
  have hsqrtSq : Real.sqrt 5 ^ 2 = 5 := by norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  rw [etaConjReal]
  nlinarith

theorem etaConjReal_lt_one_half_local :
    etaConjReal < (1 : ℝ) / 2 := by
  nlinarith [etaConjReal_relation,
    etaConjReal_pos, etaConjReal_lt_one]

def h0P1SupportCertificate :
    HeadSupportSeparationCertificate h0HeadEdge p1HeadEdge := by
  refine ⟨2, ?_⟩
  change
    edgeHexImageSupportBound h0HeadEdge 2 <
      -edgeHexImageSupportBound p1HeadEdge 5
  rw [h0HeadEdge_supportBound_two,
    p1HeadEdge_supportBound_five]
  have hsqrtPos : 0 < Real.sqrt 3 :=
    Real.sqrt_pos.2 (by norm_num)
  nlinarith [one_third_lt_etaConjReal]

def h0P4SupportCertificate :
    HeadSupportSeparationCertificate h0HeadEdge p4HeadEdge := by
  refine ⟨2, ?_⟩
  change
    edgeHexImageSupportBound h0HeadEdge 2 <
      -edgeHexImageSupportBound p4HeadEdge 5
  rw [h0HeadEdge_supportBound_two,
    p4HeadEdge_supportBound_five]
  have hsqrtPos : 0 < Real.sqrt 3 :=
    Real.sqrt_pos.2 (by norm_num)
  nlinarith [three_eighths_lt_etaConjReal]

def h0F4SupportCertificate :
    HeadSupportSeparationCertificate h0HeadEdge f4HeadEdge := by
  refine ⟨2, ?_⟩
  change
    edgeHexImageSupportBound h0HeadEdge 2 <
      -edgeHexImageSupportBound f4HeadEdge 5
  rw [h0HeadEdge_supportBound_two,
    f4HeadEdge_supportBound_five]
  have hsqrtPos : 0 < Real.sqrt 3 :=
    Real.sqrt_pos.2 (by norm_num)
  nlinarith [three_eighths_lt_etaConjReal]

def h4F0SupportCertificate :
    HeadSupportSeparationCertificate h4HeadEdge f0HeadEdge := by
  refine ⟨0, ?_⟩
  change
    edgeHexImageSupportBound h4HeadEdge 0 <
      -edgeHexImageSupportBound f0HeadEdge 3
  rw [h4HeadEdge_supportBound_zero,
    f0HeadEdge_supportBound_three]
  have hsqrtPos : 0 < Real.sqrt 3 :=
    Real.sqrt_pos.2 (by norm_num)
  nlinarith [one_third_lt_etaConjReal]

def f1F4SupportCertificate :
    HeadSupportSeparationCertificate f1HeadEdge f4HeadEdge := by
  refine ⟨2, ?_⟩
  change
    edgeHexImageSupportBound f1HeadEdge 2 <
      -edgeHexImageSupportBound f4HeadEdge 5
  rw [f1HeadEdge_supportBound_two,
    f4HeadEdge_supportBound_five]
  have hsqrtPos : 0 < Real.sqrt 3 :=
    Real.sqrt_pos.2 (by norm_num)
  nlinarith [one_third_lt_etaConjReal]

def f4F0SupportCertificate :
    HeadSupportSeparationCertificate f4HeadEdge f0HeadEdge := by
  refine ⟨0, ?_⟩
  change
    edgeHexImageSupportBound f4HeadEdge 0 <
      -edgeHexImageSupportBound f0HeadEdge 3
  rw [f4HeadEdge_supportBound_zero,
    f0HeadEdge_supportBound_three]
  have hsqrtPos : 0 < Real.sqrt 3 :=
    Real.sqrt_pos.2 (by norm_num)
  nlinarith [etaConjReal_lt_one_half_local]

/-- The six unordered `F⁰` head pairs separated by one of the exact
six-support directions.  Symmetry records both ordered orientations without
duplicating any support calculation. -/
inductive F0SixSupportSeparatedHeadPair :
    CAPWindowEdge → CAPWindowEdge → Type
  | h0_p1 :
      F0SixSupportSeparatedHeadPair h0HeadEdge p1HeadEdge
  | h0_p4 :
      F0SixSupportSeparatedHeadPair h0HeadEdge p4HeadEdge
  | h0_f4 :
      F0SixSupportSeparatedHeadPair h0HeadEdge f4HeadEdge
  | h4_f0 :
      F0SixSupportSeparatedHeadPair h4HeadEdge f0HeadEdge
  | f1_f4 :
      F0SixSupportSeparatedHeadPair f1HeadEdge f4HeadEdge
  | f4_f0 :
      F0SixSupportSeparatedHeadPair f4HeadEdge f0HeadEdge
  | symm {leftEdge rightEdge : CAPWindowEdge} :
      F0SixSupportSeparatedHeadPair leftEdge rightEdge →
        F0SixSupportSeparatedHeadPair rightEdge leftEdge

/-- Every member of the finite separated-pair relation carries an explicit
direction certificate. -/
def f0SixSupportCertificate
    {leftEdge rightEdge : CAPWindowEdge}
    (separated :
      F0SixSupportSeparatedHeadPair leftEdge rightEdge) :
    HeadSupportSeparationCertificate leftEdge rightEdge := by
  induction separated with
  | h0_p1 => exact h0P1SupportCertificate
  | h0_p4 => exact h0P4SupportCertificate
  | h0_f4 => exact h0F4SupportCertificate
  | h4_f0 => exact h4F0SupportCertificate
  | f1_f4 => exact f1F4SupportCertificate
  | f4_f0 => exact f4F0SupportCertificate
  | symm separated inductionHypothesis =>
      exact inductionHypothesis.symm

/-- The six exact head-pair certificates close the full arbitrary-depth
packing inequality for every subordinate pair of first-passage tails. -/
theorem firstPassageLowerL1Packing_of_f0SixSupportSeparatedHeadPair
    {leftDepth rightDepth : ℕ}
    {initial : CAPWindowClass}
    (left : CAPF0FirstPassageWord leftDepth initial)
    (right : CAPF0FirstPassageWord rightDepth initial)
    (separated :
      F0SixSupportSeparatedHeadPair
        (firstPassageHeadEdge left)
        (firstPassageHeadEdge right)) :
    etaConjReal ^ leftDepth + etaConjReal ^ rightDepth ≤
      finiteWordLowerL1
        left.toFiniteWord right.toFiniteWord := by
  exact
    firstPassageLowerL1Packing_of_supportCertificate
      left right (f0SixSupportCertificate separated)

/-- Six of the twenty-eight unordered `F⁰` head pairs are eliminated by
one exact six-support direction, uniformly over every subordinate tail. -/
theorem f0_six_support_separated_head_pairs :
    Disjoint
        (edgeAffine h0HeadEdge ''
          capComponentUpperPolyhedron (edgeSource h0HeadEdge))
        (edgeAffine p1HeadEdge ''
          capComponentUpperPolyhedron (edgeSource p1HeadEdge)) ∧
    Disjoint
        (edgeAffine h0HeadEdge ''
          capComponentUpperPolyhedron (edgeSource h0HeadEdge))
        (edgeAffine p4HeadEdge ''
          capComponentUpperPolyhedron (edgeSource p4HeadEdge)) ∧
    Disjoint
        (edgeAffine h0HeadEdge ''
          capComponentUpperPolyhedron (edgeSource h0HeadEdge))
        (edgeAffine f4HeadEdge ''
          capComponentUpperPolyhedron (edgeSource f4HeadEdge)) ∧
    Disjoint
        (edgeAffine h4HeadEdge ''
          capComponentUpperPolyhedron (edgeSource h4HeadEdge))
        (edgeAffine f0HeadEdge ''
          capComponentUpperPolyhedron (edgeSource f0HeadEdge)) ∧
    Disjoint
        (edgeAffine f1HeadEdge ''
          capComponentUpperPolyhedron (edgeSource f1HeadEdge))
        (edgeAffine f4HeadEdge ''
          capComponentUpperPolyhedron (edgeSource f4HeadEdge)) ∧
    Disjoint
        (edgeAffine f4HeadEdge ''
          capComponentUpperPolyhedron (edgeSource f4HeadEdge))
        (edgeAffine f0HeadEdge ''
          capComponentUpperPolyhedron (edgeSource f0HeadEdge)) := by
  exact ⟨
    edgeCarriers_disjoint_of_supportCertificate _ _ h0P1SupportCertificate,
    edgeCarriers_disjoint_of_supportCertificate _ _ h0P4SupportCertificate,
    edgeCarriers_disjoint_of_supportCertificate _ _ h0F4SupportCertificate,
    edgeCarriers_disjoint_of_supportCertificate _ _ h4F0SupportCertificate,
    edgeCarriers_disjoint_of_supportCertificate _ _ f1F4SupportCertificate,
    edgeCarriers_disjoint_of_supportCertificate _ _ f4F0SupportCertificate⟩

/-- The first barycentric side functional is a positive combination of two
adjacent hexagonal support directions. -/
theorem f0TriangleSupport_zero_eq_hex_combination
    (point : CAPProjectionPlane) :
    f0TriangleSupport 0 point =
      ((3 * etaConjReal - 1) / 2) *
          capHexSupport 0 point +
        (1 - 3 * etaConjReal / 2) *
          capHexSupport 5 point := by
  rcases point with ⟨x, y⟩
  simp [f0TriangleSupport, internalDet,
    f0LeftToTop_eq, capHexSupport]
  ring

theorem hexCombination_leftCoefficient_nonneg :
    0 ≤ (3 * etaConjReal - 1) / 2 := by
  nlinarith [one_third_lt_etaConjReal]

theorem hexCombination_rightCoefficient_nonneg :
    0 ≤ 1 - 3 * etaConjReal / 2 := by
  nlinarith [etaConjReal_relation,
    etaConjReal_pos, etaConjReal_lt_one]

/-- Exact finite support calculation separating the two transported
six-support carriers in barycentric coordinate one. -/
theorem h0_p1_transported_support_gap :
    -(((3 * etaConjReal - 1) / 2) *
          edgeHexImageSupportBound h0HeadEdge 3 +
        (1 - 3 * etaConjReal / 2) *
          edgeHexImageSupportBound h0HeadEdge 2) >
      ((3 * etaConjReal - 1) / 2) *
          edgeHexImageSupportBound p1HeadEdge 0 +
        (1 - 3 * etaConjReal / 2) *
          edgeHexImageSupportBound p1HeadEdge 5 := by
  rw [h0HeadEdge_supportBound_three,
    h0HeadEdge_supportBound_two,
    p1HeadEdge_supportBound_zero,
    p1HeadEdge_supportBound_five]
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := by norm_num
  have hsqrtPos : 0 < Real.sqrt 3 :=
    Real.sqrt_pos.2 (by norm_num)
  have hsqrtFiveSq : Real.sqrt 5 ^ 2 = 5 := by norm_num
  have hsqrtFiveNonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hetaLower : 37 / 97 < etaConjReal := by
    rw [etaConjReal]
    nlinarith
  nlinarith [etaConjReal_relation]

/-- Every point in the `H⁰` head carrier has first triangle support at
least every point in the `P¹` head carrier. -/
theorem h0_p1_triangleSupport_order
    {leftPoint rightPoint : CAPProjectionPlane}
    (leftMembership :
      leftPoint ∈ edgeAffine h0HeadEdge ''
        capComponentUpperPolyhedron (H, 0))
    (rightMembership :
      rightPoint ∈ edgeAffine p1HeadEdge ''
        capComponentUpperPolyhedron (P, 1)) :
    f0TriangleSupport 0 rightPoint <
      f0TriangleSupport 0 leftPoint := by
  have leftZero :=
    capHexSupport_le_edgeHexImageSupportBound_of_mem
      h0HeadEdge 3 leftMembership
  have leftFive :=
    capHexSupport_le_edgeHexImageSupportBound_of_mem
      h0HeadEdge 2 leftMembership
  have rightZero :=
    capHexSupport_le_edgeHexImageSupportBound_of_mem
      p1HeadEdge 0 rightMembership
  have rightFive :=
    capHexSupport_le_edgeHexImageSupportBound_of_mem
      p1HeadEdge 5 rightMembership
  have hhexOppositeZero :
      capHexSupport 3 leftPoint =
        -capHexSupport 0 leftPoint := by
    rcases leftPoint with ⟨x, y⟩
    simp [capHexSupport]
  have hhexOppositeFive :
      capHexSupport 2 leftPoint =
        -capHexSupport 5 leftPoint := by
    rcases leftPoint with ⟨x, y⟩
    simp [capHexSupport]
  rw [hhexOppositeZero] at leftZero
  rw [hhexOppositeFive] at leftFive
  rw [f0TriangleSupport_zero_eq_hex_combination,
    f0TriangleSupport_zero_eq_hex_combination]
  have hleftCoefficient :=
    hexCombination_leftCoefficient_nonneg
  have hrightCoefficient :=
    hexCombination_rightCoefficient_nonneg
  nlinarith [h0_p1_transported_support_gap]

/-- The refined carriers are ordered in barycentric coordinate one. -/
theorem h0_p1_barycentricCoordinate_order
    {leftPoint rightPoint : CAPProjectionPlane}
    (leftMembership :
      leftPoint ∈ edgeAffine h0HeadEdge ''
        capComponentUpperPolyhedron (H, 0))
    (rightMembership :
      rightPoint ∈ edgeAffine p1HeadEdge ''
        capComponentUpperPolyhedron (P, 1)) :
    f0SourceAffineBasis.coord 1 leftPoint <
      f0SourceAffineBasis.coord 1 rightPoint := by
  rw [f0SourceAffineBasis_coord_eq,
    f0SourceAffineBasis_coord_eq]
  have hsupport :=
    h0_p1_triangleSupport_order
      leftMembership rightMembership
  have hdet := f0VertexDeterminant_pos
  simp [f0BarycentricDirection]
  exact div_lt_div_of_pos_right
    (sub_lt_sub_left hsupport _)
    hdet

/--
Nontrivial all-depth branch elimination: arbitrary reachable first-passage
tails behind the `H⁰` and `P¹` heads remain ordered in one barycentric
coordinate.  This rules out every triangle contact between the two complete
branch languages, without enumerating a depth.
-/
theorem h0_p1_reachableTailCarriers_disjoint
    {leftDepth rightDepth : ℕ}
    (leftTail :
      CAPF0FirstPassageWord leftDepth (H, 0))
    (rightTail :
      CAPF0FirstPassageWord rightDepth (P, 1)) :
    Disjoint
      (interior
        (edgeAffine h0HeadEdge ''
          firstPassageTriangle leftTail))
      (interior
        (edgeAffine p1HeadEdge ''
          firstPassageTriangle rightTail)) := by
  apply
    (Set.disjoint_left).2
  intro point leftInterior rightInterior
  have leftMembership :
      point ∈ edgeAffine h0HeadEdge ''
        capComponentUpperPolyhedron (H, 0) := by
    rcases interior_subset leftInterior with
      ⟨tailPoint, tailMembership, rfl⟩
    exact
      ⟨tailPoint,
        firstPassageTriangle_subset_componentUpperPolyhedron
          leftTail tailMembership,
        rfl⟩
  have rightMembership :
      point ∈ edgeAffine p1HeadEdge ''
        capComponentUpperPolyhedron (P, 1) := by
    rcases interior_subset rightInterior with
      ⟨tailPoint, tailMembership, rfl⟩
    exact
      ⟨tailPoint,
        firstPassageTriangle_subset_componentUpperPolyhedron
          rightTail tailMembership,
        rfl⟩
  have horder :=
    h0_p1_barycentricCoordinate_order
      leftMembership rightMembership
  exact (lt_irrefl _) horder

end

end EEPRH.HatHull.CAPFWindowFirstDivergentPacking
