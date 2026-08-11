import EEPRH.HatHull.CAPFWindowFirstReturnSeparation

/-!
# Exact failure of coarse Bellman sibling separation

The three-support Bellman upper regions are useful invariant supersets of
the genuine CAP windows, but they are too coarse to separate all incoming
siblings.  This file gives an exact, typed counterexample.

Two distinct authenticated `H` occurrences,

* slot five in orientation zero, and
* slot nine in orientation two,

both target `F⁰`.  Their affine images of the corresponding Bellman upper
regions are exactly equal.  Since that common image has nonempty interior,
`UpperRegionSiblingInteriorSeparation` is false.

No numerical geometry or finite sampling is used.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowUpperRegionSiblingCounterexample

open Set
open MetaTile
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPWindowPrimitivity
open CAPFWindowTriangleVertices
open CAPFWindowTriangleUpperBound
open CAPFWindowFirstReturnSeparation
open CAPInternalHierarchyPhase
open CAPAncestryPhaseCocycle
open CAPSourceDisplacementTable
open CAPReturnFourierModule
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-- Slot five of `H⁰`, an incoming occurrence for `F⁰`. -/
def h0SlotFiveToF0Edge : CAPWindowEdge :=
  ⟨(H, 0), ⟨5, by decide⟩⟩

/-- Slot nine of `H²`, a second incoming occurrence for `F⁰`. -/
def h2SlotNineToF0Edge : CAPWindowEdge :=
  ⟨(H, 2), ⟨9, by decide⟩⟩

@[simp] theorem h0SlotFiveToF0Edge_source :
    edgeSource h0SlotFiveToF0Edge = (H, 0) :=
  rfl

@[simp] theorem h2SlotNineToF0Edge_source :
    edgeSource h2SlotNineToF0Edge = (H, 2) :=
  rfl

@[simp] theorem h0SlotFiveToF0Edge_target :
    edgeTarget h0SlotFiveToF0Edge = (F, 0) := by
  decide

@[simp] theorem h2SlotNineToF0Edge_target :
    edgeTarget h2SlotNineToF0Edge = (F, 0) := by
  decide

/--
The three exact support bounds of an affine image of a Bellman upper region.
-/
def edgeUpperImageSupportBound
    (edge : CAPWindowEdge)
    (direction : Fin 3) : ℝ :=
  f0TriangleSupport direction
      (edgeInternalTranslation edge) +
    etaConjReal *
      f0TriangleComponentSupportBound
        (edgeSource edge) direction

/--
Membership in an affine image of a Bellman upper region is equivalent to the
three transported support inequalities.
-/
theorem mem_edgeAffine_image_upperRegion_iff
    (edge : CAPWindowEdge)
    (point : CAPProjectionPlane) :
    point ∈
        edgeAffine edge ''
          f0TriangleComponentUpperRegion
            (edgeSource edge) ↔
      ∀ direction : Fin 3,
        f0TriangleSupport direction point ≤
          edgeUpperImageSupportBound edge direction := by
  constructor
  · rintro ⟨sourcePoint, sourceMembership, rfl⟩ direction
    rw [edgeAffine, f0TriangleSupport_add,
      f0TriangleSupport_smul]
    calc
      etaConjReal *
            f0TriangleSupport direction sourcePoint +
          f0TriangleSupport direction
            (edgeInternalTranslation edge) ≤
        etaConjReal *
            f0TriangleComponentSupportBound
              (edgeSource edge) direction +
          f0TriangleSupport direction
            (edgeInternalTranslation edge) :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (sourceMembership direction)
            etaConjReal_pos.le) le_rfl
      _ = edgeUpperImageSupportBound edge direction := by
        rw [edgeUpperImageSupportBound]
        ring
  · intro transportedMembership
    let sourcePoint : CAPProjectionPlane :=
      etaConjReal⁻¹ •
        (point - edgeInternalTranslation edge)
    refine ⟨sourcePoint, ?_, ?_⟩
    · intro direction
      dsimp only [sourcePoint]
      rw [f0TriangleSupport_smul]
      have hsupportSub :
          f0TriangleSupport direction
              (point - edgeInternalTranslation edge) =
            f0TriangleSupport direction point -
              f0TriangleSupport direction
                (edgeInternalTranslation edge) := by
        rw [sub_eq_add_neg, f0TriangleSupport_add]
        have hsupportNeg :
            f0TriangleSupport direction
                (-edgeInternalTranslation edge) =
              -f0TriangleSupport direction
                (edgeInternalTranslation edge) := by
          simpa using
            f0TriangleSupport_smul direction (-1)
              (edgeInternalTranslation edge)
        rw [hsupportNeg]
        ring
      rw [hsupportSub]
      apply
        (inv_mul_le_iff₀ etaConjReal_pos).2
      simpa [edgeUpperImageSupportBound,
        add_comm, add_left_comm, add_assoc] using
        transportedMembership direction
    · simp [sourcePoint, edgeAffine, smul_smul,
        ne_of_gt etaConjReal_pos]

/-!
The two distinct `H` occurrences have exactly the same transported
three-support ledger.
-/

theorem h0SlotFiveToF0Edge_translation :
    edgeInternalTranslation h0SlotFiveToF0Edge =
      capInternalProjection (capMk 0 (-2) 0 (-2)) := by
  unfold edgeInternalTranslation h0SlotFiveToF0Edge
  congr 1

theorem h2SlotNineToF0Edge_translation :
    edgeInternalTranslation h2SlotNineToF0Edge =
      capInternalProjection (capMk (-2) 3 1 (-3)) := by
  unfold edgeInternalTranslation h2SlotNineToF0Edge
  congr 1

set_option maxHeartbeats 2500000 in
theorem h0_h2_image_support_bounds_eq
    (direction : Fin 3) :
    edgeUpperImageSupportBound
        h0SlotFiveToF0Edge direction =
      edgeUpperImageSupportBound
        h2SlotNineToF0Edge direction := by
  rw [edgeUpperImageSupportBound,
    edgeUpperImageSupportBound,
    h0SlotFiveToF0Edge_translation,
    h2SlotNineToF0Edge_translation]
  change
    f0TriangleSupport direction
          (capInternalProjection (capMk 0 (-2) 0 (-2))) +
        etaConjReal *
          f0TriangleComponentSupportBound (H, 0) direction =
      f0TriangleSupport direction
          (capInternalProjection (capMk (-2) 3 1 (-3))) +
        etaConjReal *
          f0TriangleComponentSupportBound (H, 2) direction
  have hsqrt :
      Real.sqrt 3 ^ 2 = 3 := by
    norm_num
  have hetaSquare :
      etaConjReal ^ 2 =
        3 * etaConjReal - 1 := by
    nlinarith [etaConjReal_relation]
  fin_cases direction <;>
    simp [f0TriangleComponentSupportBound,
      f0TriangleReferenceSupportValue,
      f0TriangleReferenceDirection,
      etaConjLinear,
      f0TriangleSupport, internalDet,
      f0LeftToRight_eq, f0LeftToTop_eq,
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency,
      contractingCoordinate, capMk] <;>
    ring_nf at * <;>
    simp only [hsqrt, hetaSquare] at * <;>
    ring

/--
The coarse affine Bellman bodies of the two incoming siblings coincide.
-/
theorem h0_h2_upperRegion_affine_images_eq :
    edgeAffine h0SlotFiveToF0Edge ''
        f0TriangleComponentUpperRegion (H, 0) =
      edgeAffine h2SlotNineToF0Edge ''
        f0TriangleComponentUpperRegion (H, 2) := by
  ext point
  change
    point ∈
        edgeAffine h0SlotFiveToF0Edge ''
          f0TriangleComponentUpperRegion
            (edgeSource h0SlotFiveToF0Edge) ↔
      point ∈
        edgeAffine h2SlotNineToF0Edge ''
          f0TriangleComponentUpperRegion
            (edgeSource h2SlotNineToF0Edge)
  rw [mem_edgeAffine_image_upperRegion_iff,
    mem_edgeAffine_image_upperRegion_iff]
  constructor
  · intro membership direction
    rw [← h0_h2_image_support_bounds_eq]
    exact membership direction
  · intro membership direction
    rw [h0_h2_image_support_bounds_eq]
    exact membership direction

/--
Strict satisfaction of the three Bellman inequalities places a point in the
ambient interior of the upper region.
-/
theorem mem_interior_f0TriangleComponentUpperRegion_of_strict
    (component : CAPWindowClass)
    (point : CAPProjectionPlane)
    (strictMembership :
      ∀ direction : Fin 3,
        f0TriangleSupport direction point <
          f0TriangleComponentSupportBound
            component direction) :
    point ∈
      interior
        (f0TriangleComponentUpperRegion component) := by
  let strictRegion : Set CAPProjectionPlane :=
    {candidate |
      ∀ direction : Fin 3,
        f0TriangleSupport direction candidate <
          f0TriangleComponentSupportBound
            component direction}
  apply
    interior_maximal
      (t := strictRegion)
  · intro candidate membership direction
    exact (membership direction).le
  · have openIntersection :
        IsOpen
          (⋂ direction : Fin 3,
            {candidate |
              f0TriangleSupport direction candidate <
                f0TriangleComponentSupportBound
                  component direction}) := by
      apply isOpen_iInter_of_finite
      intro direction
      exact isOpen_lt
        (continuous_f0TriangleSupport direction)
        continuous_const
    have strictRegionEq :
        strictRegion =
          ⋂ direction : Fin 3,
            {candidate |
              f0TriangleSupport direction candidate <
                f0TriangleComponentSupportBound
                  component direction} := by
      ext candidate
      simp [strictRegion]
    rw [strictRegionEq]
    exact openIntersection
  · exact strictMembership

/-- A simple exact interior point of the `H⁰` Bellman triangle. -/
def h0UpperRegionInteriorPoint : CAPProjectionPlane :=
  (0, -1)

theorem h0UpperRegionInteriorPoint_mem :
    h0UpperRegionInteriorPoint ∈
      interior
        (f0TriangleComponentUpperRegion (H, 0)) := by
  apply
    mem_interior_f0TriangleComponentUpperRegion_of_strict
  intro direction
  have hsqrt :
      Real.sqrt 3 ^ 2 = 3 := by
    norm_num
  have hsqrtPos :
      0 < Real.sqrt 3 :=
    Real.sqrt_pos.2 (by norm_num)
  fin_cases direction <;>
    simp [h0UpperRegionInteriorPoint,
      f0TriangleSupport, internalDet,
      f0LeftToRight_eq, f0LeftToTop_eq,
      f0TriangleComponentSupportBound,
      f0TriangleReferenceSupportValue,
      f0TriangleReferenceDirection,
      etaConjLinear] <;>
    ring_nf at * <;>
    nlinarith [etaConjReal_relation,
      etaConjReal_pos, etaConjReal_lt_one]

/--
The common sibling image has nonempty ambient interior.
-/
theorem h0_h2_common_image_interior_nonempty :
    (interior
      (edgeAffine h0SlotFiveToF0Edge ''
        f0TriangleComponentUpperRegion (H, 0))).Nonempty := by
  refine
    ⟨edgeAffine h0SlotFiveToF0Edge
        h0UpperRegionInteriorPoint, ?_⟩
  rw [←
    (isHomeomorph_edgeAffine
      h0SlotFiveToF0Edge).image_interior]
  exact
    ⟨h0UpperRegionInteriorPoint,
      h0UpperRegionInteriorPoint_mem, rfl⟩

/--
Exact typed counterexample: the finite coarse sibling-separation predicate is
false for the authenticated twenty-four-state Bellman upper regions.
-/
theorem not_upperRegionSiblingInteriorSeparation :
    ¬ UpperRegionSiblingInteriorSeparation := by
  intro siblingSeparation
  let leftIncoming : IncomingEdge (F, 0) :=
    ⟨h0SlotFiveToF0Edge,
      h0SlotFiveToF0Edge_target⟩
  let rightIncoming : IncomingEdge (F, 0) :=
    ⟨h2SlotNineToF0Edge,
      h2SlotNineToF0Edge_target⟩
  have incomingNe : leftIncoming ≠ rightIncoming := by
    intro equality
    have edgeEquality :
        h0SlotFiveToF0Edge =
          h2SlotNineToF0Edge :=
      congrArg Subtype.val equality
    have sourceEquality :
        (H, 0) = (H, 2) := by
      simpa using
        congrArg edgeSource edgeEquality
    contradiction
  have disjointImages :=
    siblingSeparation (F, 0)
      leftIncoming rightIncoming incomingNe
  have imageEquality :
      edgeAffine leftIncoming.1 ''
          f0TriangleComponentUpperRegion
            (edgeSource leftIncoming.1) =
        edgeAffine rightIncoming.1 ''
          f0TriangleComponentUpperRegion
            (edgeSource rightIncoming.1) := by
    simpa [leftIncoming, rightIncoming] using
      h0_h2_upperRegion_affine_images_eq
  rw [← imageEquality] at disjointImages
  obtain ⟨point, pointMembership⟩ :=
    h0_h2_common_image_interior_nonempty
  exact
    (Set.disjoint_left.1 disjointImages
      pointMembership pointMembership)

end

end CAPFWindowUpperRegionSiblingCounterexample
end HatHull
end EEPRH
