import EEPRH.HatHull.CAPPrunedBoundaryCarrier
import EEPRH.HatHull.CAPWindowPrimitivity
import EEPRH.HatHull.CAPWindowTopologicalRegularity

/-!
# The frontier-labelled CAP boundary carrier

The off-diagonal carrier removes zero-shift self-contacts syntactically, but
that label is not stable under CAP deflation: a proper parent contact can
descend to a whole-window diagonal coincidence.

The geometrically stable label is stronger.  A contact is a boundary contact
when its entire left overlap locus lies in the topological frontier of the
left component window.  This file proves, without sampling:

* the frontier label is preserved by every symbolic CAP descent;
* one nonempty component interior propagates to all twenty-four components;
* under that seed-interior premise, no frontier-labelled descent can be an
  exact whole-window coincidence;
* the frontier-labelled productive state and arrow carriers are finite;
* ordinary productive branch closure restricts to an exact finite
  graph-directed recursion on the frontier carrier; and
* a distinct sibling overlap enters this carrier under one explicit,
  minimal sibling-frontier classification premise.

Thus the old `NoDiagonalReentry` obligation is not needed on the corrected
carrier.  What remains geometric is precisely the entry statement that
distinct physical sibling intersections lie on their sibling frontiers, plus
the already isolated productive/geometric classification.
-/

namespace EEPRH
namespace HatHull
namespace CAPFrontierBoundaryCarrier

open Set
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPFiniteContactAutomaton
open CAPWindowPrimitivity
open CAPWindowTopologicalRegularity
open CAPWindowVolumeEquations
open CAPBoundaryDimensionObstruction
open CAPPrunedBoundaryCarrier

noncomputable section

/-! ## The stable geometric boundary predicate -/

/--
A contact is frontier-labelled when every point of its left overlap locus is
on the topological frontier of its left component window.
-/
def IsFrontierContact
    (state : CAPWindowContactState) : Prop :=
  ComponentWindowOverlapLocus state ⊆
    frontier
      (capInternalWindows state.left :
        Set CAPProjectionPlane)

/-- Every overlap point belongs to the left component window. -/
theorem componentWindowOverlapLocus_subset_left
    (state : CAPWindowContactState) :
    ComponentWindowOverlapLocus state ⊆
      (capInternalWindows state.left :
        Set CAPProjectionPlane) := by
  intro point hpoint
  exact hpoint.1

/--
For overlap points, the frontier label is equivalent to exclusion from the
interior of the left component window.
-/
theorem isFrontierContact_iff
    (state : CAPWindowContactState) :
    IsFrontierContact state ↔
      ∀ point ∈ ComponentWindowOverlapLocus state,
        point ∉
          interior
            (capInternalWindows state.left :
              Set CAPProjectionPlane) := by
  constructor
  · intro hfrontier point hpoint
    exact
      (mem_frontier_iff_notMem_interior
        (componentWindowOverlapLocus_subset_left
          state hpoint)).1
        (hfrontier hpoint)
  · intro hinterior point hpoint
    exact
      (mem_frontier_iff_notMem_interior
        (componentWindowOverlapLocus_subset_left
          state hpoint)).2
        (hinterior point hpoint)

/--
The actual frontier label, unlike mere off-diagonality, is preserved by
every pair of incoming CAP occurrences.

If a descended overlap point were interior to its left child window, the
open affine occurrence map would send it to an interior point of the parent
window.  But the same image point lies in the parent overlap locus, which is
frontier-labelled.  This contradiction is purely topological and uses no
enumerated contact graph.
-/
theorem isFrontierContact_descend
    (state : CAPWindowContactState)
    (hfrontier : IsFrontierContact state)
    (leftEdge : IncomingEdge state.left)
    (rightEdge : IncomingEdge state.right) :
    IsFrontierContact
      (descendContact state leftEdge rightEdge) := by
  rw [isFrontierContact_iff]
  intro point hpoint hpointInterior
  have hbranch :
      edgeAffine leftEdge.1 point ∈
        ContactBranchLocus state leftEdge rightEdge :=
    ⟨point, hpoint, rfl⟩
  have hparentOverlap :
      edgeAffine leftEdge.1 point ∈
        ComponentWindowOverlapLocus state := by
    rw [componentWindowOverlapLocus_graphDirected state]
    rw [mem_iUnion]
    refine ⟨leftEdge, ?_⟩
    rw [mem_iUnion]
    exact ⟨rightEdge, hbranch⟩
  have hparentFrontier :
      edgeAffine leftEdge.1 point ∈
        frontier
          (capInternalWindows state.left :
            Set CAPProjectionPlane) :=
    hfrontier hparentOverlap
  have himageInterior :
      edgeAffine leftEdge.1 point ∈
        interior
          (edgeAffine leftEdge.1 ''
            (capInternalWindows
              (edgeSource leftEdge.1) :
              Set CAPProjectionPlane)) := by
    exact
      (isOpenMap_edgeAffine leftEdge.1).image_interior_subset _
        ⟨point, hpointInterior, rfl⟩
  have hparentInterior :
      edgeAffine leftEdge.1 point ∈
        interior
          (capInternalWindows state.left :
            Set CAPProjectionPlane) := by
    have :=
      interior_mono
        (edgeAffine_image_subset leftEdge.1)
        himageInterior
    simpa [leftEdge.2] using this
  exact
    ((mem_frontier_iff_notMem_interior
      hparentOverlap.1).1 hparentFrontier)
      hparentInterior

/-! ## Frontier contacts cannot be whole-window contacts -/

/--
A frontier-labelled contact over a component with nonempty interior is
necessarily a proper, non-diagonal contact.
-/
theorem isProperBoundaryContact_of_frontier_of_interior
    (state : CAPWindowContactState)
    (hfrontier : IsFrontierContact state)
    (hinterior :
      (interior
        (capInternalWindows state.left :
          Set CAPProjectionPlane)).Nonempty) :
    IsProperBoundaryContact state := by
  intro hdiagonal
  have hstate :
      state = diagonalContactState state.left := by
    rw [CAPWindowContactState.mk.injEq]
    exact ⟨rfl, hdiagonal.1.symm, hdiagonal.2⟩
  obtain ⟨point, hpointInterior⟩ := hinterior
  have hpointWindow :
      point ∈
        (capInternalWindows state.left :
          Set CAPProjectionPlane) :=
    interior_subset hpointInterior
  have hpointOverlap :
      point ∈ ComponentWindowOverlapLocus state := by
    rw [hstate,
      diagonal_componentWindowOverlapLocus]
    exact hpointWindow
  have hpointFrontier := hfrontier hpointOverlap
  exact
    ((mem_frontier_iff_notMem_interior
      hpointWindow).1 hpointFrontier)
      hpointInterior

/--
One seed interior rules out exact branch coincidence after every descent from
a frontier-labelled state.
-/
theorem no_exactBranchCoincidence_of_frontier_of_seed
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty)
    (state : CAPWindowContactState)
    (hfrontier : IsFrontierContact state)
    (leftEdge : IncomingEdge state.left)
    (rightEdge : IncomingEdge state.right) :
    ¬ ExactBranchCoincidence state leftEdge rightEdge := by
  intro hcoincidence
  have hdescendedFrontier :
      IsFrontierContact
        (descendContact state leftEdge rightEdge) :=
    isFrontierContact_descend
      state hfrontier leftEdge rightEdge
  have hdescendedProper :
      IsProperBoundaryContact
        (descendContact state leftEdge rightEdge) :=
    isProperBoundaryContact_of_frontier_of_interior
      (descendContact state leftEdge rightEdge)
      hdescendedFrontier
      (all_capInternalWindows_interior_nonempty_of_seed
        seed hseed (edgeSource leftEdge.1))
  exact
    hdescendedProper
      ((descendContact_diagonal_iff
        state leftEdge rightEdge).2
        hcoincidence)

/-! ## The finite frontier-labelled productive carrier -/

/-- A productive contact whose entire overlap locus lies on its left frontier. -/
abbrev FrontierProductiveContactState :=
  {state : ProductiveContactState //
    IsFrontierContact state.1}

/-- The frontier state carrier is finite. -/
noncomputable instance frontierProductiveContactStateFintype :
    Fintype FrontierProductiveContactState :=
  Fintype.ofFinite FrontierProductiveContactState

/-- A typed productive edge with frontier-labelled source and target. -/
structure FrontierProductiveContactEdge
    (source target : FrontierProductiveContactState) where
  toProductiveContactEdge :
    ProductiveContactEdge source.1 target.1

/-- Every fixed frontier edge type is finite. -/
noncomputable instance frontierProductiveContactEdgeFintype
    (source target : FrontierProductiveContactState) :
    Fintype (FrontierProductiveContactEdge source target) := by
  let encode :
      FrontierProductiveContactEdge source target →
        ProductiveContactEdge source.1 target.1 :=
    fun edge => edge.toProductiveContactEdge
  let finiteInstance :
      Finite (FrontierProductiveContactEdge source target) :=
    Finite.of_injective encode (by
      intro left right hequality
      cases left
      cases right
      cases hequality
      rfl)
  exact @Fintype.ofFinite
    (FrontierProductiveContactEdge source target)
    finiteInstance

/-- Complete finite arrow carrier of the frontier automaton. -/
abbrev FrontierProductiveContactArrow :=
  Σ source : FrontierProductiveContactState,
    Σ target : FrontierProductiveContactState,
      FrontierProductiveContactEdge source target

noncomputable instance frontierProductiveContactArrowFintype :
    Fintype FrontierProductiveContactArrow :=
  Fintype.ofFinite FrontierProductiveContactArrow

/-- Exact assertion that no symbolic branch from the frontier carrier can
return to a whole-window coincidence. -/
def FrontierNoExactBranchCoincidence : Prop :=
  ∀ (source : FrontierProductiveContactState)
    (leftEdge : IncomingEdge source.1.1.left)
    (rightEdge : IncomingEdge source.1.1.right),
    ¬ ExactBranchCoincidence
      source.1.1 leftEdge rightEdge

/--
One seed interior proves global absence of exact whole-window branches on
the frontier carrier.
-/
theorem frontierNoExactBranchCoincidence_of_seed
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty) :
    FrontierNoExactBranchCoincidence := by
  intro source leftEdge rightEdge
  exact
    no_exactBranchCoincidence_of_frontier_of_seed
      seed hseed source.1.1 source.2
      leftEdge rightEdge

/-- Exact affine branch carried by one frontier arrow. -/
def FrontierProductiveContactEdge.branchLocus
    {source target : FrontierProductiveContactState}
    (edge : FrontierProductiveContactEdge source target) :
    Set CAPProjectionPlane :=
  edge.toProductiveContactEdge.branchLocus

theorem FrontierProductiveContactEdge.branchLocus_subset
    {source target : FrontierProductiveContactState}
    (edge : FrontierProductiveContactEdge source target) :
    edge.branchLocus ⊆
      ComponentWindowOverlapLocus source.1.1 :=
  edge.toProductiveContactEdge.branchLocus_subset

/-- Exact closure interface on the finite frontier-labelled carrier. -/
def FrontierProductiveBranchClosure : Prop :=
  ∀ (source : FrontierProductiveContactState)
    (point : CAPProjectionPlane),
    point ∈
        ComponentWindowOverlapLocus source.1.1 →
      ∃ (target : FrontierProductiveContactState)
        (edge :
          FrontierProductiveContactEdge source target),
        point ∈ edge.branchLocus

/--
Ordinary productive closure automatically restricts to the frontier carrier.
No separate no-diagonal-reentry premise is required.
-/
theorem frontierProductiveBranchClosure_of
    (hclosure : ProductiveBranchClosure) :
    FrontierProductiveBranchClosure := by
  intro source point hpoint
  rcases
      hclosure source.1 point hpoint with
    ⟨leftEdge, rightEdge, hbranch, hgeometric⟩
  have hoverlap :
      GenuineWindowOverlap
        (descendContact
          source.1.1 leftEdge rightEdge) := by
    apply
      (componentWindowOverlapLocus_nonempty_iff
        (descendContact
          source.1.1 leftEdge rightEdge)).1
    rcases hbranch with
      ⟨leftSource, hleftSource, hpointEq⟩
    exact ⟨leftSource, hleftSource⟩
  have hfrontier :
      IsFrontierContact
        (descendContact
          source.1.1 leftEdge rightEdge) :=
    isFrontierContact_descend
      source.1.1 source.2 leftEdge rightEdge
  let productiveTarget : ProductiveContactState :=
    ⟨descendContact
        source.1.1 leftEdge rightEdge,
      hoverlap, hgeometric⟩
  let target : FrontierProductiveContactState :=
    ⟨productiveTarget, hfrontier⟩
  let productiveEdge :
      ProductiveContactEdge source.1 productiveTarget :=
    { leftEdge := leftEdge
      rightEdge := rightEdge
      target_eq := rfl }
  let edge :
      FrontierProductiveContactEdge source target :=
    ⟨productiveEdge⟩
  refine ⟨target, edge, ?_⟩
  exact hbranch

/-- Exact graph-directed recursion on the finite frontier carrier. -/
theorem frontierProductiveContact_graphDirected
    (hclosure : FrontierProductiveBranchClosure)
    (source : FrontierProductiveContactState) :
    ComponentWindowOverlapLocus source.1.1 =
      ⋃ target : FrontierProductiveContactState,
        ⋃ edge :
            FrontierProductiveContactEdge source target,
          edge.branchLocus := by
  ext point
  constructor
  · intro hpoint
    rcases hclosure source point hpoint with
      ⟨target, edge, hedge⟩
    rw [mem_iUnion]
    refine ⟨target, ?_⟩
    rw [mem_iUnion]
    exact ⟨edge, hedge⟩
  · intro hpoint
    rw [mem_iUnion] at hpoint
    rcases hpoint with ⟨target, hpoint⟩
    rw [mem_iUnion] at hpoint
    rcases hpoint with ⟨edge, hedge⟩
    exact edge.branchLocus_subset hedge

/-! ## Entry from distinct sibling contacts -/

/--
The exact remaining sibling-boundary premise.

It says that an intersection of two distinct incoming child images lies on
the frontier of the left child image.  Quantification over ordered pairs
makes the assertion symmetric without adding a second clause.
-/
def DistinctSiblingFrontierClassification : Prop :=
  ∀ (target : CAPWindowClass)
    (leftEdge rightEdge : IncomingEdge target),
    leftEdge ≠ rightEdge →
      SiblingImage leftEdge ∩
          SiblingImage rightEdge ⊆
        frontier (SiblingImage leftEdge)

/--
Equivalent one-sided interior-separation formulation: a distinct right
sibling never enters the interior of the left sibling.  Since ordered pairs
are quantified, this is a symmetric pairwise condition.
-/
def DistinctSiblingInteriorSeparation : Prop :=
  ∀ (target : CAPWindowClass)
    (leftEdge rightEdge : IncomingEdge target),
    leftEdge ≠ rightEdge →
      Disjoint
        (interior (SiblingImage leftEdge))
        (SiblingImage rightEdge)

/--
Frontier classification is exactly interior separation; no regularity or
measure premise is hidden in this equivalence.
-/
theorem distinctSiblingFrontierClassification_iff_interiorSeparation :
    DistinctSiblingFrontierClassification ↔
      DistinctSiblingInteriorSeparation := by
  constructor
  · intro hfrontier target leftEdge rightEdge hne
    rw [Set.disjoint_left]
    intro point hleftInterior hright
    have hleft :
        point ∈ SiblingImage leftEdge :=
      interior_subset hleftInterior
    have hpointFrontier :
        point ∈ frontier (SiblingImage leftEdge) :=
      hfrontier target leftEdge rightEdge hne
        ⟨hleft, hright⟩
    exact
      ((mem_frontier_iff_notMem_interior
        hleft).1 hpointFrontier)
        hleftInterior
  · intro hseparation target leftEdge rightEdge hne point hpoint
    exact
      (mem_frontier_iff_notMem_interior hpoint.1).2
        (fun hpointInterior =>
          Set.disjoint_left.1
            (hseparation target leftEdge rightEdge hne)
            hpointInterior hpoint.2)

/--
The still weaker, conventional open-set statement that distinct siblings
have disjoint interiors.
-/
def DistinctSiblingInteriorDisjointness : Prop :=
  ∀ (target : CAPWindowClass)
    (leftEdge rightEdge : IncomingEdge target),
    leftEdge ≠ rightEdge →
      Disjoint
        (interior (SiblingImage leftEdge))
        (interior (SiblingImage rightEdge))

/--
Every sibling image is regular closed once one component window has nonempty
interior.
-/
theorem closure_interior_siblingImage_of_seed
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty)
    {target : CAPWindowClass}
    (edge : IncomingEdge target) :
    closure (interior (SiblingImage edge)) =
      SiblingImage edge := by
  have hregular :
      closure
          (interior
            (capInternalWindows
              (edgeSource edge.1) :
              Set CAPProjectionPlane)) =
        (capInternalWindows
          (edgeSource edge.1) :
          Set CAPProjectionPlane) :=
    closure_interior_capInternalWindows_of_seed
      ⟨seed, hseed⟩ (edgeSource edge.1)
  calc
    closure (interior (SiblingImage edge))
        =
      closure
        (edgeAffine edge.1 ''
          interior
            (capInternalWindows
              (edgeSource edge.1) :
              Set CAPProjectionPlane)) := by
          rw [(isHomeomorph_edgeAffine edge.1).image_interior]
          rfl
    _ =
      edgeAffine edge.1 ''
        closure
          (interior
            (capInternalWindows
              (edgeSource edge.1) :
              Set CAPProjectionPlane)) := by
          rw [(isHomeomorph_edgeAffine edge.1).image_closure]
    _ = SiblingImage edge := by
          rw [hregular]
          rfl

/--
Pairwise disjoint sibling interiors imply the exact frontier entry
classification once one seed interior supplies regular closedness.
-/
theorem distinctSiblingFrontierClassification_of_interiorDisjointness_of_seed
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty)
    (hdisjoint :
      DistinctSiblingInteriorDisjointness) :
    DistinctSiblingFrontierClassification := by
  rw [distinctSiblingFrontierClassification_iff_interiorSeparation]
  intro target leftEdge rightEdge hne
  have hclosedDisjoint :
      Disjoint
        (interior (SiblingImage leftEdge))
        (closure (interior (SiblingImage rightEdge))) :=
    (hdisjoint target leftEdge rightEdge hne).closure_right
      isOpen_interior
  rwa [closure_interior_siblingImage_of_seed
    seed hseed rightEdge] at hclosedDisjoint

/--
The contact obtained by pulling a distinct sibling intersection back through
the left occurrence is frontier-labelled.
-/
theorem sibling_descend_isFrontierContact
    (hclassification :
      DistinctSiblingFrontierClassification)
    {target : CAPWindowClass}
    (leftEdge rightEdge : IncomingEdge target)
    (hne : leftEdge ≠ rightEdge) :
    IsFrontierContact
      (descendContact
        (siblingContactState target)
        leftEdge rightEdge) := by
  rw [isFrontierContact_iff]
  intro point hpoint hpointInterior
  have hbranch :
      edgeAffine leftEdge.1 point ∈
        ContactBranchLocus
          (siblingContactState target)
          leftEdge rightEdge :=
    ⟨point, hpoint, rfl⟩
  have hintersection :
      edgeAffine leftEdge.1 point ∈
        SiblingImage leftEdge ∩
          SiblingImage rightEdge := by
    rw [siblingImage_inter_eq_contactBranchLocus]
    exact hbranch
  have hfrontier :
      edgeAffine leftEdge.1 point ∈
        frontier (SiblingImage leftEdge) :=
    hclassification target leftEdge rightEdge
      hne hintersection
  have himageInterior :
      edgeAffine leftEdge.1 point ∈
        interior (SiblingImage leftEdge) := by
    exact
      (isOpenMap_edgeAffine leftEdge.1).image_interior_subset _
        ⟨point, hpointInterior, rfl⟩
  exact
    ((mem_frontier_iff_notMem_interior
      hintersection.1).1 hfrontier)
      himageInterior

/--
A nonempty distinct sibling intersection supplies an explicit state of the
frontier productive carrier once the two independently visible geometric
classifications are provided.
-/
theorem exists_frontierProductiveContactState_of_distinct_siblings
    (hgeometric :
      NonemptyDistinctSiblingClassification)
    (hfrontier :
      DistinctSiblingFrontierClassification)
    {target : CAPWindowClass}
    (leftEdge rightEdge : IncomingEdge target)
    (hne : leftEdge ≠ rightEdge)
    (hnonempty :
      (SiblingImage leftEdge ∩
        SiblingImage rightEdge).Nonempty) :
    ∃ state : FrontierProductiveContactState,
      state.1.1 =
        descendContact
          (siblingContactState target)
          leftEdge rightEdge := by
  have hbranchNonempty :
      (ContactBranchLocus
        (siblingContactState target)
        leftEdge rightEdge).Nonempty := by
    rwa [← siblingImage_inter_eq_contactBranchLocus]
  have hoverlap :
      GenuineWindowOverlap
        (descendContact
          (siblingContactState target)
          leftEdge rightEdge) := by
    apply
      (componentWindowOverlapLocus_nonempty_iff
        (descendContact
          (siblingContactState target)
          leftEdge rightEdge)).1
    rcases hbranchNonempty with
      ⟨point, sourcePoint, hsourcePoint, hpointEq⟩
    exact ⟨sourcePoint, hsourcePoint⟩
  let productiveState : ProductiveContactState :=
    ⟨descendContact
        (siblingContactState target)
        leftEdge rightEdge,
      hoverlap,
      hgeometric target leftEdge rightEdge
        hne hnonempty⟩
  let state : FrontierProductiveContactState :=
    ⟨productiveState,
      sibling_descend_isFrontierContact
        hfrontier leftEdge rightEdge hne⟩
  exact ⟨state, rfl⟩

/--
Entry theorem in the conventional geometric formulation: nonempty distinct
sibling contacts enter the frontier carrier from one seed interior,
pairwise-disjoint sibling interiors, and the independent physical-contact
classification.
-/
theorem exists_frontierProductiveContactState_of_interiorDisjoint_siblings
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty)
    (hdisjoint :
      DistinctSiblingInteriorDisjointness)
    (hgeometric :
      NonemptyDistinctSiblingClassification)
    {target : CAPWindowClass}
    (leftEdge rightEdge : IncomingEdge target)
    (hne : leftEdge ≠ rightEdge)
    (hnonempty :
      (SiblingImage leftEdge ∩
        SiblingImage rightEdge).Nonempty) :
    ∃ state : FrontierProductiveContactState,
      state.1.1 =
        descendContact
          (siblingContactState target)
          leftEdge rightEdge :=
  exists_frontierProductiveContactState_of_distinct_siblings
    hgeometric
    (distinctSiblingFrontierClassification_of_interiorDisjointness_of_seed
      seed hseed hdisjoint)
    leftEdge rightEdge hne hnonempty

/--
Under one seed interior, every frontier state embeds canonically into the
older pruned carrier.  The converse need not hold.
-/
def frontierToPruned
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty)
    (state : FrontierProductiveContactState) :
    PrunedProductiveContactState :=
  ⟨state.1,
    isProperBoundaryContact_of_frontier_of_interior
      state.1.1 state.2
      (all_capInternalWindows_interior_nonempty_of_seed
        seed hseed state.1.1.left)⟩

@[simp] theorem frontierToPruned_contact
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty)
    (state : FrontierProductiveContactState) :
    (frontierToPruned seed hseed state).1.1 =
      state.1.1 :=
  rfl

/-- Every frontier state is proper once one seed interior exists. -/
theorem frontier_state_not_diagonal_of_seed
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty)
    (state : FrontierProductiveContactState) :
    ¬ IsDiagonalContact state.1.1 :=
  (frontierToPruned seed hseed state).2

end
end CAPFrontierBoundaryCarrier
end HatHull
end EEPRH
