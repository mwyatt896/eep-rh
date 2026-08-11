import EEPRH.HatHull.CAPBoundaryDimensionObstruction

/-!
# The pruned off-diagonal CAP boundary carrier

The productive contact carrier contains the zero-shift diagonal state

`(W, W, 0)`

for every oriented internal window `W`.  Its overlap locus is the whole
two-dimensional window, so those states cannot belong to a strict
boundary-dimension automaton.

This file removes precisely those states and proves the strongest closure
facts available from the authenticated CAP occurrence table:

* the off-diagonal productive carrier and all of its typed arrows are finite;
* a descended state is diagonal exactly at one explicit algebraic
  coincidence equation;
* an exact coincidence branch is not a boundary fragment: it is the complete
  affine child window;
* distinct incoming occurrences of a diagonal parent always descend into the
  pruned carrier; and
* ordinary productive closure plus absence of exact diagonal re-entry implies
  exact graph-directed closure on the pruned carrier.

The last condition is intentionally visible.  It is the precise
strong-separation/no-exact-coincidence statement needed to prevent a proper
boundary contact from later becoming a whole-window contact.  It is not
inferred from numerical samples or smuggled into the definition of an edge.
-/

namespace EEPRH
namespace HatHull
namespace CAPPrunedBoundaryCarrier

open Set
open CAPReturnFourierModule
open CAPSourceDisplacementTable
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPGeometricContactBound
open CAPFiniteContactAutomaton
open CAPBoundaryDimensionObstruction

noncomputable section

/-! ## Exact occurrence separation -/

/--
For each parent metatile the exact source displacement attached to a child
slot is injective.

This is a kernel-checked finite proof over the twenty-two integral
`ℤ[ξ,φ]` source entries.  It uses `decide`, not a native-code oracle.
-/
theorem sourceChildDisplacementCoefficient_injective
    (parent : MetaTile) :
    Function.Injective
      (sourceChildDisplacementCoefficient parent) := by
  cases parent <;> decide

/--
An incoming occurrence is determined by its oriented source class and its
exact rank-four CAP translation.

This is the orientation-complete version of source-slot injectivity.  All
twenty-four target classes are checked by kernel reduction from the exact
occurrence table.
-/
theorem incomingEdge_signature_injective
    (target : CAPWindowClass) :
    Function.Injective
      (fun edge : IncomingEdge target =>
        (edgeSource edge.1,
          edgeCoefficientTranslation edge.1)) := by
  rcases target with ⟨kind, orientation⟩
  cases kind <;> fin_cases orientation <;> decide

theorem incomingEdge_eq_of_source_eq_of_translation_eq
    {target : CAPWindowClass}
    {leftEdge rightEdge : IncomingEdge target}
    (hsource :
      edgeSource leftEdge.1 =
        edgeSource rightEdge.1)
    (htranslation :
      edgeCoefficientTranslation leftEdge.1 =
        edgeCoefficientTranslation rightEdge.1) :
    leftEdge = rightEdge := by
  apply incomingEdge_signature_injective target
  exact Prod.ext hsource htranslation

/-! ## Diagonal states and exact branch coincidences -/

/-- A contact is diagonal when it compares one window with itself at shift 0. -/
def IsDiagonalContact
    (state : CAPWindowContactState) : Prop :=
  state.left = state.right ∧ state.shift = 0

/-- The proper boundary predicate removes exactly the full-window diagonal. -/
def IsProperBoundaryContact
    (state : CAPWindowContactState) : Prop :=
  ¬ IsDiagonalContact state

/--
The exact relation which makes one descended branch diagonal.

The two source colours must agree and the parent shift must be cancelled
exactly by the difference of the two occurrence translations.
-/
def ExactBranchCoincidence
    (state : CAPWindowContactState)
    (leftEdge : IncomingEdge state.left)
    (rightEdge : IncomingEdge state.right) : Prop :=
  edgeSource leftEdge.1 =
      edgeSource rightEdge.1 ∧
    state.shift +
        edgeCoefficientTranslation rightEdge.1 -
        edgeCoefficientTranslation leftEdge.1 =
      0

/-- CAP deflation is injective, hence detects zero exactly. -/
theorem capDeflate_eq_zero_iff
    (coefficient : CAPCoeff) :
    capDeflate coefficient = 0 ↔
      coefficient = 0 := by
  constructor
  · intro hcoefficient
    have hinflated :=
      congrArg capInflate hcoefficient
    simpa using hinflated
  · rintro rfl
    simp

/--
Diagonal re-entry is equivalent to the explicit branch-coincidence relation.
-/
theorem descendContact_diagonal_iff
    (state : CAPWindowContactState)
    (leftEdge : IncomingEdge state.left)
    (rightEdge : IncomingEdge state.right) :
    IsDiagonalContact
        (descendContact state leftEdge rightEdge) ↔
      ExactBranchCoincidence
        state leftEdge rightEdge := by
  simp only [IsDiagonalContact, ExactBranchCoincidence,
    descendContact, descendShift, capDeflate_eq_zero_iff]

theorem descendContact_proper_iff
    (state : CAPWindowContactState)
    (leftEdge : IncomingEdge state.left)
    (rightEdge : IncomingEdge state.right) :
    IsProperBoundaryContact
        (descendContact state leftEdge rightEdge) ↔
      ¬ ExactBranchCoincidence
        state leftEdge rightEdge := by
  exact not_congr
    (descendContact_diagonal_iff
      state leftEdge rightEdge)

/-!
## Coincidence states are genuine abstract overlaps

The re-entry relation is not vacuous.  Any two incoming occurrences with the
same source class canonically determine a parent contact whose shift is their
translation difference.  The common source window then maps to an entire
overlap branch and deflates back to a diagonal state.
-/

/--
Parent contact obtained by comparing two affine child occurrences.
-/
def occurrenceCoincidenceState
    {leftTarget rightTarget : CAPWindowClass}
    (leftEdge : IncomingEdge leftTarget)
    (rightEdge : IncomingEdge rightTarget) :
    CAPWindowContactState where
  left := leftTarget
  right := rightTarget
  shift :=
    edgeCoefficientTranslation leftEdge.1 -
      edgeCoefficientTranslation rightEdge.1

/-- The canonical occurrence-comparison state satisfies the exact shift equation. -/
theorem occurrenceCoincidenceState_exact
    {leftTarget rightTarget : CAPWindowClass}
    (leftEdge : IncomingEdge leftTarget)
    (rightEdge : IncomingEdge rightTarget)
    (hsource :
      edgeSource leftEdge.1 =
        edgeSource rightEdge.1) :
    ExactBranchCoincidence
      (occurrenceCoincidenceState
        leftEdge rightEdge)
      leftEdge rightEdge := by
  refine ⟨hsource, ?_⟩
  simp [occurrenceCoincidenceState]

/--
The canonical comparison state is a genuine component-window overlap.

This uses only nonemptiness and the exact graph-directed window equation:
the same source point is sent through the two child affine maps.
-/
theorem occurrenceCoincidenceState_genuine
    {leftTarget rightTarget : CAPWindowClass}
    (leftEdge : IncomingEdge leftTarget)
    (rightEdge : IncomingEdge rightTarget)
    (hsource :
      edgeSource leftEdge.1 =
        edgeSource rightEdge.1) :
    GenuineWindowOverlap
      (occurrenceCoincidenceState
        leftEdge rightEdge) := by
  obtain ⟨sourcePoint, hsourcePoint⟩ :=
    (capInternalWindows
      (edgeSource leftEdge.1)).nonempty
  have hrightSourcePoint :
      sourcePoint ∈
        capInternalWindows
          (edgeSource rightEdge.1) := by
    rwa [← hsource]
  refine
    ⟨edgeAffine leftEdge.1 sourcePoint, ?_,
      edgeAffine rightEdge.1 sourcePoint, ?_, ?_⟩
  · rw [mem_capInternalWindows_iff]
    exact
      ⟨leftEdge, sourcePoint,
        hsourcePoint, rfl⟩
  · rw [mem_capInternalWindows_iff]
    exact
      ⟨rightEdge, sourcePoint,
        hrightSourcePoint, rfl⟩
  · simp only [occurrenceCoincidenceState,
      edgeAffine, map_sub,
      capInternalProjection_edgeCoefficientTranslation]
    abel

/--
The canonical occurrence-comparison branch deflates to a diagonal contact.
-/
theorem occurrenceCoincidenceState_descends_diagonal
    {leftTarget rightTarget : CAPWindowClass}
    (leftEdge : IncomingEdge leftTarget)
    (rightEdge : IncomingEdge rightTarget)
    (hsource :
      edgeSource leftEdge.1 =
        edgeSource rightEdge.1) :
    IsDiagonalContact
      (descendContact
        (occurrenceCoincidenceState
          leftEdge rightEdge)
        leftEdge rightEdge) :=
  (descendContact_diagonal_iff
    (occurrenceCoincidenceState
      leftEdge rightEdge)
    leftEdge rightEdge).2
      (occurrenceCoincidenceState_exact
        leftEdge rightEdge hsource)

/-! ## A diagonal branch is a complete child window -/

/-- The overlap locus of a zero-shift self-contact is the whole window. -/
theorem diagonal_componentWindowOverlapLocus
    (target : CAPWindowClass) :
    ComponentWindowOverlapLocus
        (diagonalContactState target) =
      capInternalWindows target := by
  ext point
  constructor
  · intro hpoint
    exact hpoint.1
  · intro hpoint
    exact
      ⟨hpoint, point, hpoint, by
        simp [diagonalContactState]⟩

/--
If a branch re-enters the diagonal, its branch locus is the complete affine
child window.  Thus the omitted branch is a genuine two-dimensional
coincidence component, not a negligible boundary point.
-/
theorem contactBranchLocus_eq_fullChild_of_exactBranchCoincidence
    (state : CAPWindowContactState)
    (leftEdge : IncomingEdge state.left)
    (rightEdge : IncomingEdge state.right)
    (hcoincidence :
      ExactBranchCoincidence
        state leftEdge rightEdge) :
    ContactBranchLocus state leftEdge rightEdge =
      edgeAffine leftEdge.1 ''
        capInternalWindows
          (edgeSource leftEdge.1) := by
  have hdiagonal :
      IsDiagonalContact
        (descendContact state leftEdge rightEdge) :=
    (descendContact_diagonal_iff
      state leftEdge rightEdge).2 hcoincidence
  rcases hdiagonal with
    ⟨hclasses, hshift⟩
  simp only [ContactBranchLocus]
  rw [show
    descendContact state leftEdge rightEdge =
      diagonalContactState
        (edgeSource leftEdge.1) by
      rw [CAPWindowContactState.mk.injEq]
      exact ⟨rfl, hclasses.symm, hshift⟩]
  exact
    congrArg
      (Set.image (edgeAffine leftEdge.1))
      (diagonal_componentWindowOverlapLocus
        (edgeSource leftEdge.1))

/--
Every branch is either a proper off-diagonal branch or an exact complete
child-window coincidence branch.
-/
theorem contactBranch_proper_or_fullChild
    (state : CAPWindowContactState)
    (leftEdge : IncomingEdge state.left)
    (rightEdge : IncomingEdge state.right) :
    IsProperBoundaryContact
        (descendContact state leftEdge rightEdge) ∨
      ContactBranchLocus state leftEdge rightEdge =
        edgeAffine leftEdge.1 ''
          capInternalWindows
            (edgeSource leftEdge.1) := by
  by_cases hcoincidence :
      ExactBranchCoincidence
        state leftEdge rightEdge
  · exact Or.inr
      (contactBranchLocus_eq_fullChild_of_exactBranchCoincidence
        state leftEdge rightEdge hcoincidence)
  · exact Or.inl
      ((descendContact_proper_iff
        state leftEdge rightEdge).2 hcoincidence)

/-! ## Distinct initial siblings enter the proper carrier -/

/--
Two distinct incoming occurrences of the same target cannot produce a
diagonal descendant from the target's zero-shift self-contact.
-/
theorem diagonal_descend_proper_of_ne
    {target : CAPWindowClass}
    (leftEdge rightEdge : IncomingEdge target)
    (hne : leftEdge ≠ rightEdge) :
    IsProperBoundaryContact
      (descendContact
        (diagonalContactState target)
        leftEdge rightEdge) := by
  intro hdiagonal
  have hcoincidence :=
    (descendContact_diagonal_iff
      (diagonalContactState target)
      leftEdge rightEdge).1 hdiagonal
  apply hne
  apply
    incomingEdge_eq_of_source_eq_of_translation_eq
      hcoincidence.1
  have hshift := hcoincidence.2
  simp only [diagonalContactState, zero_add] at hshift
  exact (sub_eq_zero.mp hshift).symm

/-! ## The finite pruned productive carrier -/

/--
A productive contact whose overlap is not a zero-shift whole-window
self-overlap.
-/
abbrev PrunedProductiveContactState :=
  {state : ProductiveContactState //
    IsProperBoundaryContact state.1}

/-- The pruned state carrier remains finite. -/
noncomputable instance prunedProductiveContactStateFintype :
    Fintype PrunedProductiveContactState :=
  Fintype.ofFinite PrunedProductiveContactState

/-- A typed productive edge whose source and target both lie in the pruned carrier. -/
structure PrunedProductiveContactEdge
    (source target : PrunedProductiveContactState) where
  toProductiveContactEdge :
    ProductiveContactEdge source.1 target.1

/-- Every fixed pruned edge type is finite. -/
noncomputable instance prunedProductiveContactEdgeFintype
    (source target : PrunedProductiveContactState) :
    Fintype (PrunedProductiveContactEdge source target) := by
  let encode :
      PrunedProductiveContactEdge source target →
        ProductiveContactEdge source.1 target.1 :=
    fun edge => edge.toProductiveContactEdge
  let finiteInstance :
      Finite (PrunedProductiveContactEdge source target) :=
    Finite.of_injective encode (by
      intro left right hequality
      cases left
      cases right
      cases hequality
      rfl)
  exact @Fintype.ofFinite
    (PrunedProductiveContactEdge source target)
    finiteInstance

/-- Complete finite arrow carrier of the pruned automaton. -/
abbrev PrunedProductiveContactArrow :=
  Σ source : PrunedProductiveContactState,
    Σ target : PrunedProductiveContactState,
      PrunedProductiveContactEdge source target

noncomputable instance prunedProductiveContactArrowFintype :
    Fintype PrunedProductiveContactArrow :=
  Fintype.ofFinite PrunedProductiveContactArrow

/-- Exact affine branch carried by one pruned arrow. -/
def PrunedProductiveContactEdge.branchLocus
    {source target : PrunedProductiveContactState}
    (edge : PrunedProductiveContactEdge source target) :
    Set CAPProjectionPlane :=
  edge.toProductiveContactEdge.branchLocus

theorem PrunedProductiveContactEdge.branchLocus_subset
    {source target : PrunedProductiveContactState}
    (edge : PrunedProductiveContactEdge source target) :
    edge.branchLocus ⊆
      ComponentWindowOverlapLocus source.1.1 :=
  edge.toProductiveContactEdge.branchLocus_subset

/-! ## Exact closure and its remaining separation relation -/

/--
No nonempty branch from the pruned carrier returns to a diagonal
whole-window state.

By `descendContact_diagonal_iff`, this is exactly the absence of a reachable
source/translation coincidence.  The `Nonempty` guard is essential:
coincidences on empty symbolic branches do not affect the overlap recursion.
-/
def NoDiagonalReentry : Prop :=
  ∀ (source : PrunedProductiveContactState)
    (leftEdge : IncomingEdge source.1.1.left)
    (rightEdge : IncomingEdge source.1.1.right),
    (ContactBranchLocus
      source.1.1 leftEdge rightEdge).Nonempty →
      ¬ ExactBranchCoincidence
        source.1.1 leftEdge rightEdge

/--
The exact graph-directed closure interface on the pruned carrier.
-/
def PrunedProductiveBranchClosure : Prop :=
  ∀ (source : PrunedProductiveContactState)
    (point : CAPProjectionPlane),
    point ∈
        ComponentWindowOverlapLocus source.1.1 →
      ∃ (target : PrunedProductiveContactState)
        (edge :
          PrunedProductiveContactEdge source target),
        point ∈ edge.branchLocus

/--
Ordinary productive closure plus the explicit no-diagonal-reentry relation
gives closure on the pruned boundary carrier.
-/
theorem prunedProductiveBranchClosure_of
    (hclosure : ProductiveBranchClosure)
    (hnoReentry : NoDiagonalReentry) :
    PrunedProductiveBranchClosure := by
  intro source point hpoint
  rcases
      hclosure source.1 point hpoint with
    ⟨leftEdge, rightEdge, hbranch, hgeometric⟩
  have hbranchNonempty :
      (ContactBranchLocus
        source.1.1 leftEdge rightEdge).Nonempty :=
    ⟨point, hbranch⟩
  have hproper :
      IsProperBoundaryContact
        (descendContact
          source.1.1 leftEdge rightEdge) :=
    (descendContact_proper_iff
      source.1.1 leftEdge rightEdge).2
      (hnoReentry source leftEdge rightEdge
        hbranchNonempty)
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
  let productiveTarget : ProductiveContactState :=
    ⟨descendContact
        source.1.1 leftEdge rightEdge,
      hoverlap, hgeometric⟩
  let target : PrunedProductiveContactState :=
    ⟨productiveTarget, hproper⟩
  let productiveEdge :
      ProductiveContactEdge
        source.1 productiveTarget :=
    { leftEdge := leftEdge
      rightEdge := rightEdge
      target_eq := rfl }
  let edge :
      PrunedProductiveContactEdge
        source target :=
    ⟨productiveEdge⟩
  refine ⟨target, edge, ?_⟩
  exact hbranch

/--
Conditional exact graph-directed recursion on the finite pruned carrier.
-/
theorem prunedProductiveContact_graphDirected
    (hclosure : PrunedProductiveBranchClosure)
    (source : PrunedProductiveContactState) :
    ComponentWindowOverlapLocus source.1.1 =
      ⋃ target : PrunedProductiveContactState,
        ⋃ edge :
            PrunedProductiveContactEdge source target,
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

end
end CAPPrunedBoundaryCarrier
end HatHull
end EEPRH
