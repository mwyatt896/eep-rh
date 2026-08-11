import EEPRH.HatHull.CAPGeometricContactBound

/-!
# The finite symbolic CAP contact automaton

The abstract CAP internal windows satisfy a twenty-four-component
graph-directed fixed equation.  `CAPWindowContactScaffold` derives the exact
descent rule for an overlap translation, while
`CAPGeometricContactBound` proves that contacts which are both internal
window overlaps and physical support contacts form a finite set.

This file packages those results as a finite typed contact automaton without
enumerating a contact table.

There are two logically distinct statements.

* The component-window overlap loci satisfy an unconditional exact
  graph-directed recursion over all pairs of incoming CAP edges.
* Restricting that recursion to the finite geometrically productive carrier
  requires one further semantic bridge: every nonempty overlap branch which
  represents a genuine boundary piece must again be geometrically
  productive after descent.

The published integral CAP occurrence table and the abstract internal-window
IFS determine the first statement.  They do not by themselves identify the
abstract windows with the physical polygon/fractile boundaries, so the
second statement is isolated as a single exact interface rather than assumed
or inferred from finite computation.
-/

namespace EEPRH
namespace HatHull
namespace CAPFiniteContactAutomaton

open Set
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPGeometricContactBound
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Exact component-window overlap loci -/

/--
The locus of left-window points participating in one typed translated
overlap.

The equation uses the same convention as `GenuineWindowOverlap`:

`leftPoint = rightPoint + shift⋆`.
-/
def ComponentWindowOverlapLocus
    (state : CAPWindowContactState) :
    Set CAPProjectionPlane :=
  {leftPoint |
    leftPoint ∈ capInternalWindows state.left ∧
      ∃ rightPoint ∈ capInternalWindows state.right,
        leftPoint =
          rightPoint +
            capInternalProjection state.shift}

@[simp] theorem mem_componentWindowOverlapLocus_iff
    (state : CAPWindowContactState)
    (leftPoint : CAPProjectionPlane) :
    leftPoint ∈ ComponentWindowOverlapLocus state ↔
      leftPoint ∈ capInternalWindows state.left ∧
        ∃ rightPoint ∈ capInternalWindows state.right,
          leftPoint =
            rightPoint +
              capInternalProjection state.shift :=
  Iff.rfl

/-- A typed genuine overlap is exactly a nonempty component-overlap locus. -/
theorem componentWindowOverlapLocus_nonempty_iff
    (state : CAPWindowContactState) :
    (ComponentWindowOverlapLocus state).Nonempty ↔
      GenuineWindowOverlap state := by
  constructor
  · rintro ⟨leftPoint, hleftPoint, rightPoint,
      hrightPoint, hequality⟩
    exact
      ⟨leftPoint, hleftPoint, rightPoint,
        hrightPoint, hequality⟩
  · rintro ⟨leftPoint, hleftPoint, rightPoint,
      hrightPoint, hequality⟩
    exact
      ⟨leftPoint, hleftPoint, rightPoint,
        hrightPoint, hequality⟩

/-! ## The exact affine overlap identity -/

/--
Pulling two affine child points back through their incoming edges is
equivalent to replacing the target translation by `descendShift`.

This is the pointwise, bidirectional version of the descent calculation.
-/
theorem edgeAffine_overlap_iff_descended
    (shift : CAPCoeff)
    (leftEdge rightEdge : CAPWindowEdge)
    (leftSource rightSource : CAPProjectionPlane) :
    edgeAffine leftEdge leftSource =
        edgeAffine rightEdge rightSource +
          capInternalProjection shift ↔
      leftSource =
        rightSource +
          capInternalProjection
            (descendShift shift leftEdge rightEdge) := by
  rw [capInternalProjection_descendShift]
  have heta : etaConjReal ≠ 0 :=
    ne_of_gt etaConjReal_pos
  constructor
  · intro hoverlap
    apply Prod.ext
    ·
      have hcoord :=
        congrArg (fun point : CAPProjectionPlane => point.1)
          hoverlap
      simp only [edgeAffine, Prod.smul_fst, Prod.fst_add,
        Prod.fst_sub, smul_eq_mul] at hcoord ⊢
      field_simp [heta]
      linarith
    ·
      have hcoord :=
        congrArg (fun point : CAPProjectionPlane => point.2)
          hoverlap
      simp only [edgeAffine, Prod.smul_snd, Prod.snd_add,
        Prod.snd_sub, smul_eq_mul] at hcoord ⊢
      field_simp [heta]
      linarith
  · intro hdescended
    apply Prod.ext
    ·
      have hcoord :=
        congrArg (fun point : CAPProjectionPlane => point.1)
          hdescended
      simp only [edgeAffine, Prod.smul_fst, Prod.fst_add,
        Prod.fst_sub, smul_eq_mul] at hcoord ⊢
      field_simp [heta] at hcoord
      linarith
    ·
      have hcoord :=
        congrArg (fun point : CAPProjectionPlane => point.2)
          hdescended
      simp only [edgeAffine, Prod.smul_snd, Prod.snd_add,
        Prod.snd_sub, smul_eq_mul] at hcoord ⊢
      field_simp [heta] at hcoord
      linarith

/-! ## Unconditional graph-directed overlap recursion -/

/--
The exact branch of a contact locus selected by one pair of incoming edges.
It is the left affine image of the descended component-overlap locus.
-/
def ContactBranchLocus
    (state : CAPWindowContactState)
    (leftEdge : IncomingEdge state.left)
    (rightEdge : IncomingEdge state.right) :
    Set CAPProjectionPlane :=
  edgeAffine leftEdge.1 ''
    ComponentWindowOverlapLocus
      (descendContact state leftEdge rightEdge)

/--
Every component-window overlap is the union of the affine images of all its
descended overlap loci.

This equality is purely symbolic.  It follows from the fixed component
window equation and the exact CAP descent identity; no boundary sample or
precomputed neighbour table enters the proof.
-/
theorem componentWindowOverlapLocus_graphDirected
    (state : CAPWindowContactState) :
    ComponentWindowOverlapLocus state =
      ⋃ leftEdge : IncomingEdge state.left,
        ⋃ rightEdge : IncomingEdge state.right,
          ContactBranchLocus state leftEdge rightEdge := by
  ext point
  constructor
  · rintro ⟨hleftPoint, rightPoint,
      hrightPoint, hequality⟩
    rw [mem_capInternalWindows_iff] at hleftPoint
    rw [mem_capInternalWindows_iff] at hrightPoint
    rcases hleftPoint with
      ⟨leftEdge, leftSource, hleftSource, hleftEq⟩
    rcases hrightPoint with
      ⟨rightEdge, rightSource, hrightSource, hrightEq⟩
    rw [mem_iUnion]
    refine ⟨leftEdge, ?_⟩
    rw [mem_iUnion]
    refine ⟨rightEdge, ?_⟩
    refine ⟨leftSource, ?_, hleftEq.symm⟩
    refine
      ⟨hleftSource, rightSource, hrightSource, ?_⟩
    apply
      (edgeAffine_overlap_iff_descended
        state.shift leftEdge.1 rightEdge.1
        leftSource rightSource).mp
    rw [← hleftEq, ← hrightEq]
    exact hequality
  · intro hpoint
    rw [mem_iUnion] at hpoint
    rcases hpoint with ⟨leftEdge, hpoint⟩
    rw [mem_iUnion] at hpoint
    rcases hpoint with
      ⟨rightEdge, leftSource, hsource, hpointEq⟩
    rcases hsource with
      ⟨hleftSource, rightSource,
        hrightSource, hdescended⟩
    refine
      ⟨?_,
        edgeAffine rightEdge.1 rightSource,
        ?_, ?_⟩
    · rw [mem_capInternalWindows_iff]
      exact
        ⟨leftEdge, leftSource,
          hleftSource, hpointEq.symm⟩
    · rw [mem_capInternalWindows_iff]
      exact
        ⟨rightEdge, rightSource,
          hrightSource, rfl⟩
    · rw [← hpointEq]
      exact
        (edgeAffine_overlap_iff_descended
          state.shift leftEdge.1 rightEdge.1
          leftSource rightSource).mpr
          hdescended

/-! ## The finite typed productive carrier -/

/--
One state of the finite productive CAP contact automaton.

Its value is a full rank-four contact state and its proof records both an
internal component-window overlap and a physical support-envelope contact.
-/
abbrev ProductiveContactState :=
  {state : CAPWindowContactState //
    ProductiveGeometricContact state}

/-- The productive carrier is finite by the joint Minkowski bound. -/
noncomputable instance productiveContactStateFintype :
    Fintype ProductiveContactState :=
  finite_productiveGeometricContacts.fintype

/-- Underlying exact contact state of one productive automaton vertex. -/
def ProductiveContactState.contact
    (state : ProductiveContactState) :
    CAPWindowContactState :=
  state.1

/-- Every productive automaton vertex has a nonempty overlap locus. -/
theorem ProductiveContactState.overlapLocus_nonempty
    (state : ProductiveContactState) :
    (ComponentWindowOverlapLocus state.1).Nonempty :=
  (componentWindowOverlapLocus_nonempty_iff state.1).2
    state.2.1

/--
A typed productive descent edge.

The source determines a pair of incoming occurrence edges.  The target is
required to be exactly their descended contact and to remain in the finite
productive carrier.
-/
structure ProductiveContactEdge
    (source target : ProductiveContactState) where
  leftEdge : IncomingEdge source.1.left
  rightEdge : IncomingEdge source.1.right
  target_eq :
    target.1 =
      descendContact source.1 leftEdge rightEdge

/-- Every productive contact-edge type is finite. -/
noncomputable instance productiveContactEdgeFinite
    (source target : ProductiveContactState) :
    Finite (ProductiveContactEdge source target) := by
  let encode :
      ProductiveContactEdge source target →
        IncomingEdge source.1.left ×
          IncomingEdge source.1.right :=
    fun edge => (edge.leftEdge, edge.rightEdge)
  apply Finite.of_injective encode
  intro left right hequality
  rcases left with
    ⟨leftLeftEdge, leftRightEdge, leftTargetEq⟩
  rcases right with
    ⟨rightLeftEdge, rightRightEdge, rightTargetEq⟩
  change
    (leftLeftEdge, leftRightEdge) =
      (rightLeftEdge, rightRightEdge) at hequality
  cases hequality
  rfl

/-- Finite presentation of the arrows between a fixed ordered state pair. -/
noncomputable instance productiveContactEdgeFintype
    (source target : ProductiveContactState) :
    Fintype (ProductiveContactEdge source target) :=
  Fintype.ofFinite (ProductiveContactEdge source target)

/-- One arrow in the complete typed productive contact automaton. -/
abbrev ProductiveContactArrow :=
  Σ source : ProductiveContactState,
    Σ target : ProductiveContactState,
      ProductiveContactEdge source target

/--
The complete arrow carrier is finite as well: its endpoints range over the
finite productive state carrier and an arrow is determined by a finite pair
of incoming occurrence edges.
-/
noncomputable instance productiveContactArrowFinite :
    Finite ProductiveContactArrow := by
  infer_instance

/-- A finite presentation of the complete symbolic arrow carrier. -/
noncomputable instance productiveContactArrowFintype :
    Fintype ProductiveContactArrow :=
  Fintype.ofFinite ProductiveContactArrow

/-- The exact affine branch carried by one productive automaton edge. -/
def ProductiveContactEdge.branchLocus
    {source target : ProductiveContactState}
    (edge : ProductiveContactEdge source target) :
    Set CAPProjectionPlane :=
  edgeAffine edge.leftEdge.1 ''
    ComponentWindowOverlapLocus target.1

/--
Every productive edge branch is contained in its source component-overlap
locus.
-/
theorem ProductiveContactEdge.branchLocus_subset
    {source target : ProductiveContactState}
    (edge : ProductiveContactEdge source target) :
    edge.branchLocus ⊆
      ComponentWindowOverlapLocus source.1 := by
  rw [componentWindowOverlapLocus_graphDirected source.1]
  intro point hpoint
  rw [mem_iUnion]
  refine ⟨edge.leftEdge, ?_⟩
  rw [mem_iUnion]
  refine ⟨edge.rightEdge, ?_⟩
  simpa [ProductiveContactEdge.branchLocus,
    ContactBranchLocus, edge.target_eq] using hpoint

/-! ## The one exact semantic bridge to a finite boundary recursion -/

/--
The missing physical-boundary compatibility statement.

For every point in every productive overlap locus, the pair of incoming
window branches which contains that point can be chosen so that the
descended contact is again a physical geometric contact.  Genuine internal
overlap of that descendant then follows from the same point witness, so this
is the only additional semantic content required for closure on the finite
productive carrier.

Proving this bridge requires identifying the abstract component windows with
the actual physical polygon/fractile boundary contacts.  The currently
authenticated CAP data gives the occurrence graph and polygonal boundary
walks but not the ordered fractile edge substitution or a polygon-region
certificate, so it does not determine this statement.
-/
def ProductiveBranchClosure : Prop :=
  ∀ (state : ProductiveContactState)
    (point : CAPProjectionPlane),
    point ∈ ComponentWindowOverlapLocus state.1 →
      ∃ (leftEdge : IncomingEdge state.1.left)
        (rightEdge : IncomingEdge state.1.right),
        point ∈ ContactBranchLocus
          state.1 leftEdge rightEdge ∧
        GeometricContact
          (descendContact state.1 leftEdge rightEdge)

/--
The productive branch-closure bridge promotes every selected branch to a
typed edge of the finite contact automaton.
-/
theorem exists_productiveContactEdge_through_point
    (hclosure : ProductiveBranchClosure)
    (source : ProductiveContactState)
    (point : CAPProjectionPlane)
    (hpoint :
      point ∈ ComponentWindowOverlapLocus source.1) :
    ∃ (target : ProductiveContactState)
      (edge : ProductiveContactEdge source target),
      point ∈ edge.branchLocus := by
  rcases hclosure source point hpoint with
    ⟨leftEdge, rightEdge, hbranch, hgeometric⟩
  have hoverlap :
      GenuineWindowOverlap
        (descendContact source.1 leftEdge rightEdge) := by
    apply
      (componentWindowOverlapLocus_nonempty_iff
        (descendContact source.1 leftEdge rightEdge)).1
    rcases hbranch with
      ⟨leftSource, hleftSource, hpointEq⟩
    exact ⟨leftSource, hleftSource⟩
  let target : ProductiveContactState :=
    ⟨descendContact source.1 leftEdge rightEdge,
      hoverlap, hgeometric⟩
  have htarget :
      target.1 =
        descendContact source.1 leftEdge rightEdge :=
    rfl
  let edge : ProductiveContactEdge source target :=
    ⟨leftEdge, rightEdge, htarget⟩
  refine ⟨target, edge, ?_⟩
  exact hbranch

/--
Conditional finite graph-directed boundary recursion.

Once the single physical-boundary bridge is supplied, every productive
overlap locus is exactly the union of the branches carried by the finite
typed productive contact automaton.
-/
theorem productiveContact_graphDirected
    (hclosure : ProductiveBranchClosure)
    (source : ProductiveContactState) :
    ComponentWindowOverlapLocus source.1 =
      ⋃ target : ProductiveContactState,
        ⋃ edge : ProductiveContactEdge source target,
          edge.branchLocus := by
  ext point
  constructor
  · intro hpoint
    rcases
        exists_productiveContactEdge_through_point
          hclosure source point hpoint with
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
end CAPFiniteContactAutomaton
end HatHull
end EEPRH
