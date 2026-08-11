import EEPRH.HatHull.CAPInfiniteOccurrenceTower
import EEPRH.HatHull.CAPInternalWindowIFS

/-!
# Oriented occurrence substitution for the fixed-H CAP tower

The published CAP control-point recurrence is indexed by twenty-four
translational colours: four metatile types in six orientations.  This file
puts the already authenticated source occurrence table into that
twenty-four-colour convention at the level of *occurrence addresses*.

Occurrence addresses are retained throughout.  In particular, two children
which happen to have the same control point are not identified.  The main
decomposition is therefore an equivalence of dependent sums, rather than an
equality of geometric support sets:

* every depth-`n+1` fixed-H occurrence is uniquely a depth-`n` occurrence
  together with one terminal child slot;
* the successor occurrences of any fixed target colour are the disjoint
  dependent sum, over all twenty-four source colours, of the children whose
  oriented source edge has that source and target.

The source paper writes its recurrence in target-first matrix notation,

`Λ_target = ⋃̇_source (η Λ_source + D_target,source)`.

The executable source table in `CAPSourceDisplacementTable` is naturally
parent-first:

`sourceDisplacementSet source target`.

Consequently the paper matrix is the transpose of the argument order of the
executable table.  The theorem
`bgsDisplacementSet_sourceTarget_transpose` records this convention
explicitly; `edgeSource` is the parent colour and `edgeTarget` is the child
colour.

This is a finite occurrence-substitution theorem only.  It does not assert
polygonal coverage, nonoverlap, local finiteness, Delone properties,
recognizability, a model-set description, or construction of the physical
Hat hull.
-/

namespace EEPRH
namespace HatHull
namespace CAPOrientedOccurrenceSubstitution

open MetaTile
open CAPControlPointSource
open CAPSourceDisplacementTable
open CAPPointedPatchTower
open CAPInfiniteOccurrenceTower
open CAPInternalWindowIFS

noncomputable section

/-! ## Source/target convention -/

/--
The displacement matrix in target-first notation.

`bgsDisplacementSet target source` is the set of displacements of children
of colour `target` occurring in a parent of colour `source`.
-/
def bgsDisplacementSet
    (target source : CAPWindowClass) :
    Finset CAPPhysicalPoint :=
  sourceDisplacementSet source target

/--
The target-first displacement matrix is exactly the transpose of the
parent-first executable source table.
-/
@[simp] theorem bgsDisplacementSet_sourceTarget_transpose
    (target source : CAPWindowClass) :
    bgsDisplacementSet target source =
      sourceDisplacementSet source target :=
  rfl

/--
Every oriented source-table edge contributes its displacement to the
target-first matrix entry indexed by its child colour and parent colour.

This theorem audits the convention used by `edgeSource` and `edgeTarget`
against the source displacement recurrence.
-/
theorem orientedChildDisplacement_mem_bgsDisplacementSet
    (edge : CAPWindowEdge) :
    orientedChildDisplacement (edgeSource edge) edge.2 ∈
      bgsDisplacementSet
        (edgeTarget edge) (edgeSource edge) := by
  rw [bgsDisplacementSet_sourceTarget_transpose]
  rw [mem_sourceDisplacementSet_iff]
  exact ⟨edge.2, rfl, rfl⟩

/-- There are exactly twenty-four oriented occurrence colours. -/
theorem card_CAPWindowClass :
    Fintype.card CAPWindowClass = 24 :=
  card_capOrientedMetaTile

/-! ## Oriented colours of fixed-H occurrences -/

/--
The oriented colour of one fixed-H occurrence address.

The first coordinate is its terminal metatile type.  The second coordinate
is the accumulated absolute sixfold orientation starting from the
reference-oriented root.
-/
def fixedHOccurrenceClass
    {depth : ℕ}
    (path : FixedHOccurrence depth) :
    CAPWindowClass :=
  (terminalChildType path,
    terminalOrientation 0 path)

/-- The twenty-four colour class is also exposed as an occurrence subset. -/
def fixedHColourOccurrenceSet
    (depth : ℕ)
    (colour : CAPWindowClass) :
    Set (FixedHOccurrence depth) :=
  {path | fixedHOccurrenceClass path = colour}

/-- Occurrences of one oriented colour, retaining their full addresses. -/
abbrev FixedHColourOccurrence
    (depth : ℕ)
    (colour : CAPWindowClass) :=
  fixedHColourOccurrenceSet depth colour

@[simp] theorem mem_fixedHColourOccurrenceSet_iff
    {depth : ℕ}
    {colour : CAPWindowClass}
    {path : FixedHOccurrence depth} :
    path ∈ fixedHColourOccurrenceSet depth colour ↔
      fixedHOccurrenceClass path = colour :=
  Iff.rfl

/--
Appending one terminal source-table child adds its relative orientation to
the absolute orientation already accumulated by the coarse occurrence.
-/
theorem terminalOrientation_appendTerminalChild :
    ∀ {parent : MetaTile}
      {depth : ℕ}
      (initial : Fin 6)
      (path : CAPChildPath parent depth)
      (slot : ChildSlot (terminalChildType path)),
      terminalOrientation initial
          (appendTerminalChild path slot) =
        addOrientation
          (terminalOrientation initial path)
          (sourceChildOrientation
            (terminalChildType path) slot) := by
  intro parent depth
  induction depth generalizing parent with
  | zero =>
      intro initial path slot
      cases path
      rfl
  | succ depth inductionHypothesis =>
      intro initial path slot
      exact
        inductionHypothesis
          (addOrientation initial
            (sourceChildOrientation parent path.1))
          path.2 slot

/--
Occurrence colour refinement is exactly the oriented source-table edge
transition.
-/
theorem fixedHOccurrenceClass_appendTerminalChild
    {depth : ℕ}
    (path : FixedHOccurrence depth)
    (slot : ChildSlot (terminalChildType path)) :
    fixedHOccurrenceClass
        (appendTerminalChild path slot) =
      orientedChildClass
        (fixedHOccurrenceClass path) slot := by
  apply Prod.ext
  · exact
      terminalChildType_appendTerminalChild
        path slot
  · exact
      terminalOrientation_appendTerminalChild
        0 path slot

/-! ## Exact one-step occurrence refinement -/

/-- A coarse fixed-H occurrence together with one legal terminal child. -/
abbrev FixedHOccurrenceChild (depth : ℕ) :=
  Σ path : FixedHOccurrence depth,
    ChildSlot (terminalChildType path)

/-- The oriented substitution edge selected by an occurrence child. -/
def fixedHOccurrenceChildEdge
    {depth : ℕ}
    (child : FixedHOccurrenceChild depth) :
    CAPWindowEdge :=
  ⟨fixedHOccurrenceClass child.1, child.2⟩

@[simp] theorem edgeSource_fixedHOccurrenceChildEdge
    {depth : ℕ}
    (child : FixedHOccurrenceChild depth) :
    edgeSource (fixedHOccurrenceChildEdge child) =
      fixedHOccurrenceClass child.1 :=
  rfl

@[simp] theorem edgeTarget_fixedHOccurrenceChildEdge
    {depth : ℕ}
    (child : FixedHOccurrenceChild depth) :
    edgeTarget (fixedHOccurrenceChildEdge child) =
      fixedHOccurrenceClass
        (appendTerminalChild child.1 child.2) := by
  exact
    (fixedHOccurrenceClass_appendTerminalChild
      child.1 child.2).symm

/--
Splitting a freshly appended occurrence recovers its chosen terminal child
slot, up to the dependent type transport forced by truncation.
-/
theorem lastTerminalChild_appendTerminalChild
    {parent : MetaTile}
    {depth : ℕ}
    (path : CAPChildPath parent depth)
    (slot : ChildSlot (terminalChildType path)) :
    lastTerminalChild
        (appendTerminalChild path slot) ≍ slot := by
  induction depth generalizing parent with
  | zero =>
      cases path
      rfl
  | succ depth inductionHypothesis =>
      exact
        inductionHypothesis path.2 slot

/--
Every depth-`n+1` fixed-H occurrence is exactly one depth-`n` occurrence
together with one terminal source-table child slot.
-/
def fixedHSuccessorOccurrenceEquiv
    (depth : ℕ) :
    FixedHOccurrence (depth + 1) ≃
      FixedHOccurrenceChild depth where
  toFun path :=
    ⟨truncateTerminalChild path,
      lastTerminalChild path⟩
  invFun child :=
    appendTerminalChild child.1 child.2
  left_inv path :=
    appendTerminalChild_truncateTerminalChild path
  right_inv child := by
    rcases child with ⟨path, slot⟩
    apply Sigma.ext
    · exact
        truncateTerminalChild_appendTerminalChild
          path slot
    · exact
        lastTerminalChild_appendTerminalChild
          path slot

/-! ## Target fibres and disjoint source-colour decomposition -/

/-- Children whose oriented edge ends in a prescribed target colour. -/
def fixedHTargetChildSet
    (depth : ℕ)
    (target : CAPWindowClass) :
    Set (FixedHOccurrenceChild depth) :=
  {child |
    edgeTarget (fixedHOccurrenceChildEdge child) =
      target}

/-- Occurrence children of one prescribed target colour. -/
abbrev FixedHTargetChild
    (depth : ℕ)
    (target : CAPWindowClass) :=
  fixedHTargetChildSet depth target

/--
Refining an occurrence child and forgetting the split is an exact
equivalence between target-coloured children and target-coloured successor
occurrences.
-/
def fixedHTargetChildEquivTargetOccurrence
    (depth : ℕ)
    (target : CAPWindowClass) :
    FixedHTargetChild depth target ≃
      FixedHColourOccurrence (depth + 1) target where
  toFun child :=
    ⟨(fixedHSuccessorOccurrenceEquiv depth).symm child.1,
      by
        change
          fixedHOccurrenceClass
              (appendTerminalChild
                child.1.1 child.1.2) =
            target
        rw [← edgeTarget_fixedHOccurrenceChildEdge]
        exact child.2⟩
  invFun occurrence :=
    ⟨fixedHSuccessorOccurrenceEquiv depth occurrence.1,
      by
        let child :=
          fixedHSuccessorOccurrenceEquiv depth
            occurrence.1
        calc
          edgeTarget
              (fixedHOccurrenceChildEdge child) =
              fixedHOccurrenceClass
                ((fixedHSuccessorOccurrenceEquiv depth).symm
                  child) := by
                    exact
                      edgeTarget_fixedHOccurrenceChildEdge
                        child
          _ = fixedHOccurrenceClass occurrence.1 := by
                rw [
                  Equiv.symm_apply_apply
                    (fixedHSuccessorOccurrenceEquiv depth)
                    occurrence.1]
          _ = target :=
                occurrence.2⟩
  left_inv child := by
    apply Subtype.ext
    exact
      Equiv.apply_symm_apply
        (fixedHSuccessorOccurrenceEquiv depth)
        child.1
  right_inv occurrence := by
    apply Subtype.ext
    exact
      Equiv.symm_apply_apply
        (fixedHSuccessorOccurrenceEquiv depth)
        occurrence.1

/--
Children with a fixed source and target colour.

This is a subtype of occurrence addresses, not a set of control points, so
all source-table multiplicities remain visible.
-/
def fixedHSourceTargetChildSet
    (depth : ℕ)
    (source target : CAPWindowClass) :
    Set (FixedHTargetChild depth target) :=
  {child |
    edgeSource
        (fixedHOccurrenceChildEdge child.1) =
      source}

/-- One source-colour summand inside a fixed target-colour refinement. -/
abbrev FixedHSourceTargetChild
    (depth : ℕ)
    (source target : CAPWindowClass) :=
  fixedHSourceTargetChildSet depth source target

/--
The dependent sum over source colours is an exact disjoint decomposition of
the target-coloured child fibre.

Disjointness is structural: the source colour is a `Sigma` tag, and the
inverse recovers that tag uniquely from `edgeSource`.
-/
def fixedHDisjointSourceChildrenEquivTargetChildren
    (depth : ℕ)
    (target : CAPWindowClass) :
    (Σ source : CAPWindowClass,
      FixedHSourceTargetChild depth source target) ≃
        FixedHTargetChild depth target where
  toFun tagged :=
    tagged.2.1
  invFun child :=
    ⟨edgeSource
        (fixedHOccurrenceChildEdge child.1),
      ⟨child, rfl⟩⟩
  left_inv tagged := by
    rcases tagged with ⟨source, child, sourceAgreement⟩
    cases sourceAgreement
    rfl
  right_inv child :=
    rfl

/--
Exact twenty-four-colour occurrence substitution for the fixed-H tower.

For every target colour, its depth-`n+1` occurrences are equivalent to the
disjoint dependent sum over all twenty-four source colours of the legal
source-table children from that source to the target.
-/
def fixedHDisjointSourceChildrenEquivTargetOccurrences
    (depth : ℕ)
    (target : CAPWindowClass) :
    (Σ source : CAPWindowClass,
      FixedHSourceTargetChild depth source target) ≃
        FixedHColourOccurrence (depth + 1) target :=
  (fixedHDisjointSourceChildrenEquivTargetChildren
      depth target).trans
    (fixedHTargetChildEquivTargetOccurrence
      depth target)

end

end CAPOrientedOccurrenceSubstitution
end HatHull
end EEPRH
