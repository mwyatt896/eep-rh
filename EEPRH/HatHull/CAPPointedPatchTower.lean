import EEPRH.HatHull.CAPHierarchyDigits

/-!
# Finite pointed CAP control-point patches

The source CAP substitution has twenty-two typed child occurrences across
the four metatile types.  `CAPSourceDisplacementTable` records the exact
relative orientation and integral `ℤ[ξ,φ]` displacement of every one of
those occurrences.

This file recursively expands that table.  A depth-`n` occurrence is indexed
by its complete dependent child path, rather than merely by its control
point.  This distinction matters: several legitimate tile occurrences can
share one control point, so a bare `Finset CAPCoeff` is not an adequate
primary representation of a patch.

The resulting tower proves:

* the depth-zero and successor placement equations;
* exact terminal metatile and sixfold-orientation bookkeeping;
* finiteness of every occurrence layer and its geometric support;
* exact decomposition of a successor patch into its first-child patches;
* occurrence-level refinement by appending one terminal child slot.

No claim is made here that these finite control-point patches cover the
plane, have nonoverlapping polygonal interiors, force their borders, or
construct the physical Hat hull.  Those statements require polygon-support
and recognizability theorems beyond the source displacement table.
-/

namespace EEPRH
namespace HatHull
namespace CAPPointedPatchTower

open MetaTile
open CAPReturnFourierModule
open CAPSourceDisplacementTable
open CAPHierarchyDigits

noncomputable section

/-! ## Dependent occurrence addresses -/

/--
A depth-`n` descendant occurrence of a metatile `parent`.

The type of every later slot depends on the child selected at the preceding
slot.  Consequently an inhabitant is already a proof that its sequence of
metatile types follows the published `H/T/P/F` substitution inventory.
-/
def CAPChildPath : (parent : MetaTile) → ℕ → Type
  | _, 0 => PUnit
  | parent, depth + 1 =>
      Σ slot : ChildSlot parent,
        CAPChildPath (childType parent slot) depth

/-- Every finite descendant layer has finitely many occurrence addresses. -/
instance capChildPathFintype
    (parent : MetaTile) :
    ∀ depth, Fintype (CAPChildPath parent depth)
  | 0 => by
      change Fintype PUnit
      infer_instance
  | depth + 1 => by
      change
        Fintype
          (Σ slot : ChildSlot parent,
            CAPChildPath (childType parent slot) depth)
      letI (slot : ChildSlot parent) :
          Fintype
            (CAPChildPath (childType parent slot) depth) :=
        capChildPathFintype (childType parent slot) depth
      infer_instance

/-- Metatile type at the terminal end of a dependent occurrence address. -/
def terminalChildType :
    {parent : MetaTile} →
      {depth : ℕ} →
        CAPChildPath parent depth → MetaTile
  | parent, 0, _ => parent
  | _, _ + 1, path =>
      terminalChildType path.2

/-- Prefix a descendant path by one selected first-generation child. -/
def prependChild
    {parent : MetaTile}
    {depth : ℕ}
    (slot : ChildSlot parent)
    (tail :
      CAPChildPath (childType parent slot) depth) :
    CAPChildPath parent (depth + 1) :=
  ⟨slot, tail⟩

/-- Prefixing by a fixed child slot preserves occurrence identity. -/
theorem prependChild_injective
    {parent : MetaTile}
    {depth : ℕ}
    (slot : ChildSlot parent) :
    Function.Injective
      (prependChild (depth := depth) slot) := by
  intro left right equality
  cases equality
  rfl

/--
Append one child slot at the terminal end of an occurrence path.

This is the occurrence-level refinement operation from depth `n` to depth
`n+1`: every old occurrence is replaced by precisely the declared children
of its terminal metatile type.
-/
def appendTerminalChild :
    {parent : MetaTile} →
      {depth : ℕ} →
        (path : CAPChildPath parent depth) →
          ChildSlot (terminalChildType path) →
            CAPChildPath parent (depth + 1)
  | _, 0, _, slot => ⟨slot, PUnit.unit⟩
  | _, _ + 1, path, slot =>
      ⟨path.1,
        appendTerminalChild path.2 slot⟩

/-- Forget the final child choice of a positive-depth occurrence path. -/
def truncateTerminalChild :
    {parent : MetaTile} →
      {depth : ℕ} →
        CAPChildPath parent (depth + 1) →
          CAPChildPath parent depth
  | _, 0, _ => PUnit.unit
  | _, _ + 1, path =>
      ⟨path.1, truncateTerminalChild path.2⟩

/-- The final child slot chosen by a positive-depth occurrence address. -/
def lastTerminalChild :
    {parent : MetaTile} →
      {depth : ℕ} →
        (path : CAPChildPath parent (depth + 1)) →
          ChildSlot
            (terminalChildType
              (truncateTerminalChild path))
  | _, 0, path => path.1
  | _, _ + 1, path =>
      lastTerminalChild path.2

/-- Appending a terminal child and then truncating returns the old occurrence. -/
theorem truncateTerminalChild_appendTerminalChild :
    ∀ {parent : MetaTile}
      {depth : ℕ}
      (path : CAPChildPath parent depth)
      (slot : ChildSlot (terminalChildType path)),
      truncateTerminalChild
          (appendTerminalChild path slot) =
        path := by
  intro parent depth
  induction depth generalizing parent with
  | zero =>
      intro path slot
      cases path
      rfl
  | succ depth inductionHypothesis =>
      intro path slot
      rcases path with ⟨first, tail⟩
      change
        (⟨first,
          truncateTerminalChild
            (appendTerminalChild tail slot)⟩ :
          CAPChildPath parent (depth + 1)) =
        ⟨first, tail⟩
      rw [inductionHypothesis tail slot]

/--
Terminal type after appending a child is exactly the type selected by that
child slot.
-/
theorem terminalChildType_appendTerminalChild :
    ∀ {parent : MetaTile}
      {depth : ℕ}
      (path : CAPChildPath parent depth)
      (slot : ChildSlot (terminalChildType path)),
      terminalChildType
          (appendTerminalChild path slot) =
        childType (terminalChildType path) slot := by
  intro parent depth
  induction depth generalizing parent with
  | zero =>
      intro path slot
      cases path
      rfl
  | succ depth inductionHypothesis =>
      intro path slot
      exact inductionHypothesis path.2 slot

/--
Every positive-depth occurrence is recovered from its unique coarse prefix
and its final declared child slot.
-/
theorem appendTerminalChild_truncateTerminalChild :
    ∀ {parent : MetaTile}
      {depth : ℕ}
      (path : CAPChildPath parent (depth + 1)),
      appendTerminalChild
          (truncateTerminalChild path)
          (lastTerminalChild path) =
        path := by
  intro parent depth
  induction depth generalizing parent with
  | zero =>
      intro path
      rfl
  | succ depth inductionHypothesis =>
      intro path
      rcases path with ⟨first, tail⟩
      change
        (⟨first,
          appendTerminalChild
            (truncateTerminalChild tail)
            (lastTerminalChild tail)⟩ :
          CAPChildPath parent (depth + 2)) =
        ⟨first, tail⟩
      rw [inductionHypothesis tail]

/-! ## Crosswalk to the existing hierarchy-prefix ledger -/

/--
Read a dependent child path as the corresponding coarse-to-fine hierarchy
prefix.
-/
def childPathHierarchyPrefix :
    {parent : MetaTile} →
      {depth : ℕ} →
        CAPChildPath parent depth →
          HierarchyPrefix depth
  | _, 0, _ => Fin.elim0
  | parent, _ + 1, path =>
      Fin.cons
        (⟨parent, path.1⟩ : HierarchyStep)
        (childPathHierarchyPrefix path.2)

/--
Every dependent child path gives a legal prefix in the independently defined
source-visible hierarchy system.
-/
theorem childPathHierarchyPrefix_legal :
    ∀ {parent : MetaTile}
      {depth : ℕ}
      (path : CAPChildPath parent depth),
      PrefixLegal (childPathHierarchyPrefix path) := by
  intro parent depth
  induction depth generalizing parent with
  | zero =>
      intro path index
      exact Fin.elim0 index
  | succ depth inductionHypothesis =>
      intro path index
      rcases path with ⟨slot, tail⟩
      refine Fin.cases ?_ (fun inner => ?_) index
      · intro hasNext
        cases depth with
        | zero =>
            omega
        | succ depth =>
            rfl
      · intro hasNext
        have tailHasNext :
            inner.1 + 1 < depth := by
          simpa using hasNext
        let tailNext : Fin depth :=
          ⟨inner.1 + 1, tailHasNext⟩
        have nextIndex :
            (⟨inner.succ.1 + 1, hasNext⟩ :
              Fin (depth + 1)) =
              tailNext.succ := by
          apply Fin.ext
          simp [tailNext]
        have nextStep :
            childPathHierarchyPrefix
                (parent := parent)
                (depth := depth + 1)
                ⟨slot, tail⟩
                ⟨inner.succ.1 + 1, hasNext⟩ =
              childPathHierarchyPrefix tail tailNext := by
          rw [nextIndex]
          simp [childPathHierarchyPrefix]
        change
          (childPathHierarchyPrefix tail inner).child =
            (childPathHierarchyPrefix
              (parent := parent)
              (depth := depth + 1)
              ⟨slot, tail⟩
              ⟨inner.succ.1 + 1, hasNext⟩).parent
        rw [nextStep]
        simpa [tailNext] using
          inductionHypothesis tail inner tailHasNext

/-- The hierarchy-system legal patch represented by one dependent path. -/
def childPathLegalPatch
    {parent : MetaTile}
    {depth : ℕ}
    (path : CAPChildPath parent depth) :
    hierarchySystem.LegalPatch depth :=
  ⟨childPathHierarchyPrefix path,
    childPathHierarchyPrefix_legal path⟩

/-- The final hierarchy step selects the same terminal type as the path. -/
theorem childPathHierarchyPrefix_last_child :
    ∀ {parent : MetaTile}
      {depth : ℕ}
      (path : CAPChildPath parent (depth + 1)),
      (childPathHierarchyPrefix path
        (Fin.last depth)).child =
        terminalChildType path := by
  intro parent depth
  induction depth generalizing parent with
  | zero =>
      intro path
      rfl
  | succ depth inductionHypothesis =>
      intro path
      rcases path with ⟨slot, tail⟩
      change
        (childPathHierarchyPrefix tail
          (Fin.last depth)).child =
          terminalChildType tail
      simpa [childPathHierarchyPrefix] using
        inductionHypothesis tail

/-- `terminalParent` agrees exactly with the terminal type of a nonempty path. -/
theorem childPathHierarchyPrefix_terminalParent
    {parent : MetaTile}
    {depth : ℕ}
    (path : CAPChildPath parent (depth + 1)) :
    terminalParent (childPathHierarchyPrefix path) =
      terminalChildType path := by
  exact childPathHierarchyPrefix_last_child path

/--
Dropping the terminal child from a path agrees exactly with restricting its
hierarchy prefix by one level.
-/
theorem childPathHierarchyPrefix_truncateTerminalChild :
    ∀ {parent : MetaTile}
      {depth : ℕ}
      (path : CAPChildPath parent (depth + 1)),
      restrictPrefix (Nat.le_succ depth)
          (childPathHierarchyPrefix path) =
        childPathHierarchyPrefix
          (truncateTerminalChild path) := by
  intro parent depth
  induction depth generalizing parent with
  | zero =>
      intro path
      funext index
      exact Fin.elim0 index
  | succ depth inductionHypothesis =>
      intro path
      rcases path with ⟨slot, tail⟩
      funext index
      refine Fin.cases ?_ (fun inner => ?_) index
      · rfl
      · change
          (restrictPrefix (Nat.le_succ depth)
            (childPathHierarchyPrefix tail)) inner =
            childPathHierarchyPrefix
              (truncateTerminalChild tail) inner
        exact
          congrFun
            (inductionHypothesis tail) inner

/-- The legal-prefix projection is the dependent path truncation. -/
theorem prefixInit_childPathLegalPatch
    {parent : MetaTile}
    {depth : ℕ}
    (path : CAPChildPath parent (depth + 1)) :
    prefixInit (childPathLegalPatch path) =
      childPathLegalPatch
        (truncateTerminalChild path) := by
  apply Subtype.ext
  exact
    childPathHierarchyPrefix_truncateTerminalChild
      path

/-- The final hierarchy letter is the final dependent child choice. -/
theorem prefixLastLetter_childPathLegalPatch :
    ∀ {parent : MetaTile}
      {depth : ℕ}
      (path : CAPChildPath parent (depth + 1)),
      prefixLastLetter (childPathLegalPatch path) =
        ⟨⟨terminalChildType
              (truncateTerminalChild path),
            lastTerminalChild path⟩⟩ := by
  intro parent depth
  induction depth generalizing parent with
  | zero =>
      intro path
      rfl
  | succ depth inductionHypothesis =>
      intro path
      rcases path with ⟨slot, tail⟩
      change
        prefixLastLetter
            (childPathLegalPatch tail) =
          ⟨⟨terminalChildType
                (truncateTerminalChild tail),
              lastTerminalChild tail⟩⟩
      exact inductionHypothesis tail

/--
The independent hierarchy ledger obeys the same terminal-child recurrence on
the converted dependent path.
-/
theorem compatibleHierarchyState_childPath_succ
    {parent : MetaTile}
    {depth : ℕ}
    (path : CAPChildPath parent (depth + 1)) :
    compatibleHierarchyState
        (childPathLegalPatch path) =
      (compatibleHierarchyState
        (childPathLegalPatch
          (truncateTerminalChild path))).appendLetter
            ⟨⟨terminalChildType
                  (truncateTerminalChild path),
                lastTerminalChild path⟩⟩ := by
  rw [compatibleHierarchyState_succ]
  rw [prefixInit_childPathLegalPatch]
  rw [prefixLastLetter_childPathLegalPatch]

/-! ## Exact pointed tile placements -/

/--
One typed, oriented CAP control-point occurrence.

`controlPoint` is an exact integral coefficient in `ℤ[ξ,φ]`.  It is the
primary arithmetic coordinate; no floating-point geometry occurs in the
recurrence.
-/
structure CAPPointedTile where
  kind : MetaTile
  orientation : Fin 6
  controlPoint : CAPCoeff
  deriving DecidableEq

/-- A reference-oriented parent metatile with control point at the origin. -/
def referencePointedTile
    (parent : MetaTile) : CAPPointedTile :=
  { kind := parent
    orientation := 0
    controlPoint := 0 }

/--
One exact source-table refinement step.

The old control point is inflated by `η=φ²`.  The source displacement digit
is rotated by the absolute orientation of the parent and then added.  This is
the same integral recurrence used by `CAPHierarchyDigits`.
-/
def CAPPointedTile.refine
    (parent : CAPPointedTile)
    (slot : ChildSlot parent.kind) :
    CAPPointedTile :=
  { kind := childType parent.kind slot
    orientation :=
      addOrientation parent.orientation
        (sourceChildOrientation parent.kind slot)
    controlPoint :=
      capInflate parent.controlPoint +
        capXi ^ parent.orientation.1 *
          sourceChildDisplacementCoefficient
            parent.kind slot }

@[simp] theorem refine_kind
    (parent : CAPPointedTile)
    (slot : ChildSlot parent.kind) :
    (parent.refine slot).kind =
      childType parent.kind slot :=
  rfl

@[simp] theorem refine_orientation
    (parent : CAPPointedTile)
    (slot : ChildSlot parent.kind) :
    (parent.refine slot).orientation =
      addOrientation parent.orientation
        (sourceChildOrientation parent.kind slot) :=
  rfl

@[simp] theorem refine_controlPoint
    (parent : CAPPointedTile)
    (slot : ChildSlot parent.kind) :
    (parent.refine slot).controlPoint =
      capInflate parent.controlPoint +
        capXi ^ parent.orientation.1 *
          sourceChildDisplacementCoefficient
            parent.kind slot :=
  rfl

/-- Follow a complete dependent address from an arbitrary pointed root. -/
def descendantTile :
    (root : CAPPointedTile) →
      (depth : ℕ) →
        CAPChildPath root.kind depth →
          CAPPointedTile
  | root, 0, _ => root
  | root, depth + 1, path =>
      descendantTile
        (root.refine path.1) depth path.2

@[simp] theorem descendantTile_zero
    (root : CAPPointedTile)
    (path : CAPChildPath root.kind 0) :
    descendantTile root 0 path = root :=
  rfl

@[simp] theorem descendantTile_succ
    (root : CAPPointedTile)
    {depth : ℕ}
    (slot : ChildSlot root.kind)
    (tail :
      CAPChildPath (childType root.kind slot) depth) :
    descendantTile root (depth + 1)
        (prependChild slot tail) =
      descendantTile (root.refine slot) depth tail :=
  rfl

/-- The recursive placement always has the terminal type declared by its path. -/
theorem descendantTile_kind :
    ∀ (root : CAPPointedTile)
      (depth : ℕ)
      (path : CAPChildPath root.kind depth),
      (descendantTile root depth path).kind =
        terminalChildType path := by
  intro root depth
  induction depth generalizing root with
  | zero =>
      intro path
      rfl
  | succ depth inductionHypothesis =>
      intro path
      exact
        inductionHypothesis
          (root.refine path.1) path.2

/--
Absolute sixfold orientation obtained by scanning the same dependent path.
-/
def terminalOrientation :
    {parent : MetaTile} →
      {depth : ℕ} →
        Fin 6 →
          CAPChildPath parent depth → Fin 6
  | _, 0, orientation, _ => orientation
  | parent, _ + 1, orientation, path =>
      terminalOrientation
        (addOrientation orientation
          (sourceChildOrientation parent path.1))
        path.2

/-- Recursive pointed placement agrees with the independent orientation scan. -/
theorem descendantTile_orientation :
    ∀ (root : CAPPointedTile)
      (depth : ℕ)
      (path : CAPChildPath root.kind depth),
      (descendantTile root depth path).orientation =
        terminalOrientation root.orientation path := by
  intro root depth
  induction depth generalizing root with
  | zero =>
      intro path
      rfl
  | succ depth inductionHypothesis =>
      intro path
      exact
        inductionHypothesis
          (root.refine path.1) path.2

/--
Occurrence refinement commutes exactly with geometric placement.

Refining the entire depth-`n` patch and selecting `slot` below occurrence
`path` gives the same pointed tile as first placing `path` and then applying
one source-table refinement step.
-/
theorem descendantTile_appendTerminalChild :
    ∀ (root : CAPPointedTile)
      (depth : ℕ)
      (path : CAPChildPath root.kind depth)
      (slot : ChildSlot (terminalChildType path)),
      descendantTile root (depth + 1)
          (appendTerminalChild path slot) =
        (descendantTile root depth path).refine
          (by
            rw [descendantTile_kind root depth path]
            exact slot) := by
  intro root depth
  induction depth generalizing root with
  | zero =>
      intro path slot
      cases path
      rfl
  | succ depth inductionHypothesis =>
      intro path slot
      exact
        inductionHypothesis
          (root.refine path.1) path.2 slot

/-- Forget the metatile type while retaining the hierarchy ledger fields. -/
def pointedTileHierarchyState
    (tile : CAPPointedTile) :
    FiniteHierarchyState :=
  { orientation := tile.orientation
    displacement := tile.controlPoint }

/-- One pointed refinement is exactly one hierarchy-ledger append. -/
theorem pointedTileHierarchyState_refine
    (tile : CAPPointedTile)
    (slot : ChildSlot tile.kind) :
    pointedTileHierarchyState (tile.refine slot) =
      (pointedTileHierarchyState tile).appendLetter
        ⟨⟨tile.kind, slot⟩⟩ :=
  rfl

/-- The same recurrence after transporting a typed slot along kind equality. -/
theorem pointedTileHierarchyState_refine_of_kind
    (tile : CAPPointedTile)
    {kind : MetaTile}
    (kindAgreement : tile.kind = kind)
    (slot : ChildSlot kind) :
    pointedTileHierarchyState
        (tile.refine (kindAgreement.symm ▸ slot)) =
      (pointedTileHierarchyState tile).appendLetter
        ⟨⟨kind, slot⟩⟩ := by
  cases kindAgreement
  rfl

/-- Rewriting a typed child slot is the usual equality transport. -/
theorem childSlot_rewrite_eq_transport
    {left right : MetaTile}
    (agreement : left = right)
    (slot : ChildSlot right) :
    (by
      rw [agreement]
      exact slot : ChildSlot left) =
        agreement.symm ▸ slot := by
  cases agreement
  rfl

/--
Appending a terminal occurrence child has exactly the independent
hierarchy-ledger state recurrence.
-/
theorem pointedTileHierarchyState_appendTerminalChild
    (root : CAPPointedTile)
    {depth : ℕ}
    (path : CAPChildPath root.kind depth)
    (slot : ChildSlot (terminalChildType path)) :
    pointedTileHierarchyState
        (descendantTile root (depth + 1)
          (appendTerminalChild path slot)) =
      (pointedTileHierarchyState
        (descendantTile root depth path)).appendLetter
          ⟨⟨terminalChildType path, slot⟩⟩ := by
  rw [descendantTile_appendTerminalChild]
  convert
    pointedTileHierarchyState_refine_of_kind
      (descendantTile root depth path)
      (descendantTile_kind root depth path) slot using 1
  congr 3
  exact
    childSlot_rewrite_eq_transport
      (descendantTile_kind root depth path) slot

/--
Main finite-path cross-authentication theorem.

Starting a pointed CAP patch from the reference parent and following a
dependent child path gives exactly the same orientation/displacement state
as converting that path to a legal hierarchy prefix and running the
independently defined `CAPHierarchyDigits` ledger.
-/
theorem referenceDescendant_hierarchyState :
    ∀ (parent : MetaTile)
      (depth : ℕ)
      (path : CAPChildPath parent depth),
      pointedTileHierarchyState
          (descendantTile
            (referencePointedTile parent) depth path) =
        compatibleHierarchyState
          (childPathLegalPatch path) := by
  intro parent depth
  induction depth with
  | zero =>
      intro path
      rfl
  | succ depth inductionHypothesis =>
      intro path
      let coarse :=
        truncateTerminalChild path
      let slot :=
        lastTerminalChild path
      have reconstruction :
          appendTerminalChild coarse slot = path := by
        exact
          appendTerminalChild_truncateTerminalChild
            path
      calc
        pointedTileHierarchyState
            (descendantTile
              (referencePointedTile parent)
              (depth + 1) path) =
            pointedTileHierarchyState
              (descendantTile
                (referencePointedTile parent)
                (depth + 1)
                (appendTerminalChild coarse slot)) := by
          simpa [referencePointedTile] using
            congrArg
              (fun address :
                  CAPChildPath parent (depth + 1) =>
                pointedTileHierarchyState
                  (descendantTile
                    (referencePointedTile parent)
                    (depth + 1) address))
              reconstruction.symm
        _ =
            (pointedTileHierarchyState
              (descendantTile
                (referencePointedTile parent)
                depth coarse)).appendLetter
                  ⟨⟨terminalChildType coarse,
                    slot⟩⟩ :=
          pointedTileHierarchyState_appendTerminalChild
            (referencePointedTile parent) coarse slot
        _ =
            (compatibleHierarchyState
              (childPathLegalPatch coarse)).appendLetter
                ⟨⟨terminalChildType coarse,
                  slot⟩⟩ := by
          rw [inductionHypothesis coarse]
        _ =
            compatibleHierarchyState
              (childPathLegalPatch path) := by
          exact
            (compatibleHierarchyState_childPath_succ
              path).symm

/-- Reference-patch orientation is the hierarchy ledger orientation. -/
theorem referenceDescendant_orientation_eq
    (parent : MetaTile)
    (depth : ℕ)
    (path : CAPChildPath parent depth) :
    (descendantTile
        (referencePointedTile parent)
        depth path).orientation =
      cumulativeOrientation
        (childPathLegalPatch path) := by
  exact
    congrArg FiniteHierarchyState.orientation
      (referenceDescendant_hierarchyState
        parent depth path)

/--
Reference-patch integral control point is exactly the independently scanned
rerooted hierarchy displacement coefficient.
-/
theorem referenceDescendant_controlPoint_eq
    (parent : MetaTile)
    (depth : ℕ)
    (path : CAPChildPath parent depth) :
    (descendantTile
        (referencePointedTile parent)
        depth path).controlPoint =
      rerootedDisplacementCoefficient
        (childPathLegalPatch path) := by
  exact
    congrArg FiniteHierarchyState.displacement
      (referenceDescendant_hierarchyState
        parent depth path)

/-! ## Finite occurrence patches and geometric support -/

/--
A finite CAP pointed patch is primarily the occurrence-indexed placement
function.  It retains distinct source occurrences even when their placed
control points coincide.
-/
abbrev CAPPointedPatch
    (root : CAPPointedTile)
    (depth : ℕ) :=
  CAPChildPath root.kind depth → CAPPointedTile

/-- The exact finite patch generated from an arbitrary pointed root. -/
def pointedPatch
    (root : CAPPointedTile)
    (depth : ℕ) :
    CAPPointedPatch root depth :=
  descendantTile root depth

/-- The reference-oriented depth-`n` patch of one metatile type. -/
def referencePatch
    (parent : MetaTile)
    (depth : ℕ) :
    CAPPointedPatch
      (referencePointedTile parent) depth :=
  pointedPatch (referencePointedTile parent) depth

/--
The list of all occurrences, with multiplicity retained through its address
enumeration.
-/
def patchOccurrences
    (root : CAPPointedTile)
    (depth : ℕ) :
    List CAPPointedTile :=
  (Fintype.elems :
      Finset (CAPChildPath root.kind depth)).toList.map
    (pointedPatch root depth)

/-- Every occurrence list has exactly the address-cardinality length. -/
theorem patchOccurrences_length
    (root : CAPPointedTile)
    (depth : ℕ) :
    (patchOccurrences root depth).length =
      Fintype.card
        (CAPChildPath root.kind depth) := by
  rw [patchOccurrences, List.length_map,
    Finset.length_toList]
  rfl

/--
Finite geometric support obtained by forgetting occurrence multiplicity.

This is intentionally secondary: coincident placed tiles collapse in this
`Finset`, while they remain distinct in `patchOccurrences`.
-/
def patchSupport
    (root : CAPPointedTile)
    (depth : ℕ) :
    Finset CAPPointedTile :=
  Finset.univ.image (pointedPatch root depth)

theorem mem_patchSupport_iff
    (root : CAPPointedTile)
    (depth : ℕ)
    (tile : CAPPointedTile) :
    tile ∈ patchSupport root depth ↔
      ∃ path : CAPChildPath root.kind depth,
        pointedPatch root depth path = tile := by
  classical
  simp [patchSupport]

/-! ## Exact successor decomposition -/

/--
Every first-child patch embeds occurrence-for-occurrence into the successor
patch of its parent.
-/
def firstChildEmbedding
    (root : CAPPointedTile)
    {depth : ℕ}
    (slot : ChildSlot root.kind) :
    CAPChildPath (root.refine slot).kind depth ↪
      CAPChildPath root.kind (depth + 1) where
  toFun tail := prependChild slot tail
  inj' := prependChild_injective slot

/-- The first-child embedding commutes exactly with pointed placement. -/
theorem pointedPatch_firstChildEmbedding
    (root : CAPPointedTile)
    {depth : ℕ}
    (slot : ChildSlot root.kind)
    (tail :
      CAPChildPath (root.refine slot).kind depth) :
    pointedPatch root (depth + 1)
        (firstChildEmbedding root slot tail) =
      pointedPatch (root.refine slot) depth tail :=
  rfl

/--
The support of each recursively expanded first child is contained in the
successor support of its parent.
-/
theorem child_patchSupport_subset_successor
    (root : CAPPointedTile)
    {depth : ℕ}
    (slot : ChildSlot root.kind) :
    patchSupport (root.refine slot) depth ⊆
      patchSupport root (depth + 1) := by
  intro tile membership
  rw [mem_patchSupport_iff] at membership ⊢
  rcases membership with ⟨tail, rfl⟩
  exact
    ⟨firstChildEmbedding root slot tail, rfl⟩

/-- A successor patch is exactly the union of its typed first-child patches. -/
theorem mem_patchSupport_succ_iff
    (root : CAPPointedTile)
    {depth : ℕ}
    (tile : CAPPointedTile) :
    tile ∈ patchSupport root (depth + 1) ↔
      ∃ slot : ChildSlot root.kind,
        tile ∈ patchSupport (root.refine slot) depth := by
  constructor
  · intro membership
    rcases
        (mem_patchSupport_iff
          root (depth + 1) tile).1 membership with
      ⟨path, rfl⟩
    exact
      ⟨path.1,
        (mem_patchSupport_iff
          (root.refine path.1) depth _).2
          ⟨path.2, rfl⟩⟩
  · rintro ⟨slot, membership⟩
    exact
      child_patchSupport_subset_successor
        root slot membership

/-! ## The literal twenty-two-entry first layer -/

/--
All source occurrences, now interpreted as pointed child tiles of their
reference-oriented parents.
-/
def allSourcePointedChildren :
    List CAPPointedTile :=
  (Fintype.elems :
      Finset CAPSourceOccurrence).toList.map
    (fun occurrence =>
      (referencePointedTile occurrence.1).refine
        occurrence.2)

/-- The interpreted first layer retains all twenty-two source occurrences. -/
theorem allSourcePointedChildren_length :
    allSourcePointedChildren.length = 22 := by
  rw [allSourcePointedChildren, List.length_map,
    Finset.length_toList]
  exact card_capSourceOccurrence

end

end CAPPointedPatchTower
end HatHull
end EEPRH
