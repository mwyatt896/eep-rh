import EEPRH.HatHull.CAPHierarchyTransversal

/-!
# The outward CAP supertile-ancestry transversal

`CAPHierarchyAddress` records a coarse-to-fine refinement path:

`current.child = next.parent`.

A pointed tile viewed inside successively larger supertiles has the opposite
typing convention.  If the current occurrence places the level-`n` tile
inside its level-`n+1` parent, then the next occurrence places that parent
inside level `n+2`; hence

`current.parent = next.child`.

This file keeps the two directions mathematically distinct.  It constructs
the compact outward-ancestry address space, its clopen finite cylinders, and
projectively compatible finite observations.  It does not construct a
physical tiling hull, prove border forcing or recognizability, or define an
`ℝ²` translation action.
-/

namespace EEPRH
namespace HatHull
namespace CAPAncestryTransversal

open CAPHierarchyTransversal

noncomputable section

/-! ## Infinite outward ancestry -/

/--
Outward ancestry legality: the parent selected at one level is the child
selected by the next, coarser occurrence.
-/
def InfiniteAncestryLegal
    (path : ℕ → CAPHierarchyLetter) : Prop :=
  ∀ index : ℕ,
    (path index).parentType =
      (path (index + 1)).childType

/-- Infinite legal outward supertile ancestries. -/
abbrev CAPAncestryAddress : Type :=
  {path : ℕ → CAPHierarchyLetter //
    InfiniteAncestryLegal path}

/-- One reverse adjacent-typing condition is a closed cylinder. -/
theorem isClosed_adjacentAncestryLegality
    (index : ℕ) :
    IsClosed
      {path : ℕ → CAPHierarchyLetter |
        (path index).parentType =
          (path (index + 1)).childType} := by
  let legalPairs :
      Set (CAPHierarchyLetter × CAPHierarchyLetter) :=
    {pair |
      pair.1.parentType = pair.2.childType}
  let adjacentPair :
      (ℕ → CAPHierarchyLetter) →
        CAPHierarchyLetter × CAPHierarchyLetter :=
    fun path => (path index, path (index + 1))
  have hadjacent : Continuous adjacentPair :=
    (continuous_apply index).prodMk
      (continuous_apply (index + 1))
  change IsClosed (adjacentPair ⁻¹' legalPairs)
  exact
    (isClosed_discrete legalPairs).preimage
      hadjacent

/-- Outward ancestry legality is closed in the finite-alphabet product. -/
theorem isClosed_infiniteAncestryLegal :
    IsClosed
      {path : ℕ → CAPHierarchyLetter |
        InfiniteAncestryLegal path} := by
  rw [show
    {path : ℕ → CAPHierarchyLetter |
      InfiniteAncestryLegal path} =
      ⋂ index : ℕ,
        {path : ℕ → CAPHierarchyLetter |
          (path index).parentType =
            (path (index + 1)).childType} by
      ext path
      simp [InfiniteAncestryLegal]]
  exact
    isClosed_iInter
      isClosed_adjacentAncestryLegality

instance capAncestryAddressTopologicalSpace :
    TopologicalSpace CAPAncestryAddress :=
  inferInstance

/-- The outward ancestry transversal is compact. -/
instance capAncestryAddressCompactSpace :
    CompactSpace CAPAncestryAddress :=
  isClosed_infiniteAncestryLegal.isClosedEmbedding_subtypeVal.compactSpace

instance capAncestryAddressT2Space :
    T2Space CAPAncestryAddress :=
  inferInstance

/-- The stationary H occurrence is legal in either hierarchy direction. -/
def stationaryHAncestry : CAPAncestryAddress :=
  ⟨fun _ => ⟨stationaryHStep⟩, by
    intro index
    rfl⟩

instance capAncestryAddressNonempty :
    Nonempty CAPAncestryAddress :=
  ⟨stationaryHAncestry⟩

/-! ## Finite observations -/

/-- A finite outward-ancestry word has the same reverse adjacent typing. -/
def AncestryPrefixLegal
    {depth : ℕ}
    (word : Fin depth → CAPHierarchyLetter) : Prop :=
  ∀ (index : ℕ),
    (hasNext : index + 1 < depth) →
      (word
        ⟨index,
          lt_trans (Nat.lt_succ_self index) hasNext⟩).parentType =
        (word
          ⟨index + 1, hasNext⟩).childType

/-- A finite legal outward ancestry. -/
abbrev CAPAncestryPrefix (depth : ℕ) : Type :=
  {word : Fin depth → CAPHierarchyLetter //
    AncestryPrefixLegal word}

/-- Observe the first `depth` outward ancestry letters. -/
def observeAncestryWord
    (depth : ℕ)
    (address : CAPAncestryAddress) :
    Fin depth → CAPHierarchyLetter :=
  fun index => address.1 index.1

/-- Every finite observation of an infinite ancestry is legal. -/
theorem observeAncestryWord_legal
    (depth : ℕ)
    (address : CAPAncestryAddress) :
    AncestryPrefixLegal
      (observeAncestryWord depth address) := by
  intro index hasNext
  exact address.2 index

/-- Finite observations land in the finite ancestry type. -/
def observeAncestryPrefix
    (depth : ℕ)
    (address : CAPAncestryAddress) :
    CAPAncestryPrefix depth :=
  ⟨observeAncestryWord depth address,
    observeAncestryWord_legal depth address⟩

theorem continuous_observeAncestryWord
    (depth : ℕ) :
    Continuous
      (observeAncestryWord depth) := by
  apply continuous_pi
  intro index
  exact
    (continuous_apply index.1).comp
      continuous_subtype_val

/-- The cylinder determined by a finite outward ancestry word. -/
def ancestryCylinder
    (depth : ℕ)
    (word : Fin depth → CAPHierarchyLetter) :
    Set CAPAncestryAddress :=
  {address |
    observeAncestryWord depth address = word}

/-- Every finite outward-ancestry cylinder is clopen. -/
theorem isClopen_ancestryCylinder
    (depth : ℕ)
    (word : Fin depth → CAPHierarchyLetter) :
    IsClopen (ancestryCylinder depth word) := by
  change
    IsClopen
      ((observeAncestryWord depth) ⁻¹'
        ({word} :
          Set (Fin depth → CAPHierarchyLetter)))
  exact
    (isClopen_discrete
      ({word} :
        Set (Fin depth → CAPHierarchyLetter))).preimage
      (continuous_observeAncestryWord depth)

/-- Restrict a finite ancestry to a shorter prefix. -/
def ancestryPrefixProject
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (ancestry : CAPAncestryPrefix outer) :
    CAPAncestryPrefix inner :=
  ⟨fun index =>
      ancestry.1
        ⟨index.1, lt_of_lt_of_le index.2 hio⟩,
    by
      intro index hasNext
      exact
        ancestry.2
          index
          (lt_of_lt_of_le hasNext hio)⟩

/-- Finite observations commute with restriction. -/
theorem observeAncestryPrefix_projective
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (address : CAPAncestryAddress) :
    ancestryPrefixProject hio
        (observeAncestryPrefix outer address) =
      observeAncestryPrefix inner address := by
  apply Subtype.ext
  funext index
  rfl

/-! ## Direction audit -/

/--
The refinement and ancestry predicates are deliberately opposite; this
theorem exposes both equations rather than silently identifying them.
-/
theorem hierarchy_and_ancestry_typing
    (refinement : CAPHierarchyAddress)
    (ancestry : CAPAncestryAddress)
    (index : ℕ) :
    ((refinement.1 index).childType =
        (refinement.1 (index + 1)).parentType) ∧
      ((ancestry.1 index).parentType =
        (ancestry.1 (index + 1)).childType) :=
  ⟨refinement.2 index, ancestry.2 index⟩

end

end CAPAncestryTransversal
end HatHull
end EEPRH
