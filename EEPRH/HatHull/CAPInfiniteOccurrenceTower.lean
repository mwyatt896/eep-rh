import EEPRH.HatHull.CAPInfinitePointPatch

/-!
# The genuinely infinite fixed-H CAP occurrence tower

`CAPInfinitePointPatch` constructs an increasing union of geometric support
sets.  Support sets intentionally forget multiplicity: two source
occurrences that land on the same pointed control-point record become one
element of a `Finset`.

This file keeps the dependent occurrence addresses themselves.  The
source-authenticated fixed `H⁰` child gives an embedding

`CAPChildPath H n ↪ CAPChildPath H (n+1)`.

An explicitly different first child lies outside its range at every depth.
Consequently the occurrence cardinalities grow strictly and are unbounded.
This proves that the nested fixed-H tower is genuinely infinite before any
control points are identified.

No conclusion is drawn about polygonal coverage, nonoverlap, local
finiteness, border forcing, recognizability, or the physical Hat hull.
-/

namespace EEPRH
namespace HatHull
namespace CAPInfiniteOccurrenceTower

open MetaTile
open CAPPointedPatchTower
open CAPInfinitePointPatch

noncomputable section

/-! ## Fixed-root occurrence layers -/

/-- Occurrences in the depth-`n` fixed-H patch, with multiplicity retained. -/
abbrev FixedHOccurrence (depth : ℕ) :=
  CAPChildPath H depth

/--
The occurrence-level inclusion supplied by the source-authenticated fixed
`H⁰` first child.

This is the same first-child embedding used by the pointed-patch recurrence;
`referenceH_refine_fixed` makes its domain literally the preceding fixed-H
layer.
-/
def fixedHOccurrenceEmbedding (depth : ℕ) :
    FixedHOccurrence depth ↪
      FixedHOccurrence (depth + 1) where
  toFun path :=
    prependChild fixedHChildSlot path
  inj' :=
    prependChild_injective fixedHChildSlot

/-- The fixed-child occurrence embedding is injective. -/
theorem fixedHOccurrenceEmbedding_injective
    (depth : ℕ) :
    Function.Injective (fixedHOccurrenceEmbedding depth) :=
  (fixedHOccurrenceEmbedding depth).injective

/--
Occurrence inclusion commutes exactly with placement in the fixed-H pointed
patch.  Distinct addresses remain distinct even if the resulting pointed
records happen to coincide.
-/
theorem pointedPatch_fixedHOccurrenceEmbedding
    (depth : ℕ)
    (path : FixedHOccurrence depth) :
    pointedPatch (referencePointedTile H)
        (depth + 1)
        (fixedHOccurrenceEmbedding depth path) =
      pointedPatch (referencePointedTile H)
        depth path := by
  calc
    pointedPatch (referencePointedTile H)
        (depth + 1)
        (fixedHOccurrenceEmbedding depth path) =
      pointedPatch (referencePointedTile H)
        (depth + 1)
        (firstChildEmbedding
          (referencePointedTile H)
          fixedHChildSlot path) := by
            rfl
    _ =
      pointedPatch
        ((referencePointedTile H).refine
          fixedHChildSlot)
        depth path :=
      pointedPatch_firstChildEmbedding
        (referencePointedTile H)
        (depth := depth)
        fixedHChildSlot path
    _ =
      pointedPatch (referencePointedTile H)
        depth path := by
      rfl

/-! ## A new occurrence at every level -/

/-- A second source-authenticated `H⁰` child, distinct from the fixed slot. -/
def alternativeHChildSlot : ChildSlot H :=
  ⟨0, by decide⟩

@[simp] theorem alternativeHChildSlot_type :
    childType H alternativeHChildSlot = H := by
  decide

theorem alternativeHChildSlot_ne_fixed :
    alternativeHChildSlot ≠ fixedHChildSlot := by
  decide

/-- The all-fixed dependent path of a prescribed depth. -/
def fixedHPath : (depth : ℕ) → FixedHOccurrence depth
  | 0 => PUnit.unit
  | depth + 1 =>
      ⟨fixedHChildSlot, fixedHPath depth⟩

/--
At level `n+1`, take the alternative `H⁰` child first and then remain on the
fixed branch.
-/
def alternativeHPath (depth : ℕ) :
    FixedHOccurrence (depth + 1) :=
  ⟨alternativeHChildSlot, fixedHPath depth⟩

/-- The alternative-first path is not inherited from the preceding layer. -/
theorem alternativeHPath_not_mem_range
    (depth : ℕ) :
    alternativeHPath depth ∉
      Set.range (fixedHOccurrenceEmbedding depth) := by
  rintro ⟨path, equality⟩
  have firstAgreement :=
    congrArg Sigma.fst equality
  change
    fixedHChildSlot = alternativeHChildSlot
      at firstAgreement
  exact
    alternativeHChildSlot_ne_fixed
      firstAgreement.symm

/-! ## Strict and unbounded occurrence growth -/

/-- Every fixed-H occurrence layer has strictly fewer addresses than the next. -/
theorem fixedHOccurrence_card_strict
    (depth : ℕ) :
    Fintype.card (FixedHOccurrence depth) <
      Fintype.card (FixedHOccurrence (depth + 1)) := by
  exact
    Fintype.card_lt_of_injective_of_notMem
      (fixedHOccurrenceEmbedding depth)
      (fixedHOccurrenceEmbedding depth).injective
      (alternativeHPath_not_mem_range depth)

/-- The depth-`n` layer contains at least `n+1` distinct occurrences. -/
theorem depth_succ_le_fixedHOccurrence_card :
    ∀ depth : ℕ,
      depth + 1 ≤
        Fintype.card (FixedHOccurrence depth) := by
  intro depth
  induction depth with
  | zero =>
      simp [FixedHOccurrence, CAPChildPath]
  | succ depth inductionHypothesis =>
      have strict :=
        fixedHOccurrence_card_strict depth
      omega

/-- Fixed-H occurrence cardinalities are unbounded. -/
theorem fixedHOccurrence_card_unbounded
    (bound : ℕ) :
    ∃ depth : ℕ,
      bound <
        Fintype.card (FixedHOccurrence depth) := by
  refine ⟨bound, ?_⟩
  have :=
    depth_succ_le_fixedHOccurrence_card bound
  omega

/--
There is no finite uniform cardinal bound on all occurrence layers of the
fixed-H nested tower.
-/
theorem no_uniform_fixedHOccurrence_card_bound :
    ¬ ∃ bound : ℕ, ∀ depth : ℕ,
        Fintype.card (FixedHOccurrence depth) ≤ bound := by
  rintro ⟨bound, bounded⟩
  rcases fixedHOccurrence_card_unbounded bound with
    ⟨depth, exceeds⟩
  exact (Nat.not_lt_of_ge (bounded depth)) exceeds

end

end CAPInfiniteOccurrenceTower
end HatHull
end EEPRH
