import EEPRH.HatHull.CompleteArithmetic

/-!
# The intrinsic hierarchy topology of the completed Hat EEP

The completed Hat arithmetic already is an inverse limit of finite semantic
quotients.  Its native notion of closeness is therefore agreement through a
declared hierarchy depth.  This file develops that topology directly, without
introducing a real-valued metric or projecting the carrier into `ℂ`.

The main theorem is intrinsic: every sequence whose finite hierarchy
observations eventually stabilize determines one unique completed
hierarchy-series value.  The limit is assembled from stabilized finite
observations and projective compatibility.  Selecting one stabilization
index at every depth uses classical choice.
-/

namespace EEPRH
namespace HatHull

/-- Two completed EEP values agree through one finite semantic depth. -/
def HatCompleteEEP.SameAtDepth
    (depth : ℕ)
    (left right : HatCompleteEEP) : Prop :=
  left.semantic.value depth = right.semantic.value depth

namespace HatCompleteEEP

theorem sameAtDepth_refl
    (depth : ℕ)
    (value : HatCompleteEEP) :
    value.SameAtDepth depth value :=
  rfl

theorem sameAtDepth_symm
    {depth : ℕ}
    {left right : HatCompleteEEP}
    (h : left.SameAtDepth depth right) :
    right.SameAtDepth depth left :=
  h.symm

theorem sameAtDepth_trans
    {depth : ℕ}
    {left middle right : HatCompleteEEP}
    (hleft : left.SameAtDepth depth middle)
    (hright : middle.SameAtDepth depth right) :
    left.SameAtDepth depth right :=
  hleft.trans hright

/-- Agreement at an outer hierarchy depth implies agreement at every inner depth. -/
theorem SameAtDepth.mono
    {inner outer : ℕ}
    {left right : HatCompleteEEP}
    (h : left.SameAtDepth outer right)
    (hio : inner ≤ outer) :
    left.SameAtDepth inner right := by
  unfold SameAtDepth at h ⊢
  calc
    left.semantic.value inner =
        hierarchySeriesArithmetic.semanticProject hio
          (left.semantic.value outer) :=
      (left.semantic.projective hio).symm
    _ =
        hierarchySeriesArithmetic.semanticProject hio
          (right.semantic.value outer) := by
      rw [h]
    _ = right.semantic.value inner :=
      right.semantic.projective hio

/-- Agreement at every finite depth is equality in the completed quotient. -/
theorem eq_of_sameAtDepth_all
    {left right : HatCompleteEEP}
    (h : ∀ depth : ℕ, left.SameAtDepth depth right) :
    left = right := by
  apply semantic_injective
  apply ScaleIndexedEEPArithmetic.SemanticState.ext
  funext depth
  exact h depth

/-- Native Fold preserves finite hierarchy observations. -/
theorem SameAtDepth.fold
    {depth : ℕ}
    {left left' right right' : HatCompleteEEP}
    (hleft : left.SameAtDepth depth left')
    (hright : right.SameAtDepth depth right') :
    (left.fold right).SameAtDepth depth
      (left'.fold right') := by
  unfold SameAtDepth at hleft hright ⊢
  rw [semantic_fold, semantic_fold]
  change
    hierarchySeriesArithmetic.op depth
        (left.semantic.value depth)
        (right.semantic.value depth) =
      hierarchySeriesArithmetic.op depth
        (left'.semantic.value depth)
        (right'.semantic.value depth)
  rw [hleft, hright]

/--
A sequence is intrinsically Cauchy when every finite hierarchy observation
eventually stabilizes.
-/
def HierarchyCauchy
    (sequence : ℕ → HatCompleteEEP) : Prop :=
  ∀ depth : ℕ,
    ∃ cutoff : ℕ,
      ∀ left, cutoff ≤ left →
        ∀ right, cutoff ≤ right →
          (sequence left).SameAtDepth depth (sequence right)

/-- Native convergence means eventual agreement with the limit at every depth. -/
def HierarchyConvergesTo
    (sequence : ℕ → HatCompleteEEP)
    (limit : HatCompleteEEP) : Prop :=
  ∀ depth : ℕ,
    ∃ cutoff : ℕ,
      ∀ index, cutoff ≤ index →
        (sequence index).SameAtDepth depth limit

/-- Every convergent hierarchy sequence is intrinsically Cauchy. -/
theorem hierarchyCauchy_of_converges
    {sequence : ℕ → HatCompleteEEP}
    {limit : HatCompleteEEP}
    (h : HierarchyConvergesTo sequence limit) :
    HierarchyCauchy sequence := by
  intro depth
  obtain ⟨cutoff, hcutoff⟩ := h depth
  refine ⟨cutoff, ?_⟩
  intro left hleft right hright
  exact
    sameAtDepth_trans
      (hcutoff left hleft)
      (sameAtDepth_symm (hcutoff right hright))

/-- One stabilization index selected for each hierarchy depth. -/
noncomputable def cauchyIndex
    {sequence : ℕ → HatCompleteEEP}
    (h : HierarchyCauchy sequence)
    (depth : ℕ) : ℕ :=
  Classical.choose (h depth)

/-- All observations beyond the selected index agree at that depth. -/
theorem cauchyIndex_stable
    {sequence : ℕ → HatCompleteEEP}
    (h : HierarchyCauchy sequence)
    (depth left right : ℕ)
    (hleft : cauchyIndex h depth ≤ left)
    (hright : cauchyIndex h depth ≤ right) :
    (sequence left).SameAtDepth depth (sequence right) :=
  (Classical.choose_spec (h depth)) left hleft right hright

/-- The coherent semantic state assembled from stabilized finite observations. -/
noncomputable def cauchyLimitSemantic
    {sequence : ℕ → HatCompleteEEP}
    (h : HierarchyCauchy sequence) :
    hierarchySeriesArithmetic.SemanticState where
  value depth :=
    (sequence (cauchyIndex h depth)).semantic.value depth
  projective := by
    intro inner outer hio
    let common :=
      max (cauchyIndex h inner) (cauchyIndex h outer)
    have hcommonInner :
        cauchyIndex h inner ≤ common :=
      Nat.le_max_left _ _
    have hcommonOuter :
        cauchyIndex h outer ≤ common :=
      Nat.le_max_right _ _
    have houter :
        (sequence (cauchyIndex h outer)).SameAtDepth outer
          (sequence common) :=
      cauchyIndex_stable h outer
        (cauchyIndex h outer) common
        (le_refl _) hcommonOuter
    have houterInner :
        (sequence (cauchyIndex h outer)).SameAtDepth inner
          (sequence common) :=
      houter.mono hio
    have hinner :
        (sequence (cauchyIndex h inner)).SameAtDepth inner
          (sequence common) :=
      cauchyIndex_stable h inner
        (cauchyIndex h inner) common
        (le_refl _) hcommonInner
    calc
      hierarchySeriesArithmetic.semanticProject hio
          ((sequence (cauchyIndex h outer)).semantic.value outer) =
          (sequence (cauchyIndex h outer)).semantic.value inner :=
        (sequence (cauchyIndex h outer)).semantic.projective hio
      _ = (sequence common).semantic.value inner :=
        houterInner
      _ = (sequence (cauchyIndex h inner)).semantic.value inner :=
        hinner.symm

/-- The intrinsic completed limit of one hierarchy-Cauchy sequence. -/
noncomputable def cauchyLimit
    {sequence : ℕ → HatCompleteEEP}
    (h : HierarchyCauchy sequence) :
    HatCompleteEEP :=
  completeEEPEquivSemantic.symm (cauchyLimitSemantic h)

/-- A hierarchy-Cauchy sequence converges to its assembled completed limit. -/
theorem hierarchyConvergesTo_cauchyLimit
    {sequence : ℕ → HatCompleteEEP}
    (h : HierarchyCauchy sequence) :
    HierarchyConvergesTo sequence (cauchyLimit h) := by
  intro depth
  refine ⟨cauchyIndex h depth, ?_⟩
  intro index hindex
  unfold SameAtDepth
  have hsemantic :
      (cauchyLimit h).semantic = cauchyLimitSemantic h :=
    completeEEPEquivSemantic.apply_symm_apply
      (cauchyLimitSemantic h)
  rw [hsemantic]
  exact
    cauchyIndex_stable h depth index
      (cauchyIndex h depth) hindex (le_refl _)

/-- Intrinsic hierarchy limits are unique. -/
theorem hierarchyLimit_unique
    {sequence : ℕ → HatCompleteEEP}
    {left right : HatCompleteEEP}
    (hleft : HierarchyConvergesTo sequence left)
    (hright : HierarchyConvergesTo sequence right) :
    left = right := by
  apply eq_of_sameAtDepth_all
  intro depth
  obtain ⟨leftCutoff, hleftCutoff⟩ := hleft depth
  obtain ⟨rightCutoff, hrightCutoff⟩ := hright depth
  let common := max leftCutoff rightCutoff
  have hcommonLeft : leftCutoff ≤ common :=
    Nat.le_max_left _ _
  have hcommonRight : rightCutoff ≤ common :=
    Nat.le_max_right _ _
  exact
    sameAtDepth_trans
      (sameAtDepth_symm
        (hleftCutoff common hcommonLeft))
      (hrightCutoff common hcommonRight)

/-- Fold is sequentially continuous in the intrinsic hierarchy topology. -/
theorem hierarchyConvergesTo_fold
    {leftSequence rightSequence : ℕ → HatCompleteEEP}
    {leftLimit rightLimit : HatCompleteEEP}
    (hleft : HierarchyConvergesTo leftSequence leftLimit)
    (hright : HierarchyConvergesTo rightSequence rightLimit) :
    HierarchyConvergesTo
      (fun index => (leftSequence index).fold (rightSequence index))
      (leftLimit.fold rightLimit) := by
  intro depth
  obtain ⟨leftCutoff, hleftCutoff⟩ := hleft depth
  obtain ⟨rightCutoff, hrightCutoff⟩ := hright depth
  refine ⟨max leftCutoff rightCutoff, ?_⟩
  intro index hindex
  apply SameAtDepth.fold
  · exact hleftCutoff index
      (le_trans (Nat.le_max_left _ _) hindex)
  · exact hrightCutoff index
      (le_trans (Nat.le_max_right _ _) hindex)

end HatCompleteEEP
end HatHull
end EEPRH
