import EEPRH.HatHull.Hierarchy

/-!
# Exact one-step decomposition of nonempty Hat hierarchy prefixes

For every nonempty legal Hat hierarchy prefix, one additional hierarchy
observation is exactly the choice of a child slot of its terminal metatile.
This module proves that statement as an equivalence, rather than treating a
refined cylinder as an unrelated auxiliary type.

Depth zero is deliberately excluded: the source-visible hierarchy system
does not record an initial metatile before its first step.  Beginning at
depth one removes that harmless root convention and gives the exact
stationary Bratteli refinement used by the analytic EEP tower.
-/

namespace EEPRH
namespace HatHull

/-- Append an arbitrary legal child slot to a nonempty hierarchy prefix. -/
def appendPrefixSlot
    {depth : ℕ}
    (path : HierarchyPrefix depth.succ)
    (slot : ChildSlot (terminalParent path)) :
    HierarchyPrefix depth.succ.succ :=
  Fin.lastCases
    (⟨terminalParent path, slot⟩ : HierarchyStep)
    path

/-- Appending one child slot restricts exactly to the original prefix. -/
theorem restrict_appendPrefixSlot
    {depth : ℕ}
    (path : HierarchyPrefix depth.succ)
    (slot : ChildSlot (terminalParent path)) :
    restrictPrefix (Nat.le_succ depth.succ)
        (appendPrefixSlot path slot) =
      path := by
  funext index
  change
    Fin.lastCases
        (⟨terminalParent path, slot⟩ : HierarchyStep)
        path index.castSucc =
      path index
  simp

/-- Appending a typed child slot preserves hierarchy legality. -/
theorem appendPrefixSlot_legal
    {depth : ℕ}
    (path : HierarchyPrefix depth.succ)
    (hlegal : PrefixLegal path)
    (slot : ChildSlot (terminalParent path)) :
    PrefixLegal (appendPrefixSlot path slot) := by
  intro index hasNext
  have hindex : index.1 < depth.succ := by
    omega
  let oldIndex : Fin depth.succ := ⟨index.1, hindex⟩
  by_cases hinterior : index.1 + 1 < depth.succ
  · have hnext :
        (⟨index.1 + 1, hasNext⟩ : Fin depth.succ.succ) =
          (⟨index.1 + 1, hinterior⟩ : Fin depth.succ).castSucc := by
      apply Fin.ext
      rfl
    have hcurrent :
        index = oldIndex.castSucc := by
      apply Fin.ext
      rfl
    calc
      (appendPrefixSlot path slot index).child =
          (path oldIndex).child := by
        rw [hcurrent]
        simp [appendPrefixSlot]
      _ =
          (path ⟨index.1 + 1, hinterior⟩).parent :=
        hlegal oldIndex hinterior
      _ =
          (appendPrefixSlot path slot
            ⟨index.1 + 1, hasNext⟩).parent := by
        rw [hnext]
        simp only [appendPrefixSlot, Fin.lastCases_castSucc]
  · have hboundary : index.1 + 1 = depth.succ := by
      omega
    have hold : oldIndex = Fin.last depth := by
      apply Fin.ext
      simpa using hboundary
    have hcurrent :
        index = oldIndex.castSucc := by
      apply Fin.ext
      rfl
    have hnext :
        (⟨index.1 + 1, hasNext⟩ : Fin depth.succ.succ) =
          Fin.last depth.succ := by
      apply Fin.ext
      simpa using hboundary
    calc
      (appendPrefixSlot path slot index).child =
          (path oldIndex).child := by
        rw [hcurrent]
        simp [appendPrefixSlot]
      _ = terminalParent path := by
        rw [hold]
        rfl
      _ =
          HierarchyStep.parent
            (⟨terminalParent path, slot⟩ :
              HierarchyStep) := rfl
      _ =
          (appendPrefixSlot path slot
            ⟨index.1 + 1, hasNext⟩).parent := by
        rw [hnext]
        simp [appendPrefixSlot]

/-- A legal one-step extension chosen by an arbitrary terminal child slot. -/
def refineLegalPatch
    {depth : ℕ}
    (patch : hierarchySystem.LegalPatch depth.succ)
    (slot : ChildSlot (terminalParent patch.1)) :
    hierarchySystem.LegalPatch depth.succ.succ :=
  ⟨appendPrefixSlot patch.1 slot,
    appendPrefixSlot_legal patch.1 patch.2 slot⟩

@[simp]
theorem project_refineLegalPatch
    {depth : ℕ}
    (patch : hierarchySystem.LegalPatch depth.succ)
    (slot : ChildSlot (terminalParent patch.1)) :
    hierarchySystem.legalProject
        (Nat.le_succ depth.succ)
        (refineLegalPatch patch slot) =
      patch := by
  apply Subtype.ext
  exact restrict_appendPrefixSlot patch.1 slot

/--
The final step of a legal nonempty refinement starts at the terminal type of
its coarse prefix.
-/
theorem lastStep_parent_eq_terminalParent
    {depth : ℕ}
    (patch : hierarchySystem.LegalPatch depth.succ.succ) :
    (patch.1 (Fin.last depth.succ)).parent =
      terminalParent
        ((hierarchySystem.legalProject
          (Nat.le_succ depth.succ) patch).1) := by
  let before : Fin depth.succ.succ :=
    (Fin.last depth).castSucc
  have hhasNext : before.1 + 1 < depth.succ.succ := by
    simpa [before]
  have hlegal :=
    patch.2 before hhasNext
  have hlast :
      (⟨before.1 + 1, hhasNext⟩ : Fin depth.succ.succ) =
        Fin.last depth.succ := by
    apply Fin.ext
    rfl
  have hlegal' :
      (patch.1 before).child =
        (patch.1 (Fin.last depth.succ)).parent := by
    simpa only [hlast] using hlegal
  change
    (patch.1 (Fin.last depth.succ)).parent =
      (patch.1 before).child
  exact hlegal'.symm

/-- Recover the terminal child slot from a legal one-step refinement. -/
def terminalSlot
    {depth : ℕ}
    (patch : hierarchySystem.LegalPatch depth.succ.succ) :
    ChildSlot
      (terminalParent
        ((hierarchySystem.legalProject
          (Nat.le_succ depth.succ) patch).1)) := by
  let last := patch.1 (Fin.last depth.succ)
  have hparent :
      last.parent =
        terminalParent
          ((hierarchySystem.legalProject
            (Nat.le_succ depth.succ) patch).1) :=
    lastStep_parent_eq_terminalParent patch
  exact hparent ▸ last.2

/--
Reattaching the recovered terminal slot reconstructs the final hierarchy
step itself.
-/
theorem terminalSlot_step
    {depth : ℕ}
    (patch : hierarchySystem.LegalPatch depth.succ.succ) :
    (⟨terminalParent
          ((hierarchySystem.legalProject
            (Nat.le_succ depth.succ) patch).1),
        terminalSlot patch⟩ :
      HierarchyStep) =
      patch.1 (Fin.last depth.succ) := by
  let last := patch.1 (Fin.last depth.succ)
  have hparent :
      last.parent =
        terminalParent
          ((hierarchySystem.legalProject
            (Nat.le_succ depth.succ) patch).1) :=
    lastStep_parent_eq_terminalParent patch
  apply Sigma.ext hparent.symm
  unfold terminalSlot
  dsimp only
  exact eqRec_heq _ _

/-- Splitting a freshly appended refinement recovers its chosen slot. -/
theorem terminalSlot_refineLegalPatch
    {depth : ℕ}
    (patch : hierarchySystem.LegalPatch depth.succ)
    (slot : ChildSlot (terminalParent patch.1)) :
    terminalSlot (refineLegalPatch patch slot) ≍ slot := by
  have hstep :=
    terminalSlot_step (refineLegalPatch patch slot)
  have hlast :
      (refineLegalPatch patch slot).1
          (Fin.last depth.succ) =
        (⟨terminalParent patch.1, slot⟩ :
          HierarchyStep) := by
    change
      appendPrefixSlot patch.1 slot
          (Fin.last depth.succ) =
        (⟨terminalParent patch.1, slot⟩ :
          HierarchyStep)
    unfold appendPrefixSlot
    exact Fin.lastCases_last
  have hsigma :
      (⟨terminalParent
          ((hierarchySystem.legalProject
            (Nat.le_succ depth.succ)
            (refineLegalPatch patch slot)).1),
        terminalSlot (refineLegalPatch patch slot)⟩ :
        HierarchyStep) =
      (⟨terminalParent patch.1, slot⟩ :
        HierarchyStep) :=
    hstep.trans hlast
  exact (Sigma.mk.inj_iff.mp hsigma).2

/-- One coarse nonempty prefix together with one legal terminal child slot. -/
abbrev OneStepAddress (depth : ℕ) :=
  Σ patch : hierarchySystem.LegalPatch depth.succ,
    ChildSlot (terminalParent patch.1)

/--
Every legal depth-`d+2` prefix is exactly one legal depth-`d+1` prefix plus
one typed Hat child slot.
-/
def legalPatchSuccEquiv (depth : ℕ) :
    hierarchySystem.LegalPatch depth.succ.succ ≃
      OneStepAddress depth where
  toFun patch :=
    ⟨hierarchySystem.legalProject
        (Nat.le_succ depth.succ) patch,
      terminalSlot patch⟩
  invFun address :=
    refineLegalPatch address.1 address.2
  left_inv patch := by
    apply Subtype.ext
    funext index
    change
      appendPrefixSlot
          ((hierarchySystem.legalProject
            (Nat.le_succ depth.succ) patch).1)
          (terminalSlot patch) index =
        patch.1 index
    refine Fin.lastCases ?_ (fun old => ?_) index
    · unfold appendPrefixSlot
      exact Fin.lastCases_last.trans
        (terminalSlot_step patch)
    · calc
        appendPrefixSlot
              ((hierarchySystem.legalProject
                (Nat.le_succ depth.succ) patch).1)
              (terminalSlot patch) old.castSucc =
            (hierarchySystem.legalProject
              (Nat.le_succ depth.succ) patch).1 old := by
              unfold appendPrefixSlot
              exact Fin.lastCases_castSucc old
        _ = patch.1 old.castSucc := by
          change
            patch.1
                ⟨old.1,
                  lt_of_lt_of_le old.2
                    (Nat.le_succ depth.succ)⟩ =
              patch.1 old.castSucc
          apply congrArg patch.1
          apply Fin.ext
          rfl
  right_inv address := by
    rcases address with ⟨patch, slot⟩
    apply Sigma.ext
    · exact project_refineLegalPatch patch slot
    · exact terminalSlot_refineLegalPatch patch slot

end HatHull
end EEPRH
