import EEPRH.HatHull.SourceData
import EEPRH.EulerCompletion

/-!
# The source-visible Hat hierarchy tower

The published Hat construction gives every metatile an ordered list of child
metatiles.  A rooted hierarchy address is therefore a compatible chain of
typed child slots.  This file constructs:

* every finite-depth hierarchy-prefix type;
* the exact restriction maps between depths;
* legality as compatibility of consecutive parent/child types; and
* an explicit infinite compatible hierarchy branch.

This is the Bratteli/transversal part of the Hat hull.  It is intentionally
not yet called the full two-dimensional hull: the next layer must attach the
exact affine child placements and prove border forcing/recognizability.
-/

namespace EEPRH
namespace HatHull

open MetaTile

/-- One typed descent step from a parent metatile to one of its children. -/
abbrev HierarchyStep :=
  Σ parent : MetaTile, ChildSlot parent

/-- Parent type of a hierarchy step. -/
def HierarchyStep.parent (step : HierarchyStep) : MetaTile :=
  step.1

/-- Child type selected by a hierarchy step. -/
def HierarchyStep.child (step : HierarchyStep) : MetaTile :=
  childType step.1 step.2

instance : Fintype HierarchyStep :=
  inferInstance

/--
A depth-`n` hierarchy prefix is a sequence of `n` typed descent steps.
Legality will require each selected child to be the next step's parent.
-/
abbrev HierarchyPrefix (depth : ℕ) :=
  Fin depth → HierarchyStep

/-- Consecutive steps form one source-visible ancestry chain. -/
def PrefixLegal
    {depth : ℕ}
    (path : HierarchyPrefix depth) : Prop :=
  ∀ (index : Fin depth)
    (hasNext : index.1 + 1 < depth),
    (path index).child =
      (path ⟨index.1 + 1, hasNext⟩).parent

/-- Restrict a hierarchy prefix to a smaller observation depth. -/
def restrictPrefix
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (path : HierarchyPrefix outer) :
    HierarchyPrefix inner :=
  fun index =>
    path
      ⟨index.1, lt_of_lt_of_le index.2 hio⟩

/-- Restriction preserves hierarchy legality. -/
theorem restrictPrefix_legal
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (path : HierarchyPrefix outer)
    (hlegal : PrefixLegal path) :
    PrefixLegal (restrictPrefix hio path) := by
  intro index hasNext
  exact
    hlegal
      ⟨index.1, lt_of_lt_of_le index.2 hio⟩
      (lt_of_lt_of_le hasNext hio)

/-- Restriction at equal depth is definitionally the same prefix. -/
theorem restrictPrefix_refl
    {depth : ℕ}
    (path : HierarchyPrefix depth) :
    restrictPrefix (le_refl depth) path = path := by
  funext index
  rfl

/-- Prefix restrictions compose exactly. -/
theorem restrictPrefix_trans
    {inner middle outer : ℕ}
    (him : inner ≤ middle)
    (hmo : middle ≤ outer)
    (path : HierarchyPrefix outer) :
    restrictPrefix him (restrictPrefix hmo path) =
      restrictPrefix (him.trans hmo) path := by
  funext index
  rfl

/-- The concrete inverse system of finite Hat hierarchy addresses. -/
def hierarchySystem : EulerPatchSystem where
  Patch := HierarchyPrefix
  Legal := PrefixLegal
  project := restrictPrefix
  project_refl := restrictPrefix_refl
  project_trans := restrictPrefix_trans
  project_legal := restrictPrefix_legal

/-- Slot zero of an `H` metatile is again an `H` metatile. -/
def stationaryHStep : HierarchyStep :=
  ⟨H, ⟨0, by decide⟩⟩

@[simp]
theorem stationaryHStep_parent :
    stationaryHStep.parent = H :=
  rfl

@[simp]
theorem stationaryHStep_child :
    stationaryHStep.child = H :=
  rfl

/-- The constant `H` prefix is legal at every finite hierarchy depth. -/
def stationaryHPrefix (depth : ℕ) : HierarchyPrefix depth :=
  fun _ => stationaryHStep

theorem stationaryHPrefix_legal (depth : ℕ) :
    PrefixLegal (stationaryHPrefix depth) := by
  intro index hasNext
  rfl

/--
An explicit completed hierarchy address.  This proves non-emptiness of the
source-visible inverse limit without compactness or an existence axiom.
-/
def stationaryHBranch : hierarchySystem.Branch where
  patch depth :=
    ⟨stationaryHPrefix depth, stationaryHPrefix_legal depth⟩
  projective hio := by
    apply Subtype.ext
    rfl

theorem hierarchyBranch_nonempty :
    Nonempty hierarchySystem.Branch :=
  ⟨stationaryHBranch⟩

/-- Canonical first descent step from any metatile type. -/
def firstChildStep (parent : MetaTile) : HierarchyStep :=
  ⟨parent,
    ⟨0, by
      cases parent <;> decide⟩⟩

@[simp]
theorem firstChildStep_parent (parent : MetaTile) :
    (firstChildStep parent).parent = parent :=
  rfl

/-- Parent type from which the next hierarchy step must descend. -/
def terminalParent :
    {depth : ℕ} → HierarchyPrefix depth → MetaTile
  | 0, _ => H
  | _ + 1, path => (path (Fin.last _)).child

/-- Append one legal typed descent step to a finite hierarchy prefix. -/
def extendPrefix
    {depth : ℕ}
    (path : HierarchyPrefix depth) :
    HierarchyPrefix (depth + 1) :=
  Fin.lastCases
    (firstChildStep (terminalParent path))
    path

/-- The appended hierarchy prefix restricts to its input. -/
theorem restrict_extendPrefix
    {depth : ℕ}
    (path : HierarchyPrefix depth) :
    restrictPrefix (Nat.le_succ depth) (extendPrefix path) = path := by
  funext index
  change
    Fin.lastCases (firstChildStep (terminalParent path))
        path index.castSucc =
      path index
  simp

/-- Extending a legal hierarchy prefix preserves legality. -/
theorem extendPrefix_legal
    {depth : ℕ}
    (path : HierarchyPrefix depth)
    (hlegal : PrefixLegal path) :
    PrefixLegal (extendPrefix path) := by
  intro index hasNext
  have hindex : index.1 < depth := by
    omega
  let oldIndex : Fin depth := ⟨index.1, hindex⟩
  by_cases hinterior : index.1 + 1 < depth
  · have hnext :
        (⟨index.1 + 1, hasNext⟩ : Fin (depth + 1)) =
          (⟨index.1 + 1, hinterior⟩ : Fin depth).castSucc := by
      apply Fin.ext
      rfl
    have hcurrent :
        index = oldIndex.castSucc := by
      apply Fin.ext
      rfl
    calc
      (extendPrefix path index).child =
          (path oldIndex).child := by
        rw [hcurrent]
        simp [extendPrefix]
      _ =
          (path
            ⟨index.1 + 1, hinterior⟩).parent :=
        hlegal oldIndex hinterior
      _ =
          (extendPrefix path
            ⟨index.1 + 1, hasNext⟩).parent := by
        rw [hnext]
        simp only [extendPrefix, Fin.lastCases_castSucc]
  · have hboundary : index.1 + 1 = depth := by
      omega
    cases depth with
    | zero =>
        omega
    | succ previous =>
        have hold : oldIndex = Fin.last previous := by
          apply Fin.ext
          simpa using hboundary
        have hcurrent :
            index = oldIndex.castSucc := by
          apply Fin.ext
          rfl
        have hnext :
            (⟨index.1 + 1, hasNext⟩ :
              Fin (Nat.succ previous + 1)) =
              Fin.last (Nat.succ previous) := by
          apply Fin.ext
          simpa using hboundary
        calc
          (extendPrefix path index).child =
              (path oldIndex).child := by
            rw [hcurrent]
            simp [extendPrefix]
          _ = (terminalParent path) := by
            rw [hold]
            rfl
          _ =
              (firstChildStep
                (terminalParent path)).parent := by
            rw [firstChildStep_parent]
          _ =
              (extendPrefix path
                ⟨index.1 + 1, hasNext⟩).parent := by
            rw [hnext]
            simp [extendPrefix]

/-- Legal one-step hierarchy inflation with exact restriction. -/
def inflateHierarchy
    (depth : ℕ)
    (path : hierarchySystem.LegalPatch depth) :
    hierarchySystem.LegalPatch (depth + 1) :=
  ⟨extendPrefix path.1, extendPrefix_legal path.1 path.2⟩

theorem restrict_inflateHierarchy
    (depth : ℕ)
    (path : hierarchySystem.LegalPatch depth) :
    hierarchySystem.legalProject (Nat.le_succ depth)
        (inflateHierarchy depth path) =
      path := by
  apply Subtype.ext
  exact restrict_extendPrefix path.1

/-- Every hierarchy-prefix type is finite. -/
instance hierarchyPrefixFintype (depth : ℕ) :
    Fintype (HierarchyPrefix depth) :=
  inferInstance

instance hierarchyPrefixFinite (depth : ℕ) :
    Finite (hierarchySystem.Patch depth) := by
  change Finite (HierarchyPrefix depth)
  infer_instance

end HatHull
end EEPRH
