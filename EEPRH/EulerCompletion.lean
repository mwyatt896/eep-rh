import Mathlib.Order.KonigLemma

/-!
# Finite Euler patches and global completion

This file separates three notions that must not be conflated:

* legality through one finite hierarchy depth;
* extendability of a particular finite patch; and
* existence of one coherent branch through every hierarchy depth.

For finite local rule systems, Kőnig compactness proves that legal patches at
every depth give a coherent infinite branch.  Its contrapositive says that
failure of global completion has a finite obstruction.
-/

namespace EEPRH

/--
An inverse system of finite-depth patches equipped with a legality predicate.
`project hij` forgets all information outside depth `i` from a depth-`j`
patch.
-/
structure EulerPatchSystem where
  Patch : ℕ → Type
  Legal : {depth : ℕ} → Patch depth → Prop
  project :
    {inner outer : ℕ} →
      inner ≤ outer →
      Patch outer →
      Patch inner
  project_refl :
    ∀ {depth : ℕ} (p : Patch depth),
      project (le_refl depth) p = p
  project_trans :
    ∀ {inner middle outer : ℕ}
      (him : inner ≤ middle)
      (hmo : middle ≤ outer)
      (p : Patch outer),
      project him (project hmo p) =
        project (him.trans hmo) p
  project_legal :
    ∀ {inner outer : ℕ}
      (hio : inner ≤ outer)
      (p : Patch outer),
      Legal p →
      Legal (project hio p)

namespace EulerPatchSystem

variable (X : EulerPatchSystem)

/-- The type of legal patches at a fixed hierarchy depth. -/
def LegalPatch (depth : ℕ) : Type :=
  {p : X.Patch depth // X.Legal p}

/-- Restriction between the legal-patch types. -/
def legalProject
    {inner outer : ℕ}
    (hio : inner ≤ outer) :
    X.LegalPatch outer → X.LegalPatch inner :=
  fun p =>
    ⟨X.project hio p.1, X.project_legal hio p.1 p.2⟩

@[simp]
theorem legalProject_refl
    {depth : ℕ}
    (p : X.LegalPatch depth) :
    X.legalProject (le_refl depth) p = p := by
  apply Subtype.ext
  exact X.project_refl p.1

theorem legalProject_trans
    {inner middle outer : ℕ}
    (him : inner ≤ middle)
    (hmo : middle ≤ outer)
    (p : X.LegalPatch outer) :
    X.legalProject him (X.legalProject hmo p) =
      X.legalProject (him.trans hmo) p := by
  apply Subtype.ext
  exact X.project_trans him hmo p.1

/-- One globally compatible Euler state in the inverse-limit sense. -/
structure Branch where
  patch : (depth : ℕ) → X.LegalPatch depth
  projective :
    ∀ {inner outer : ℕ} (hio : inner ≤ outer),
      X.legalProject hio (patch outer) = patch inner

/-- A particular legal patch extends to a declared greater depth. -/
def Extendable
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (p : X.LegalPatch inner) :
    Prop :=
  ∃ q : X.LegalPatch outer,
    X.legalProject hio q = p

/--
Finite Kőnig compactness: if each finite level has a legal patch and every
patch type is finite, then there is one coherent branch through all depths.
-/
theorem branch_nonempty_of_legal_at_every_depth
    [∀ depth : ℕ, Finite (X.Patch depth)]
    (hne : ∀ depth : ℕ, ∃ p : X.Patch depth, X.Legal p) :
    Nonempty X.Branch := by
  letI (depth : ℕ) : Nonempty (X.LegalPatch depth) :=
    ⟨⟨(hne depth).choose, (hne depth).choose_spec⟩⟩
  letI (depth : ℕ) : Finite (X.LegalPatch depth) :=
    Subtype.finite
  obtain ⟨f, hf⟩ :=
    exists_seq_forall_proj_of_forall_finite
      (α := X.LegalPatch)
      (π := fun hio => X.legalProject hio)
      (π_refl := fun {_} p => X.legalProject_refl p)
      (π_trans :=
        fun {_ _ _} him hmo p =>
          X.legalProject_trans him hmo p)
      (hfin := fun _ _ => Set.toFinite _)
  exact ⟨⟨f, fun hio => hf hio⟩⟩

/--
Contrapositive compactness: if no coherent infinite branch exists, some
finite depth has no legal patch.
-/
theorem finite_obstruction_of_no_branch
    [∀ depth : ℕ, Finite (X.Patch depth)]
    (hno : ¬ Nonempty X.Branch) :
    ∃ depth : ℕ, ¬ ∃ p : X.Patch depth, X.Legal p := by
  by_contra h
  push Not at h
  exact hno (X.branch_nonempty_of_legal_at_every_depth h)

/--
Truncate any patch system at a fixed hierarchy depth.  This preserves all
base legality and projection rules below the cutoff, while making the next
level empty.
-/
def truncateAt (cutoff : ℕ) : EulerPatchSystem where
  Patch depth := {p : X.Patch depth // depth ≤ cutoff}
  Legal p := X.Legal p.1
  project hio p :=
    ⟨X.project hio p.1, hio.trans p.2⟩
  project_refl p := by
    apply Subtype.ext
    exact X.project_refl p.1
  project_trans him hmo p := by
    apply Subtype.ext
    exact X.project_trans him hmo p.1
  project_legal hio p hp :=
    X.project_legal hio p.1 hp

/-- Every legal base patch below the cutoff remains legal after truncation. -/
theorem truncateAt_legal_below
    (cutoff depth : ℕ)
    (hdepth : depth ≤ cutoff)
    (p : X.Patch depth)
    (hp : X.Legal p) :
    ∃ q : (X.truncateAt cutoff).Patch depth,
      (X.truncateAt cutoff).Legal q :=
  ⟨⟨p, hdepth⟩, hp⟩

/-- The first level beyond the cutoff has no patch at all. -/
theorem truncateAt_no_patch_after
    (cutoff : ℕ) :
    IsEmpty ((X.truncateAt cutoff).Patch (cutoff + 1)) := by
  constructor
  intro p
  exact (Nat.not_succ_le_self cutoff) p.2

/-- A finite-depth truncation has no coherent infinite branch. -/
theorem truncateAt_no_branch
    (cutoff : ℕ) :
    ¬ Nonempty (X.truncateAt cutoff).Branch := by
  rintro ⟨branch⟩
  letI : IsEmpty ((X.truncateAt cutoff).Patch (cutoff + 1)) :=
    X.truncateAt_no_patch_after cutoff
  exact isEmptyElim (branch.patch (cutoff + 1)).1

end EulerPatchSystem

end EEPRH
