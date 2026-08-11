import EEPRH.IntrinsicEEP

/-!
# Scale-indexed intrinsic EEP arithmetic

The semantic coordinate of an EEP state is not required to be visible in full
at every finite hierarchy depth.  Each depth carries a finite quotient of the
coordinate, and the complete value is their coherent inverse limit.  This is
the appropriate formal analogue of a `p`-adic expansion and avoids the finite
capacity obstruction for the earlier fixed-value interface.
-/

namespace EEPRH

open EulerPatchSystem

/--
One binary arithmetic operation whose semantic values vary with hierarchy
depth.  `semanticProject` forgets the digits/boundary data above the inner
depth.
-/
structure ScaleIndexedEEPArithmetic (X : EulerPatchSystem) where
  Value : ℕ → Type
  op :
    (depth : ℕ) → Value depth → Value depth → Value depth
  semanticProject :
    {inner outer : ℕ} →
      inner ≤ outer →
      Value outer →
      Value inner
  semanticProject_refl :
    ∀ {depth : ℕ} (a : Value depth),
      semanticProject (le_refl depth) a = a
  semanticProject_trans :
    ∀ {inner middle outer : ℕ}
      (him : inner ≤ middle)
      (hmo : middle ≤ outer)
      (a : Value outer),
      semanticProject him (semanticProject hmo a) =
        semanticProject (him.trans hmo) a
  op_project :
    ∀ {inner outer : ℕ}
      (hio : inner ≤ outer)
      (a b : Value outer),
      semanticProject hio (op outer a b) =
        op inner (semanticProject hio a) (semanticProject hio b)
  value :
    (depth : ℕ) → X.LegalPatch depth → Value depth
  value_project :
    ∀ {inner outer : ℕ}
      (hio : inner ≤ outer)
      (p : X.LegalPatch outer),
      value inner (X.legalProject hio p) =
        semanticProject hio (value outer p)
  fold :
    (depth : ℕ) →
      X.LegalPatch depth →
      X.LegalPatch depth →
      X.LegalPatch depth
  fold_project :
    ∀ {inner outer : ℕ}
      (hio : inner ≤ outer)
      (left right : X.LegalPatch outer),
      X.legalProject hio (fold outer left right) =
        fold inner
          (X.legalProject hio left)
          (X.legalProject hio right)
  value_fold :
    ∀ (depth : ℕ)
      (left right : X.LegalPatch depth),
      value depth (fold depth left right) =
        op depth (value depth left) (value depth right)
  represents :
    ∀ (depth : ℕ) (a : Value depth),
      ∃ p : X.LegalPatch depth, value depth p = a

namespace ScaleIndexedEEPArithmetic

variable {X : EulerPatchSystem}

/-- A complete semantic EEP coordinate is a coherent inverse-limit address. -/
structure SemanticState (E : ScaleIndexedEEPArithmetic X) where
  value : (depth : ℕ) → E.Value depth
  projective :
    ∀ {inner outer : ℕ} (hio : inner ≤ outer),
      E.semanticProject hio (value outer) = value inner

/-- Semantic states are equal when all of their finite quotient values agree. -/
@[ext]
theorem SemanticState.ext
    {E : ScaleIndexedEEPArithmetic X}
    {a b : E.SemanticState}
    (h : a.value = b.value) :
    a = b := by
  cases a
  cases b
  cases h
  rfl

/-- The semantic inverse-limit state read from a global legal EEP branch. -/
def branchState
    (E : ScaleIndexedEEPArithmetic X)
    (branch : X.Branch) :
    E.SemanticState where
  value depth := E.value depth (branch.patch depth)
  projective hio := by
    rw [← E.value_project hio (branch.patch _)]
    rw [branch.projective hio]

/--
The fibre over one complete scale-indexed semantic state.  Unlike the earlier
fixed-value fibre, the target value is allowed to refine with depth.
-/
def stateFiberSystem
    (E : ScaleIndexedEEPArithmetic X)
    (a : E.SemanticState) :
    EulerPatchSystem where
  Patch depth := X.LegalPatch depth
  Legal := fun {depth} p => E.value depth p = a.value depth
  project hio p := X.legalProject hio p
  project_refl p := X.legalProject_refl p
  project_trans him hmo p := X.legalProject_trans him hmo p
  project_legal hio p hp := by
    rw [E.value_project hio p, hp, a.projective hio]

/-- Forget the semantic-fibre predicate and recover the underlying branch. -/
def forgetStateFiberBranch
    (E : ScaleIndexedEEPArithmetic X)
    (a : E.SemanticState)
    (branch : (E.stateFiberSystem a).Branch) :
    X.Branch where
  patch depth := (branch.patch depth).1
  projective hio :=
    congrArg Subtype.val (branch.projective hio)

/--
Every coherent scale-indexed semantic state has a global legal EEP
representative, assuming finite local complexity.
-/
theorem globalBranchForState
    (E : ScaleIndexedEEPArithmetic X)
    [∀ depth : ℕ, Finite (X.Patch depth)]
    (a : E.SemanticState) :
    ∃ branch : X.Branch, E.branchState branch = a := by
  letI (depth : ℕ) :
      Finite ((E.stateFiberSystem a).Patch depth) :=
    Subtype.finite
  have hlevels :
      ∀ depth : ℕ,
        ∃ p : (E.stateFiberSystem a).Patch depth,
          (E.stateFiberSystem a).Legal p := by
    intro depth
    obtain ⟨p, hp⟩ := E.represents depth (a.value depth)
    exact ⟨p, hp⟩
  obtain ⟨fiberBranch⟩ :=
    (E.stateFiberSystem a).branch_nonempty_of_legal_at_every_depth hlevels
  let branch := E.forgetStateFiberBranch a fiberBranch
  refine ⟨branch, ?_⟩
  apply SemanticState.ext
  funext depth
  change E.value depth (fiberBranch.patch depth).1 = a.value depth
  exact (fiberBranch.patch depth).2

/--
Each finite quotient remains finite under finite local complexity.  The full
inverse-limit state space may nevertheless be infinite.
-/
theorem finiteValueAt
    (E : ScaleIndexedEEPArithmetic X)
    (depth : ℕ)
    [Finite (X.Patch depth)] :
    Finite (E.Value depth) := by
  letI : Finite (X.LegalPatch depth) := Subtype.finite
  exact Finite.of_surjective (E.value depth) (E.represents depth)

/-- Pointwise semantic composition preserves inverse-limit compatibility. -/
def opState
    (E : ScaleIndexedEEPArithmetic X)
    (left right : E.SemanticState) :
    E.SemanticState where
  value depth := E.op depth (left.value depth) (right.value depth)
  projective hio := by
    rw [E.op_project, left.projective hio, right.projective hio]

/-- Native Fold acts on global EEP branches without changing carrier type. -/
def foldBranch
    (E : ScaleIndexedEEPArithmetic X)
    (left right : X.Branch) :
    X.Branch where
  patch depth := E.fold depth (left.patch depth) (right.patch depth)
  projective hio := by
    rw [E.fold_project, left.projective hio, right.projective hio]

/-- Fold computes pointwise arithmetic on the complete semantic address. -/
theorem branchState_foldBranch
    (E : ScaleIndexedEEPArithmetic X)
    (left right : X.Branch) :
    E.branchState (E.foldBranch left right) =
      E.opState (E.branchState left) (E.branchState right) := by
  apply SemanticState.ext
  funext depth
  exact E.value_fold depth (left.patch depth) (right.patch depth)

end ScaleIndexedEEPArithmetic

end EEPRH
