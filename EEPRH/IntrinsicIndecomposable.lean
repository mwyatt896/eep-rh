import EEPRH.IntrinsicEEP
import EEPRH.EulerCombinations

/-!
# Intrinsicness and projective indecomposability

The earlier `IntrinsicEEPRing` interface prevents the semantic value from
living in a separately named register, but that alone does not exclude a
disguised product carrier.  This file adds the relevant factor language.

A projective factor is a surjective, restriction-compatible map on legal
finite patches.  A carrier is projectively indecomposable when every such
factor is either locally trivial or faithful.  Thus it has no nontrivial
quotient with hidden fibres.

The final theorem proves that a direct product with two visible factors is
not projectively indecomposable.  This rules out the basic `EEP × auxiliary`
counterexample by a checkable universal property rather than by terminology.
-/

namespace EEPRH

open EulerPatchSystem

/-- A depthwise local map commuting with every hierarchy restriction. -/
structure EulerPatchMorphism
    (X Y : EulerPatchSystem) where
  map :
    (depth : ℕ) → X.LegalPatch depth → Y.LegalPatch depth
  map_project :
    ∀ {inner outer : ℕ}
      (hio : inner ≤ outer)
      (p : X.LegalPatch outer),
      Y.legalProject hio (map outer p) =
        map inner (X.legalProject hio p)

namespace EulerPatchMorphism

variable {X Y Z : EulerPatchSystem}

/-- Identity projective morphism. -/
def refl (X : EulerPatchSystem) :
    EulerPatchMorphism X X where
  map _ := id
  map_project _ _ := rfl

/-- Composition of projective morphisms. -/
def trans
    (f : EulerPatchMorphism X Y)
    (g : EulerPatchMorphism Y Z) :
    EulerPatchMorphism X Z where
  map depth := g.map depth ∘ f.map depth
  map_project hio p := by
    rw [Function.comp_apply, g.map_project, f.map_project]
    rfl

/-- Every projective local equivalence has an underlying morphism. -/
def ofEquiv
    (e : EulerPatchEquiv X Y) :
    EulerPatchMorphism X Y where
  map depth := e.patchEquiv depth
  map_project := e.map_project

/-- Surjectivity at every finite hierarchy depth. -/
def Surjective (f : EulerPatchMorphism X Y) : Prop :=
  ∀ depth : ℕ, Function.Surjective (f.map depth)

/-- No hidden finite-patch fibre at any hierarchy depth. -/
def Faithful (f : EulerPatchMorphism X Y) : Prop :=
  ∀ depth : ℕ, Function.Injective (f.map depth)

/-- Apply a projective morphism to a completed global branch. -/
def mapBranch
    (f : EulerPatchMorphism X Y)
    (branch : X.Branch) :
    Y.Branch where
  patch depth := f.map depth (branch.patch depth)
  projective hio := by
    rw [f.map_project, branch.projective]

/-- A surjective faithful projective map is a local equivalence. -/
noncomputable def toEquiv
    (f : EulerPatchMorphism X Y)
    (hsurj : f.Surjective)
    (hfaithful : f.Faithful) :
    EulerPatchEquiv X Y where
  patchEquiv depth :=
    Equiv.ofBijective (f.map depth)
      ⟨hfaithful depth, hsurj depth⟩
  map_project hio p := f.map_project hio p

end EulerPatchMorphism

/-- A projective factor is a surjective local morphism. -/
structure EulerPatchFactor
    (X Y : EulerPatchSystem) where
  toMorphism : EulerPatchMorphism X Y
  surjective : toMorphism.Surjective

namespace EulerPatchFactor

variable {X Y : EulerPatchSystem}

/-- A factor is faithful exactly when it has no hidden local fibre. -/
def Faithful (factor : EulerPatchFactor X Y) : Prop :=
  factor.toMorphism.Faithful

/-- A faithful factor is a projective local equivalence. -/
noncomputable def toEquiv
    (factor : EulerPatchFactor X Y)
    (hfaithful : factor.Faithful) :
    EulerPatchEquiv X Y :=
  factor.toMorphism.toEquiv factor.surjective hfaithful

end EulerPatchFactor

/-- A patch system is locally trivial when every legal level has at most one
representative. -/
def ProjectivelyTrivial (X : EulerPatchSystem) : Prop :=
  ∀ depth : ℕ, Subsingleton (X.LegalPatch depth)

/--
No-hidden-auxiliary-fibre condition.

Every projective factor is either a locally trivial observation or is
faithful and therefore an equivalent presentation of the full carrier.
-/
def ProjectivelyIndecomposable (X : EulerPatchSystem) : Prop :=
  ∀ (Y : EulerPatchSystem) (factor : EulerPatchFactor X Y),
    ProjectivelyTrivial Y ∨ factor.Faithful

/--
A global factor is a local projective morphism whose induced map on completed
branches is surjective.
-/
structure GlobalEulerFactor
    (X Y : EulerPatchSystem) where
  toMorphism : EulerPatchMorphism X Y
  branchSurjective : Function.Surjective toMorphism.mapBranch

namespace GlobalEulerFactor

variable {X Y : EulerPatchSystem}

/-- The induced completed-state map has no hidden global fibre. -/
def Faithful (factor : GlobalEulerFactor X Y) : Prop :=
  Function.Injective factor.toMorphism.mapBranch

end GlobalEulerFactor

/--
No hidden auxiliary *global* fibre: every global factor is either a one-state
observation or is faithful.  Unlike the stronger finite-patch notion above,
this permits hierarchy restriction to forget finite-radius detail.
-/
def GloballyIndecomposable (X : EulerPatchSystem) : Prop :=
  ∀ (Y : EulerPatchSystem) (factor : GlobalEulerFactor X Y),
    Subsingleton Y.Branch ∨ factor.Faithful

namespace EulerPatchSystem

variable (X Y : EulerPatchSystem)

/-- The left projection of a product is a projective morphism. -/
def productLeftMorphism :
    EulerPatchMorphism (X.product Y) X where
  map _ p := ⟨p.1.1, p.2.1⟩
  map_project _ _ := rfl

/-- If the right factor has a legal representative at every depth, the left
projection is a projective factor. -/
noncomputable def productLeftFactor
    (hright : ∀ depth : ℕ, Nonempty (Y.LegalPatch depth)) :
    EulerPatchFactor (X.product Y) X where
  toMorphism := X.productLeftMorphism Y
  surjective depth left := by
    let right := (hright depth).some
    refine
      ⟨⟨(left.1, right.1), left.2, right.2⟩, ?_⟩
    rfl

/-- Left projection as a global factor when the right carrier is complete. -/
def productLeftGlobalFactor
    (right : Y.Branch) :
    GlobalEulerFactor (X.product Y) X where
  toMorphism := X.productLeftMorphism Y
  branchSurjective left :=
    ⟨X.productBranch Y left right, by
      cases left
      rfl⟩

end EulerPatchSystem

/--
A direct product with two genuinely visible factors is not projectively
indecomposable.  This is the formal exclusion of a hidden auxiliary product.
-/
theorem product_not_projectivelyIndecomposable
    (X Y : EulerPatchSystem)
    (hleft : ∀ depth : ℕ, Nonempty (X.LegalPatch depth))
    (hright : ∀ depth : ℕ, Nonempty (Y.LegalPatch depth))
    (hleftVisible :
      ∃ depth : ℕ, ∃ p q : X.LegalPatch depth, p ≠ q)
    (hrightVisible :
      ∃ depth : ℕ, ∃ p q : Y.LegalPatch depth, p ≠ q) :
    ¬ ProjectivelyIndecomposable (X.product Y) := by
  intro hprime
  let factor := X.productLeftFactor Y hright
  rcases hprime X factor with htrivial | hfaithful
  · obtain ⟨depth, p, q, hpq⟩ := hleftVisible
    exact hpq ((htrivial depth).allEq p q)
  · obtain ⟨depth, p, q, hpq⟩ := hrightVisible
    let left := (hleft depth).some
    let productP : (X.product Y).LegalPatch depth :=
      ⟨(left.1, p.1), left.2, p.2⟩
    let productQ : (X.product Y).LegalPatch depth :=
      ⟨(left.1, q.1), left.2, q.2⟩
    have hmapped :
        factor.toMorphism.map depth productP =
          factor.toMorphism.map depth productQ := rfl
    have heq := hfaithful depth hmapped
    have hrightEq :
        p = q := by
      apply Subtype.ext
      exact congrArg (fun patch => patch.2)
        (congrArg Subtype.val heq)
    exact hpq hrightEq

/--
A product with two distinguishable completed factors is not globally
indecomposable.
-/
theorem product_not_globallyIndecomposable
    (X Y : EulerPatchSystem)
    (left₀ left₁ : X.Branch)
    (right₀ right₁ : Y.Branch)
    (hleft : left₀ ≠ left₁)
    (hright : right₀ ≠ right₁) :
    ¬ GloballyIndecomposable (X.product Y) := by
  intro hprime
  let factor := X.productLeftGlobalFactor Y right₀
  rcases hprime X factor with htrivial | hfaithful
  · exact hleft ((htrivial.allEq left₀ left₁))
  · let product₀ := X.productBranch Y left₀ right₀
    let product₁ := X.productBranch Y left₀ right₁
    have hmapped :
        factor.toMorphism.mapBranch product₀ =
          factor.toMorphism.mapBranch product₁ := by
      rfl
    have heq := hfaithful hmapped
    have hrightEq : right₀ = right₁ := by
      have projected :=
        congrArg
          (fun branch : (X.product Y).Branch =>
            X.productBranchRight Y branch)
          heq
      change
        X.productBranchRight Y (X.productBranch Y left₀ right₀) =
          X.productBranchRight Y (X.productBranch Y left₀ right₁)
        at projected
      simpa only
        [EulerPatchSystem.productBranchRight_productBranch]
        using projected
    exact hright hrightEq

end EEPRH
