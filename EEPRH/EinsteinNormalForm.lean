import EEPRH.EulerCompletion

/-!
# Einstein normal forms for Euler patch systems

This file formalizes the presentation-invariant part of the proposed
classification.

An `EulerPatchEquiv` is a depthwise equivalence of legal finite patches that
commutes with every restriction map.  It therefore induces an equivalence of
global branches and preserves global Euler completion.

An `EinsteinCarrier` records the additional geometric facts that its
presentation has one prototile, has a global branch, and admits no periodic
global branch.  The theorem `complete_iff_hasEinsteinNormalForm` proves the
classification once an explicit carrier-extraction construction is supplied.
It deliberately does not manufacture that construction from its desired
conclusion.
-/

namespace EEPRH

open EulerPatchSystem

/--
A finite-depth, projective equivalence of two Euler patch systems.
This is the abstract local-equivalence/MLD interface used by the
classification theorem.
-/
structure EulerPatchEquiv (X Y : EulerPatchSystem) where
  patchEquiv :
    (depth : ℕ) → X.LegalPatch depth ≃ Y.LegalPatch depth
  map_project :
    ∀ {inner outer : ℕ}
      (hio : inner ≤ outer)
      (p : X.LegalPatch outer),
      Y.legalProject hio (patchEquiv outer p) =
        patchEquiv inner (X.legalProject hio p)

namespace EulerPatchEquiv

variable {X Y Z : EulerPatchSystem}

/-- The identity local equivalence. -/
def refl (X : EulerPatchSystem) : EulerPatchEquiv X X where
  patchEquiv _ := Equiv.refl _
  map_project _ _ := rfl

/-- Reverse a local equivalence. -/
def symm (e : EulerPatchEquiv X Y) : EulerPatchEquiv Y X where
  patchEquiv depth := (e.patchEquiv depth).symm
  map_project hio p := by
    apply (e.patchEquiv _).injective
    simpa using
      (e.map_project hio ((e.patchEquiv _).symm p)).symm

/-- Compose local equivalences. -/
def trans
    (eXY : EulerPatchEquiv X Y)
    (eYZ : EulerPatchEquiv Y Z) :
    EulerPatchEquiv X Z where
  patchEquiv depth :=
    (eXY.patchEquiv depth).trans (eYZ.patchEquiv depth)
  map_project hio p := by
    change
      Z.legalProject hio
          (eYZ.patchEquiv _ (eXY.patchEquiv _ p)) =
        eYZ.patchEquiv _
          (eXY.patchEquiv _ (X.legalProject hio p))
    rw [eYZ.map_project, eXY.map_project]

/-- Map a coherent global branch through a local equivalence. -/
def mapBranch
    (e : EulerPatchEquiv X Y)
    (branch : X.Branch) :
    Y.Branch where
  patch depth := e.patchEquiv depth (branch.patch depth)
  projective hio := by
    rw [e.map_project, branch.projective]

/-- Local equivalence induces an equivalence of global Euler branches. -/
def branchEquiv (e : EulerPatchEquiv X Y) :
    X.Branch ≃ Y.Branch where
  toFun := e.mapBranch
  invFun := e.symm.mapBranch
  left_inv branch := by
    cases branch with
    | mk patch projective =>
      simp [mapBranch, symm]
  right_inv branch := by
    cases branch with
    | mk patch projective =>
      simp [mapBranch, symm]

/-- Global completion is invariant under projective local equivalence. -/
theorem branch_nonempty_iff (e : EulerPatchEquiv X Y) :
    Nonempty X.Branch ↔ Nonempty Y.Branch :=
  Equiv.nonempty_congr e.branchEquiv

end EulerPatchEquiv

/--
An abstract Einstein carrier: one prototile, at least one completed global
state, and forced aperiodicity of every completed state.

`Periodic` is left abstract because its concrete definition depends on the
translation action of the geometric realization.
-/
structure EinsteinCarrier where
  system : EulerPatchSystem
  Prototile : Type
  prototileNonempty : Nonempty Prototile
  prototileUnique : Subsingleton Prototile
  Periodic : system.Branch → Prop
  complete : Nonempty system.Branch
  forcedAperiodic :
    ∀ branch : system.Branch, ¬ Periodic branch

/-- A system has an Einstein normal form when it is locally/projectively
equivalent to an Einstein carrier. -/
structure EinsteinNormalForm (X : EulerPatchSystem) where
  carrier : EinsteinCarrier
  localEquiv : EulerPatchEquiv X carrier.system

/-- An Einstein normal form always supplies global Euler completion. -/
theorem complete_of_hasEinsteinNormalForm
    {X : EulerPatchSystem}
    (normal : EinsteinNormalForm X) :
    Nonempty X.Branch :=
  normal.localEquiv.branch_nonempty_iff.mpr normal.carrier.complete

/--
The exact carrier-extraction obligation.  It turns a completed global system
into a locally equivalent one-prototile, forced-aperiodic realization.
-/
def EinsteinExtractable (X : EulerPatchSystem) : Prop :=
  Nonempty X.Branch → Nonempty (EinsteinNormalForm X)

/--
Universal classification, conditional only on the explicit geometric
carrier-extraction theorem for the system under consideration.
-/
theorem complete_iff_hasEinsteinNormalForm
    {X : EulerPatchSystem}
    (hextract : EinsteinExtractable X) :
    Nonempty X.Branch ↔ Nonempty (EinsteinNormalForm X) := by
  constructor
  · exact hextract
  · rintro ⟨normal⟩
    exact complete_of_hasEinsteinNormalForm normal

/--
A finite system that lacks an Einstein normal form cannot be globally
complete once carrier extraction is available.
-/
theorem no_branch_of_no_Einstein_normal_form
    {X : EulerPatchSystem}
    (hextract : EinsteinExtractable X)
    (hnoNormal : ¬ Nonempty (EinsteinNormalForm X)) :
    ¬ Nonempty X.Branch := by
  intro hbranch
  exact hnoNormal (hextract hbranch)

/--
Combining carrier extraction with finite Kőnig compactness: failure to have
an Einstein normal form is witnessed at a finite hierarchy depth.
-/
theorem finite_obstruction_of_no_Einstein_normal_form
    {X : EulerPatchSystem}
    [∀ depth : ℕ, Finite (X.Patch depth)]
    (hextract : EinsteinExtractable X)
    (hnoNormal : ¬ Nonempty (EinsteinNormalForm X)) :
    ∃ depth : ℕ, ¬ ∃ p : X.Patch depth, X.Legal p :=
  X.finite_obstruction_of_no_branch
    (no_branch_of_no_Einstein_normal_form hextract hnoNormal)

/--
The abstract classification dichotomy: under finite local complexity and
carrier extraction, a system either has an Einstein normal form or fails at
some finite Euler depth.
-/
theorem Einstein_normal_form_or_finite_obstruction
    (X : EulerPatchSystem)
    [∀ depth : ℕ, Finite (X.Patch depth)]
    (hextract : EinsteinExtractable X) :
    Nonempty (EinsteinNormalForm X) ∨
      ∃ depth : ℕ, ¬ ∃ p : X.Patch depth, X.Legal p := by
  by_cases hnormal : Nonempty (EinsteinNormalForm X)
  · exact Or.inl hnormal
  · exact Or.inr
      (finite_obstruction_of_no_Einstein_normal_form
        hextract hnormal)

end EEPRH
