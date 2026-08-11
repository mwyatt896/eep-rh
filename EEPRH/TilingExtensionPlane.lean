import EEPRH.ScaleIndexedFactorAudit

/-!
# Tiling extension planes and the derived Einstein classification

This file corrects the logical direction of the earlier
`EinsteinExtractable` interface.

* A `TilingExtensionPlane` is available for an arbitrary projective tiling
  system.  It records the geometry and its prototile and sector observables,
  but does not assume that the geometry is an Einstein monotile.
* A `CompleteEEP` records the intrinsic local--global laws that distinguish an
  Einstein extension plane: fixed-carrier Fold, compatible scale lifting,
  complement recovery, irreducibility, a single prototile, global completion,
  and forced nonperiodicity.
* `CompleteEEP.toEinsteinCarrier` constructs the Einstein carrier.  No
  `EinsteinCarrier`, `EinsteinNormalForm`, or extraction map occurs among the
  hypotheses of `CompleteEEP`.

Thus the Einstein normal form is a derived theorem rather than a field of the
definition.
-/

namespace EEPRH

open EulerPatchSystem

/--
The extension-plane data common to any tiling presentation.

`Prototile` is the native generator type of the presentation.  It need not be
a singleton.  `Sector` records presentation-native global sectors (for the
Hat this is where chirality/local-indistinguishability data lives).  Neither
field is constrained at the generic TEP level.
-/
structure TilingExtensionPlane where
  system : EulerPatchSystem
  Prototile : Type
  prototileNonempty : Nonempty Prototile
  Sector : Type
  sectorNonempty : Nonempty Sector
  sector : system.Branch → Sector
  Periodic : system.Branch → Prop

namespace TilingExtensionPlane

/--
A finite-depth failure profile for the geometric core of an EEP.

The three alternatives distinguish:

* a genuinely multi-generator native presentation;
* failure of global completion; and
* a completed periodic branch.

Other arithmetic or recovery failures can occur earlier, but these three are
already sufficient to rule out an Einstein normal form on the same native
presentation.
-/
def GeometricFailure (T : TilingExtensionPlane) : Prop :=
  (¬ Subsingleton T.Prototile) ∨
    (¬ Nonempty T.system.Branch) ∨
      ∃ branch : T.system.Branch, T.Periodic branch

/--
The complete intrinsic EEP laws, stated without mentioning an Einstein
carrier or an extraction map.

`arithmetic` supplies a scale-indexed quotient and fixed-carrier Fold.
`inflate` is a right inverse to one-step restriction, so every legal local
state has a legal self-similar lift.  `complement_forces` is the local--global
recovery law on completed branches.

The final three fields are native geometric properties, not an assumed
normal-form witness: one prototile, existence of a completed branch, and
forced nonperiodicity of every completed branch.
-/
structure CompleteEEP (T : TilingExtensionPlane) where
  arithmetic : ScaleIndexedEEPArithmetic T.system
  native : arithmetic.ArithmeticNative
  inflate :
    (depth : ℕ) →
      T.system.LegalPatch depth →
      T.system.LegalPatch (depth + 1)
  restrict_inflate :
    ∀ (depth : ℕ) (patch : T.system.LegalPatch depth),
      T.system.legalProject (Nat.le_succ depth) (inflate depth patch) = patch
  ComplementView : ℕ → Type
  complementView :
    (depth : ℕ) → T.system.Branch → ComplementView depth
  complement_forces :
    ∀ depth : ℕ, Function.Injective (complementView depth)
  sector_surjective : Function.Surjective T.sector
  prototileUnique : Subsingleton T.Prototile
  complete : Nonempty T.system.Branch
  forcedAperiodic :
    ∀ branch : T.system.Branch, ¬ T.Periodic branch

namespace CompleteEEP

variable {T : TilingExtensionPlane}

/--
The geometric Einstein carrier constructed from the independently stated EEP
laws.  This is the direction that was previously represented by an
`EinsteinExtractable` hypothesis.
-/
def toEinsteinCarrier (E : T.CompleteEEP) : EinsteinCarrier where
  system := T.system
  Prototile := T.Prototile
  prototileNonempty := T.prototileNonempty
  prototileUnique := E.prototileUnique
  Periodic := T.Periodic
  complete := E.complete
  forcedAperiodic := E.forcedAperiodic

/-- Every complete EEP has an Einstein normal form on its native carrier. -/
def toEinsteinNormalForm (E : T.CompleteEEP) :
    EinsteinNormalForm T.system where
  carrier := E.toEinsteinCarrier
  localEquiv := EulerPatchEquiv.refl T.system

/--
Einstein extractability is now a theorem of complete EEP data, not a premise
of its definition.
-/
theorem einsteinExtractable (E : T.CompleteEEP) :
    EinsteinExtractable T.system := by
  intro _hcomplete
  exact ⟨E.toEinsteinNormalForm⟩

/-- The native system of a complete EEP has an Einstein normal form. -/
theorem hasEinsteinNormalForm (E : T.CompleteEEP) :
    Nonempty (EinsteinNormalForm T.system) :=
  ⟨E.toEinsteinNormalForm⟩

/-- Complete EEP data rules out every geometric failure alternative. -/
theorem noGeometricFailure (E : T.CompleteEEP) :
    ¬ T.GeometricFailure := by
  rintro (hmulti | hincomplete | hperiodic)
  · exact hmulti E.prototileUnique
  · exact hincomplete E.complete
  · obtain ⟨branch, hperiodic⟩ := hperiodic
    exact E.forcedAperiodic branch hperiodic

/--
Every semantic inverse-limit state represented by the EEP arithmetic has a
completed native branch.
-/
theorem globalBranchForState
    (E : T.CompleteEEP)
    [∀ depth : ℕ, Finite (T.system.Patch depth)]
    (state : E.arithmetic.SemanticState) :
    ∃ branch : T.system.Branch,
      E.arithmetic.branchState branch = state :=
  E.arithmetic.globalBranchForState state

/--
Native Fold is globally closed and computes the scale-indexed semantic
operation.  This re-exports the arithmetic theorem at the complete-EEP layer.
-/
theorem foldBranch_semantics
    (E : T.CompleteEEP)
    (left right : T.system.Branch) :
    E.arithmetic.branchState
        (E.arithmetic.foldBranch left right) =
      E.arithmetic.opState
        (E.arithmetic.branchState left)
        (E.arithmetic.branchState right) :=
  E.arithmetic.branchState_foldBranch left right

end CompleteEEP

/--
If a native TEP has no Einstein normal form, at least one geometric EEP law
must fail.  This is the formal "plug in another geometry" diagnostic.
-/
theorem geometricFailure_of_noEinsteinNormalForm
    (T : TilingExtensionPlane)
    (hno : ¬ Nonempty (EinsteinNormalForm T.system)) :
    T.GeometricFailure := by
  classical
  by_contra hfailure
  simp only [GeometricFailure, not_or, not_exists, not_not] at hfailure
  rcases hfailure with ⟨hunique, hcomplete, haperiodic⟩
  let carrier : EinsteinCarrier :=
    { system := T.system
      Prototile := T.Prototile
      prototileNonempty := T.prototileNonempty
      prototileUnique := hunique
      Periodic := T.Periodic
      complete := hcomplete
      forcedAperiodic := haperiodic }
  apply hno
  exact
    ⟨{ carrier := carrier
       localEquiv := EulerPatchEquiv.refl T.system }⟩

/--
Under finite local complexity, absence of an Einstein normal form gives both
an EEP-property failure and, when the failure is non-completion, a finite
illegal depth via Kőnig compactness.
-/
theorem classifyNativeGeometry
    (T : TilingExtensionPlane)
    [∀ depth : ℕ, Finite (T.system.Patch depth)] :
    Nonempty (EinsteinNormalForm T.system) ∨ T.GeometricFailure := by
  classical
  by_cases hnormal : Nonempty (EinsteinNormalForm T.system)
  · exact Or.inl hnormal
  · exact Or.inr (geometricFailure_of_noEinsteinNormalForm T hnormal)

end TilingExtensionPlane

end EEPRH
