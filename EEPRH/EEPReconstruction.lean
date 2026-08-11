import EEPRH.UniversalityBoundary

/-!
# Reconstruction from an intrinsic Einstein skeleton

The arithmetic equations do not determine the hull.  The additional
geometry-specific datum supplied by a genuine Einstein extension plane is a
surjective local map to its canonical Einstein skeleton.

This is weaker than assuming the desired normal form: the factor may initially
have large hidden fibres.  Projective indecomposability proves that every such
nontrivial factor is faithful.  Surjectivity plus faithfulness then constructs
the local equivalence.

Combining this reconstruction with finite Kőnig compactness gives the exact
normal-form-or-finite-obstruction theorem.
-/

namespace EEPRH

open EulerPatchSystem

/--
A nontrivial projective factor of an indecomposable carrier is an equivalent
presentation.  This is the abstract reconstruction theorem.
-/
theorem reconstruct_from_nontrivial_factor
    {X H : EulerPatchSystem}
    (hindecomposable : ProjectivelyIndecomposable X)
    (factor : EulerPatchFactor X H)
    (hnontrivial : ¬ ProjectivelyTrivial H) :
    Nonempty (EulerPatchEquiv X H) := by
  rcases hindecomposable H factor with htrivial | hfaithful
  · exact False.elim (hnontrivial htrivial)
  · exact ⟨factor.toEquiv hfaithful⟩

/--
Branch-level counterpart: a non-singleton global factor of a globally
indecomposable carrier is bijective on completed states.
-/
theorem reconstruct_global_branches_from_factor
    {X H : EulerPatchSystem}
    (hindecomposable : GloballyIndecomposable X)
    (factor : GlobalEulerFactor X H)
    (hnontrivial : ¬ Subsingleton H.Branch) :
    Function.Bijective factor.toMorphism.mapBranch := by
  refine ⟨?_, factor.branchSurjective⟩
  rcases hindecomposable H factor with htrivial | hfaithful
  · exact False.elim (hnontrivial htrivial)
  · exact hfaithful

/--
The geometry-specific extraction obligation.

It asks only for a surjective local factor from a completed candidate to the
canonical Einstein skeleton, not for an inverse or an equivalence.
-/
def EinsteinSkeletonExtractable
    (X H : EulerPatchSystem) : Prop :=
  Nonempty X.Branch →
    Nonempty (EulerPatchFactor X H)

/--
The two inseparable halves of full EEP arithmetic.

`localArithmetic` is the finite-patch quotient and Fold algebra.
`globalArithmetic` is the coherent inverse-limit law that exposes the
canonical Einstein skeleton whenever the carrier completes.
-/
structure FullEEPArithmetic
    (X H : EulerPatchSystem)
    (A : Type)
    [Semiring A] where
  localArithmetic : IntrinsicEEPRing X A
  globalArithmetic : EinsteinSkeletonExtractable X H

/-- A candidate reduces to the canonical Einstein skeleton when it has a
surjective projective local factor onto that skeleton. -/
def ReducesToEinsteinSkeleton
    (X H : EulerPatchSystem) : Prop :=
  Nonempty (EulerPatchFactor X H)

/--
The exact universal "reduces or fails" theorem.  It requires only skeleton
extraction from completed candidates; it does not require absence of auxiliary
fibres.
-/
theorem reduces_or_finiteObstruction
    {X H : EulerPatchSystem}
    [∀ depth : ℕ, Finite (X.Patch depth)]
    (hextract : EinsteinSkeletonExtractable X H) :
    ReducesToEinsteinSkeleton X H ∨
      ∃ depth : ℕ, ¬ ∃ p : X.Patch depth, X.Legal p := by
  by_cases hcomplete : Nonempty X.Branch
  · exact Or.inl (hextract hcomplete)
  · exact Or.inr
      (X.finite_obstruction_of_no_branch hcomplete)

/--
Full EEP arithmetic—local and global—implies reduction to the Einstein
skeleton or a finite obstruction.
-/
theorem FullEEPArithmetic.reduces_or_finiteObstruction
    {X H : EulerPatchSystem}
    {A : Type}
    [Semiring A]
    [∀ depth : ℕ, Finite (X.Patch depth)]
    (E : FullEEPArithmetic X H A) :
    ReducesToEinsteinSkeleton X H ∨
      ∃ depth : ℕ, ¬ ∃ p : X.Patch depth, X.Legal p :=
  EEPRH.reduces_or_finiteObstruction E.globalArithmetic

/--
Full intrinsic EEP data in the category relevant to universality.

The arithmetic is internal to `X`; `indecomposable` excludes hidden product
or quotient fibres; and `skeletonExtractable` says that a completed state has
the canonical Einstein geometric skeleton.  Crucially, no inverse map is
included.
-/
structure IrreducibleEEPAdmissible
    (X H : EulerPatchSystem)
    (A : Type)
    [Semiring A] where
  arithmetic : IntrinsicEEPRing X A
  indecomposable : ProjectivelyIndecomposable X
  skeletonExtractable : EinsteinSkeletonExtractable X H
  skeletonNontrivial : ¬ ProjectivelyTrivial H

/-- Forget irreducibility while retaining both halves of EEP arithmetic. -/
def IrreducibleEEPAdmissible.toFullEEPArithmetic
    {X H : EulerPatchSystem}
    {A : Type}
    [Semiring A]
    (E : IrreducibleEEPAdmissible X H A) :
    FullEEPArithmetic X H A where
  localArithmetic := E.arithmetic
  globalArithmetic := E.skeletonExtractable

namespace IrreducibleEEPAdmissible

variable {X H : EulerPatchSystem}
variable {A : Type} [Semiring A]

/--
Every completed irreducible EEP-admissible carrier is projectively locally
equivalent to its Einstein skeleton.
-/
theorem reconstruct
    (E : IrreducibleEEPAdmissible X H A)
    (hcomplete : Nonempty X.Branch) :
    Nonempty (EulerPatchEquiv X H) := by
  obtain ⟨factor⟩ := E.skeletonExtractable hcomplete
  exact
    reconstruct_from_nontrivial_factor
      E.indecomposable factor E.skeletonNontrivial

/--
If the canonical skeleton is an Einstein carrier, reconstruction supplies an
Einstein normal form for the candidate.
-/
theorem normalForm
    (E : IrreducibleEEPAdmissible X H A)
    (hat : EinsteinCarrier)
    (hsystem : hat.system = H)
    (hcomplete : Nonempty X.Branch) :
    Nonempty (EinsteinNormalForm X) := by
  obtain ⟨equiv⟩ := E.reconstruct hcomplete
  subst hsystem
  exact ⟨⟨hat, equiv⟩⟩

/--
Universal dichotomy in the irreducible intrinsic category:

* a completed candidate reconstructs to the Einstein skeleton; or
* failure of completion has a finite local obstruction.
-/
theorem normalForm_or_finiteObstruction
    (E : IrreducibleEEPAdmissible X H A)
    [∀ depth : ℕ, Finite (X.Patch depth)]
    (hat : EinsteinCarrier)
    (hsystem : hat.system = H) :
    Nonempty (EinsteinNormalForm X) ∨
      ∃ depth : ℕ, ¬ ∃ p : X.Patch depth, X.Legal p := by
  by_cases hcomplete : Nonempty X.Branch
  · exact Or.inl (E.normalForm hat hsystem hcomplete)
  · exact Or.inr
      (X.finite_obstruction_of_no_branch hcomplete)

/--
At the carrier level, the same dichotomy returns the explicit local
equivalence rather than packaging it as a normal form.
-/
theorem equivalent_or_finiteObstruction
    (E : IrreducibleEEPAdmissible X H A)
    [∀ depth : ℕ, Finite (X.Patch depth)] :
    Nonempty (EulerPatchEquiv X H) ∨
      ∃ depth : ℕ, ¬ ∃ p : X.Patch depth, X.Legal p := by
  by_cases hcomplete : Nonempty X.Branch
  · exact Or.inl (E.reconstruct hcomplete)
  · exact Or.inr
      (X.finite_obstruction_of_no_branch hcomplete)

end IrreducibleEEPAdmissible

end EEPRH
