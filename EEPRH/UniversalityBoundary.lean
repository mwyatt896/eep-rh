import EEPRH.IntrinsicIndecomposable
import EEPRH.CohomologySeparation

/-!
# Exact boundary of the universal-classification argument

This file tests which geometric conclusions follow from the intrinsic
arithmetic interface alone.

The answer is negative in full generality.  Any intrinsic EEP ring can be
lifted to a product with an arbitrary everywhere-inhabited projective carrier;
the arithmetic simply propagates the auxiliary component from the left
input.  All quotient and Fold laws remain exact.

This theorem is useful because it identifies the precise job of
indecomposability: without it, Fold, recovery-by-restriction, and scale
consistency cannot determine Hat cohomology, chirality, or LI sectors.
-/

namespace EEPRH

open EulerPatchSystem

namespace IntrinsicEEPRing

variable {X Y : EulerPatchSystem}
variable {A : Type} [Semiring A]

/-- Lift one fixed-carrier Fold through a product, propagating the auxiliary
component from the left input. -/
def productFold
    (fold :
      (depth : ℕ) →
        X.LegalPatch depth →
        X.LegalPatch depth →
        X.LegalPatch depth)
    (depth : ℕ)
    (left right : (X.product Y).LegalPatch depth) :
    (X.product Y).LegalPatch depth := by
  let xleft : X.LegalPatch depth :=
    ⟨left.1.1, left.2.1⟩
  let xright : X.LegalPatch depth :=
    ⟨right.1.1, right.2.1⟩
  let result := fold depth xleft xright
  exact
    ⟨(result.1, left.1.2), result.2, left.2.2⟩

/--
Arithmetic lifts exactly through an arbitrary inhabited auxiliary projective
carrier.  This construction is intentionally rejected by
`ProjectivelyIndecomposable` and `GloballyIndecomposable`.
-/
noncomputable def productLift
    (E : IntrinsicEEPRing X A)
    (Y : EulerPatchSystem)
    (hy : ∀ depth : ℕ, Nonempty (Y.LegalPatch depth)) :
    IntrinsicEEPRing (X.product Y) A where
  value depth p :=
    E.value depth ⟨p.1.1, p.2.1⟩
  value_project hio p :=
    E.value_project hio ⟨p.1.1, p.2.1⟩
  addFold := productFold E.addFold
  mulFold := productFold E.mulFold
  addFold_project hio left right := by
    apply Subtype.ext
    apply Prod.ext
    · exact
        congrArg Subtype.val
          (E.addFold_project hio
            ⟨left.1.1, left.2.1⟩
            ⟨right.1.1, right.2.1⟩)
    · rfl
  mulFold_project hio left right := by
    apply Subtype.ext
    apply Prod.ext
    · exact
        congrArg Subtype.val
          (E.mulFold_project hio
            ⟨left.1.1, left.2.1⟩
            ⟨right.1.1, right.2.1⟩)
    · rfl
  value_addFold depth left right :=
    E.value_addFold depth
      ⟨left.1.1, left.2.1⟩
      ⟨right.1.1, right.2.1⟩
  value_mulFold depth left right :=
    E.value_mulFold depth
      ⟨left.1.1, left.2.1⟩
      ⟨right.1.1, right.2.1⟩
  represents depth a := by
    obtain ⟨x, hx⟩ := E.represents depth a
    let y := (hy depth).some
    exact
      ⟨⟨(x.1, y.1), x.2, y.2⟩, hx⟩

end IntrinsicEEPRing

/--
The constant semantic tower.  It is a fully scale-consistent arithmetic
carrier for every semiring, demonstrating that arithmetic equations alone do
not imply aperiodic geometry.
-/
def semanticTower (A : Type) : EulerPatchSystem where
  Patch _ := A
  Legal _ := True
  project _ a := a
  project_refl _ := rfl
  project_trans _ _ _ := rfl
  project_legal _ _ _ := trivial

/-- Exact intrinsic semiring arithmetic on the constant semantic tower. -/
def semanticTowerRing
    (A : Type)
    [Semiring A] :
    IntrinsicEEPRing (semanticTower A) A where
  value _ p := p.1
  value_project _ _ := rfl
  addFold _ left right :=
    ⟨(show A from left.1) + (show A from right.1), trivial⟩
  mulFold _ left right :=
    ⟨(show A from left.1) * (show A from right.1), trivial⟩
  addFold_project _ _ _ := rfl
  mulFold_project _ _ _ := rfl
  value_addFold _ _ _ := rfl
  value_mulFold _ _ _ := rfl
  represents _ a := ⟨⟨a, trivial⟩, rfl⟩

/--
Every value of the constant tower has a completed global representative.
This is a non-geometric model of all the present quotient/Fold/scale laws.
-/
def semanticTowerBranch
    {A : Type}
    (a : A) :
    (semanticTower A).Branch where
  patch _ := ⟨a, trivial⟩
  projective _ := rfl

/-- Attach an arbitrary asserted hull profile to the semantic tower. -/
def semanticCohomologicalSystem
    (A : Type)
    (profile : CohomologyProfile)
    (liClasses : ℕ) :
    CohomologicalEulerSystem :=
  ⟨semanticTower A, profile, liClasses⟩

/--
The quotient/Fold/scale interface admits a model at every asserted
cohomological profile and LI-sector count.  Therefore those Hat invariants do
not follow from the arithmetic interface alone.
-/
theorem arithmetic_does_not_determine_hull_invariants
    (A : Type)
    [Semiring A]
    (profile : CohomologyProfile)
    (liClasses : ℕ) :
    Nonempty
      (IntrinsicEEPRing
        (semanticCohomologicalSystem A profile liClasses).system
        A) :=
  ⟨semanticTowerRing A⟩

end EEPRH
