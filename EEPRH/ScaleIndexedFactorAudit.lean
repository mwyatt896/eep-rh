import EEPRH.ScaleIndexedEEP
import EEPRH.IntrinsicIndecomposable

/-!
# The semantic-value factor of scale-indexed EEP arithmetic

This file audits a compatibility condition that matters when the abstract
`CompleteEEP` interface is instantiated by an actual tiling hull.

Every `ScaleIndexedEEPArithmetic X` canonically defines a projective factor
from legal geometric patches to their finite semantic values.  Consequently,
the very strong predicate `ProjectivelyIndecomposable X` forces a dichotomy:

* every semantic value system is trivial; or
* the semantic value map is injective at every depth.

In particular, a nontrivial arithmetic quotient with two distinct geometric
representatives in one fibre is incompatible with
`ProjectivelyIndecomposable`.  This is not a defect in the arithmetic.  It
shows that "not an independent product decoration" must not be formalized as
"has no nontrivial quotient whatsoever".
-/

namespace EEPRH

open EulerPatchSystem

namespace ScaleIndexedEEPArithmetic

variable {X : EulerPatchSystem}

/-- The inverse system consisting only of the finite semantic values. -/
def valueSystem (E : ScaleIndexedEEPArithmetic X) : EulerPatchSystem where
  Patch depth := E.Value depth
  Legal _ := True
  project hio value := E.semanticProject hio value
  project_refl value := E.semanticProject_refl value
  project_trans him hmo value :=
    E.semanticProject_trans him hmo value
  project_legal _ _ _ := trivial

/-- Reading the semantic value is a projective local morphism. -/
def valueMorphism
    (E : ScaleIndexedEEPArithmetic X) :
    EulerPatchMorphism X E.valueSystem where
  map depth patch := ⟨E.value depth patch, trivial⟩
  map_project hio patch := by
    apply Subtype.ext
    exact (E.value_project hio patch).symm

/-- Surjectivity is exactly the `represents` field of the arithmetic. -/
theorem valueMorphism_surjective
    (E : ScaleIndexedEEPArithmetic X) :
    E.valueMorphism.Surjective := by
  intro depth target
  obtain ⟨patch, hpatch⟩ := E.represents depth target.1
  refine ⟨patch, ?_⟩
  apply Subtype.ext
  exact hpatch

/-- The semantic-value map is therefore a canonical projective factor. -/
def valueFactor
    (E : ScaleIndexedEEPArithmetic X) :
    EulerPatchFactor X E.valueSystem where
  toMorphism := E.valueMorphism
  surjective := E.valueMorphism_surjective

/-- At least one finite scale contains two distinguishable semantic values. -/
def ValueVisible (E : ScaleIndexedEEPArithmetic X) : Prop :=
  ∃ depth : ℕ, ∃ a b : E.Value depth, a ≠ b

/--
At some finite scale, two different legal geometric representatives have the
same semantic value.
-/
def ValueCollision (E : ScaleIndexedEEPArithmetic X) : Prop :=
  ∃ depth : ℕ, ∃ p q : X.LegalPatch depth,
    p ≠ q ∧ E.value depth p = E.value depth q

/--
A nontrivial semantic quotient with a nontrivial fibre rules out the current
`ProjectivelyIndecomposable` predicate.
-/
theorem not_projectivelyIndecomposable_of_value_collision
    (E : ScaleIndexedEEPArithmetic X)
    (hvisible : E.ValueVisible)
    (hcollision : E.ValueCollision) :
    ¬ ProjectivelyIndecomposable X := by
  intro hindecomposable
  rcases hindecomposable E.valueSystem E.valueFactor with
    htrivial | hfaithful
  · obtain ⟨depth, a, b, hab⟩ := hvisible
    let pa : E.valueSystem.LegalPatch depth := ⟨a, trivial⟩
    let pb : E.valueSystem.LegalPatch depth := ⟨b, trivial⟩
    have hp : pa = pb := (htrivial depth).allEq pa pb
    exact hab (congrArg Subtype.val hp)
  · obtain ⟨depth, p, q, hpq, hvalue⟩ := hcollision
    have hmapped :
        E.valueMorphism.map depth p =
          E.valueMorphism.map depth q := by
      apply Subtype.ext
      exact hvalue
    exact hpq (hfaithful depth hmapped)

/--
Equivalent positive formulation: on an indecomposable carrier, every visible
semantic quotient must encode the entire legal patch injectively at every
depth.
-/
theorem value_injective_of_projectivelyIndecomposable
    (E : ScaleIndexedEEPArithmetic X)
    (hindecomposable : ProjectivelyIndecomposable X)
    (hvisible : E.ValueVisible) :
    ∀ depth : ℕ, Function.Injective (E.value depth) := by
  rcases hindecomposable E.valueSystem E.valueFactor with
    htrivial | hfaithful
  · obtain ⟨depth, a, b, hab⟩ := hvisible
    let pa : E.valueSystem.LegalPatch depth := ⟨a, trivial⟩
    let pb : E.valueSystem.LegalPatch depth := ⟨b, trivial⟩
    have hp : pa = pb := (htrivial depth).allEq pa pb
    exact False.elim (hab (congrArg Subtype.val hp))
  · intro depth p q hpq
    apply hfaithful depth
    apply Subtype.ext
    exact hpq

end ScaleIndexedEEPArithmetic

/--
A projective presentation of the carrier as its semantic-value tower times an
independent auxiliary patch tower.

The equation `value_left` is the essential compatibility: under the proposed
product chart, the left coordinate is exactly the arithmetic value already
read by `E`.  Thus a visible `Z` is genuinely an independent decoration, not
merely another quotient of the same Hat hierarchy.
-/
structure ArithmeticProductPresentation
    {X : EulerPatchSystem}
    (E : ScaleIndexedEEPArithmetic X)
    (Z : EulerPatchSystem) where
  equiv : EulerPatchEquiv X (E.valueSystem.product Z)
  value_left :
    ∀ (depth : ℕ) (patch : X.LegalPatch depth),
      (equiv.patchEquiv depth patch).1.1 =
        E.value depth patch

/-- An auxiliary tower has actual finite information at some scale. -/
def AuxiliaryVisible (Z : EulerPatchSystem) : Prop :=
  ∃ depth : ℕ, ∃ p q : Z.LegalPatch depth, p ≠ q

/--
The arithmetic is native when the carrier cannot be split projectively into
the semantic-value tower and a visible independent auxiliary tower.

Unlike `ProjectivelyIndecomposable`, this deliberately permits genuine
semantic quotients with nontrivial fibres.  It excludes exactly the direct
`arithmetic × unrelated geometry` presentation that the intrinsic EEP
definition was intended to rule out.
-/
def ScaleIndexedEEPArithmetic.ArithmeticNative
    {X : EulerPatchSystem}
    (E : ScaleIndexedEEPArithmetic X) : Prop :=
  ∀ (Z : EulerPatchSystem),
    ArithmeticProductPresentation E Z →
      ¬ AuxiliaryVisible Z

end EEPRH
