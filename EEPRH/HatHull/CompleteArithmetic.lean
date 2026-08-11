import EEPRH.HatHull.VerifiedCore

/-!
# The completed intrinsic arithmetic quotient of the Hat hierarchy

The source-visible Hat hierarchy already carries:

* completed legal inverse-limit branches;
* a scale-indexed semantic coordinate;
* a projectively compatible fixed-carrier Fold; and
* a theorem that every coherent semantic coordinate has a legal branch
  representative.

This file packages those results as one canonical completed carrier.  The
carrier is defined as a quotient of *legal completed Hat hierarchy branches*,
not as a product of a tiling with an independent arithmetic register.

Two legal branches represent the same completed arithmetic value exactly when
all of their finite semantic residues agree.  The resulting quotient is
canonically equivalent to the existing inverse-limit `SemanticState`.

This is the algebraic/inverse-limit completion used as the foundation for the
intrinsic analytic development.  It deliberately does not assert the stronger
spatial-complement property of `TilingExtensionPlane.CompleteEEP`.
-/

namespace EEPRH
namespace HatHull

open EulerPatchSystem

/-- Semantic equivalence of two completed legal Hat hierarchy branches. -/
def SameCompleteValue
    (left right : hierarchySystem.Branch) : Prop :=
  hierarchySeriesArithmetic.branchState left =
    hierarchySeriesArithmetic.branchState right

/-- Semantic equivalence is an equivalence relation on legal branches. -/
theorem sameCompleteValue_equivalence :
    Equivalence SameCompleteValue where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The setoid identifying legal branches with the same complete value. -/
def completeValueSetoid : Setoid hierarchySystem.Branch where
  r := SameCompleteValue
  iseqv := sameCompleteValue_equivalence

/--
The canonical completed Hat arithmetic carrier.

Every representative is a legal infinite Hat hierarchy branch.  Quotienting
forgets only which legal representative was used for the same coherent
scale-indexed arithmetic value.
-/
abbrev HatCompleteEEP :=
  Quotient completeValueSetoid

/-- Insert one completed legal Hat hierarchy branch into the quotient. -/
def HatCompleteEEP.ofBranch
    (branch : hierarchySystem.Branch) :
    HatCompleteEEP :=
  Quotient.mk completeValueSetoid branch

/-- Read the coherent inverse-limit semantic coordinate of a completed EEP. -/
def HatCompleteEEP.semantic :
    HatCompleteEEP →
      hierarchySeriesArithmetic.SemanticState :=
  Quotient.lift hierarchySeriesArithmetic.branchState
    (by
      intro left right h
      exact h)

@[simp]
theorem HatCompleteEEP.semantic_ofBranch
    (branch : hierarchySystem.Branch) :
    (HatCompleteEEP.ofBranch branch).semantic =
      hierarchySeriesArithmetic.branchState branch :=
  rfl

/--
The canonical legal Hat branch representing one coherent semantic state.

At each hierarchy depth the semantic prefix is encoded by legal `H`-inside-`H`
child slots.  Projective compatibility of the state is exactly what makes
these finite encodings one global branch.
-/
def branchForSemantic
    (state : hierarchySeriesArithmetic.SemanticState) :
    hierarchySystem.Branch where
  patch depth :=
    encodeSeries
      (show SeriesValue depth from state.value depth)
  projective := by
    intro inner outer hio
    rw [encode_restrict]
    congr 1
    exact state.projective hio

/-- Reading the canonical branch returns the state used to construct it. -/
@[simp]
theorem branchState_branchForSemantic
    (state : hierarchySeriesArithmetic.SemanticState) :
    hierarchySeriesArithmetic.branchState
        (branchForSemantic state) =
      state := by
  apply ScaleIndexedEEPArithmetic.SemanticState.ext
  funext depth
  exact decode_encode (state.value depth)

/--
Every coherent inverse-limit semantic coordinate is represented by a legal
completed Hat hierarchy branch.
-/
theorem semantic_surjective :
    Function.Surjective HatCompleteEEP.semantic := by
  intro state
  exact
    ⟨HatCompleteEEP.ofBranch (branchForSemantic state),
      branchState_branchForSemantic state⟩

/-- Two completed EEP values are equal when their semantic states agree. -/
theorem HatCompleteEEP.semantic_injective :
    Function.Injective HatCompleteEEP.semantic := by
  intro left right h
  induction left using Quotient.inductionOn with
  | _ leftBranch =>
      induction right using Quotient.inductionOn with
      | _ rightBranch =>
          apply Quotient.sound
          exact h

/--
The legal-branch quotient and the coherent inverse-limit semantic-state
presentation are canonically equivalent.
-/
def completeEEPEquivSemantic :
    HatCompleteEEP ≃
      hierarchySeriesArithmetic.SemanticState where
  toFun := HatCompleteEEP.semantic
  invFun := fun state =>
    HatCompleteEEP.ofBranch (branchForSemantic state)
  left_inv value :=
    HatCompleteEEP.semantic_injective
      (branchState_branchForSemantic value.semantic)
  right_inv := branchState_branchForSemantic

/--
Native fixed-carrier Fold descends from legal completed Hat branches to the
completed quotient.
-/
def HatCompleteEEP.fold
    (left right : HatCompleteEEP) :
    HatCompleteEEP :=
  Quotient.liftOn₂ left right
    (fun leftBranch rightBranch =>
      HatCompleteEEP.ofBranch
        (hierarchySeriesArithmetic.foldBranch
          leftBranch rightBranch))
    (by
      intro left right left' right' hleft hright
      apply Quotient.sound
      change SameCompleteValue left left' at hleft
      change SameCompleteValue right right' at hright
      change
        SameCompleteValue
          (hierarchySeriesArithmetic.foldBranch left right)
          (hierarchySeriesArithmetic.foldBranch left' right')
      unfold SameCompleteValue
      rw [ScaleIndexedEEPArithmetic.branchState_foldBranch]
      rw [ScaleIndexedEEPArithmetic.branchState_foldBranch]
      exact congrArg₂ hierarchySeriesArithmetic.opState hleft hright)

/-- Completed Fold computes pointwise inverse-limit multiplication. -/
theorem HatCompleteEEP.semantic_fold
    (left right : HatCompleteEEP) :
    (left.fold right).semantic =
      hierarchySeriesArithmetic.opState
        left.semantic right.semantic := by
  induction left using Quotient.inductionOn with
  | _ leftBranch =>
      induction right using Quotient.inductionOn with
      | _ rightBranch =>
          exact
            ScaleIndexedEEPArithmetic.branchState_foldBranch
              hierarchySeriesArithmetic leftBranch rightBranch

/--
Every completed Fold result still has a legal global Hat hierarchy
representative.  This is immediate from the quotient construction, but the
explicit theorem is useful at later analytic interfaces.
-/
theorem HatCompleteEEP.fold_has_legal_representative
    (left right : HatCompleteEEP) :
    ∃ branch : hierarchySystem.Branch,
      HatCompleteEEP.ofBranch branch = left.fold right := by
  induction left using Quotient.inductionOn with
  | _ leftBranch =>
      induction right using Quotient.inductionOn with
      | _ rightBranch =>
          exact
            ⟨hierarchySeriesArithmetic.foldBranch
                leftBranch rightBranch,
              rfl⟩

/-- Every completed EEP value has at least one legal global representative. -/
theorem HatCompleteEEP.exists_legal_representative
    (value : HatCompleteEEP) :
    ∃ branch : hierarchySystem.Branch,
      HatCompleteEEP.ofBranch branch = value := by
  induction value using Quotient.inductionOn with
  | _ branch => exact ⟨branch, rfl⟩

/-- The verified zero-argument source core underlying this completed carrier. -/
theorem completeEEPSourceCore : VerifiedEEPSourceCore :=
  hatVerifiedEEPSourceCore

end HatHull
end EEPRH
