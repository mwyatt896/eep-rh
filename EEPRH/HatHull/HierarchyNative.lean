import EEPRH.HatHull.HierarchyArithmetic
import EEPRH.ScaleIndexedFactorAudit

/-!
# Native arithmetic of the source-visible Hat hierarchy

The hierarchy residue arithmetic is not a direct product of its semantic
series and an independent visible patch tower.  The obstruction already
appears at depth one.

For a product presentation, every semantic fibre would be equivalent to the
same auxiliary legal-patch type.  The exact Hat substitution inventory gives
12 hierarchy steps of residue zero and 10 hierarchy steps of residue one.
Those unequal fibres rule out the product presentation.
-/

namespace EEPRH

open EulerPatchSystem

namespace ScaleIndexedEEPArithmetic

variable {X : EulerPatchSystem}

/-- The finite geometric fibre above one scale-indexed semantic value. -/
def ValueFiber
    (E : ScaleIndexedEEPArithmetic X)
    (depth : ℕ)
    (value : E.Value depth) : Type :=
  {patch : X.LegalPatch depth // E.value depth patch = value}

/--
Under an arithmetic product presentation, every semantic fibre is exactly
one copy of the auxiliary legal-patch type.
-/
noncomputable def valueFiberEquivAuxiliary
    (E : ScaleIndexedEEPArithmetic X)
    (Z : EulerPatchSystem)
    (presentation : ArithmeticProductPresentation E Z)
    (depth : ℕ)
    (value : E.Value depth) :
    E.ValueFiber depth value ≃ Z.LegalPatch depth := by
  let forward : E.ValueFiber depth value → Z.LegalPatch depth :=
    fun patch =>
      ⟨(presentation.equiv.patchEquiv depth patch.1).1.2,
        (presentation.equiv.patchEquiv depth patch.1).2.2⟩
  have hinjective : Function.Injective forward := by
    intro left right heq
    apply Subtype.ext
    apply (presentation.equiv.patchEquiv depth).injective
    apply Subtype.ext
    apply Prod.ext
    · exact
        (presentation.value_left depth left.1).trans
          (left.2.trans
            (right.2.symm.trans
              (presentation.value_left depth right.1).symm))
    · exact congrArg Subtype.val heq
  have hsurjective : Function.Surjective forward := by
    intro auxiliary
    let target :
        (E.valueSystem.product Z).LegalPatch depth :=
      ⟨(value, auxiliary.1), trivial, auxiliary.2⟩
    let patch : X.LegalPatch depth :=
      (presentation.equiv.patchEquiv depth).symm target
    have hvalue : E.value depth patch = value := by
      have happly :
          presentation.equiv.patchEquiv depth patch = target := by
        exact Equiv.apply_symm_apply
          (presentation.equiv.patchEquiv depth) target
      exact
        (presentation.value_left depth patch).symm.trans
          (congrArg (fun result => result.1.1) happly)
    refine ⟨⟨patch, hvalue⟩, ?_⟩
    apply Subtype.ext
    change
      (presentation.equiv.patchEquiv depth patch).1.2 =
        auxiliary.1
    change
      ((presentation.equiv.patchEquiv depth)
        ((presentation.equiv.patchEquiv depth).symm target)).1.2 =
        auxiliary.1
    rw [Equiv.apply_symm_apply]
  exact Equiv.ofBijective forward ⟨hinjective, hsurjective⟩

end ScaleIndexedEEPArithmetic

namespace HatHull

open MetaTile

/-- The all-zero one-coefficient semantic series. -/
def zeroSeriesOne : SeriesValue 1 :=
  fun _ => 0

/-- The all-one one-coefficient semantic series. -/
def oneSeriesOne : SeriesValue 1 :=
  fun _ => 1

/-- One hierarchy-step fibre above a binary residue. -/
def StepFiber (coefficient : ZMod 2) : Type :=
  {step : HierarchyStep // stepCoefficient step = coefficient}

instance stepFiberDecidablePred (coefficient : ZMod 2) :
    DecidablePred
      (fun step : HierarchyStep =>
        stepCoefficient step = coefficient) :=
  fun _ => inferInstance

instance stepFiberFintype (coefficient : ZMod 2) :
    Fintype (StepFiber coefficient) :=
  Fintype.subtype
    (Finset.univ.filter
      (fun step : HierarchyStep =>
        stepCoefficient step = coefficient))
    (by
      intro step
      simp)

/-- Every depth-one prefix is legal because it has no consecutive pair. -/
theorem prefixLegal_one (path : HierarchyPrefix 1) :
    PrefixLegal path := by
  intro index hasNext
  omega

/-- A depth-one semantic fibre is exactly the corresponding step fibre. -/
def valueFiberOneEquivStepFiber
    (coefficient : ZMod 2) :
    hierarchySeriesArithmetic.ValueFiber 1 (fun _ => coefficient) ≃
      StepFiber coefficient where
  toFun patch :=
    ⟨patch.1.1 0,
      by
        simpa [hierarchySeriesArithmetic, decodePrefix,
          stepCoefficient] using
          congrFun patch.2 0⟩
  invFun step :=
    ⟨⟨fun _ => step.1, prefixLegal_one _⟩,
      by
        funext index
        simpa [hierarchySeriesArithmetic, decodePrefix,
          stepCoefficient] using step.2⟩
  left_inv patch := by
    apply Subtype.ext
    apply Subtype.ext
    funext index
    exact congrArg patch.1.1 (Subsingleton.elim 0 index)
  right_inv step := by
    apply Subtype.ext
    rfl

/-- Exact depth-one residue-zero fibre size from the published inventories. -/
theorem card_zeroSeriesOne_fibre :
    Fintype.card (StepFiber 0) =
      12 := by
  decide

/-- Exact depth-one residue-one fibre size from the published inventories. -/
theorem card_oneSeriesOne_fibre :
    Fintype.card (StepFiber 1) =
      10 := by
  decide

/--
No projective chart can split the hierarchy residue arithmetic as its
semantic series times an independent auxiliary tower.
-/
theorem no_hierarchy_arithmetic_product_presentation
    (Z : EulerPatchSystem)
    (presentation :
      ArithmeticProductPresentation hierarchySeriesArithmetic Z) :
    False := by
  let zeroEquiv :=
    hierarchySeriesArithmetic.valueFiberEquivAuxiliary
      Z presentation 1 zeroSeriesOne
  let oneEquiv :=
    hierarchySeriesArithmetic.valueFiberEquivAuxiliary
      Z presentation 1 oneSeriesOne
  let stepEquiv :
      StepFiber 0 ≃ StepFiber 1 :=
    (valueFiberOneEquivStepFiber 0).symm |>.trans
      (zeroEquiv.trans (oneEquiv.symm.trans
        (valueFiberOneEquivStepFiber 1)))
  have hcard :
      Fintype.card (StepFiber 0) =
        Fintype.card (StepFiber 1) :=
    Fintype.card_congr stepEquiv
  rw [card_zeroSeriesOne_fibre, card_oneSeriesOne_fibre] at hcard
  omega

/-- The constructed Hat hierarchy arithmetic satisfies `ArithmeticNative`. -/
theorem hierarchySeriesArithmetic_native :
    hierarchySeriesArithmetic.ArithmeticNative := by
  intro Z presentation
  exact False.elim
    (no_hierarchy_arithmetic_product_presentation Z presentation)

end HatHull
end EEPRH
