import EEPRH.AnalyticEEP.NativeEEPSourceAddressedConditionalFold
import EEPRH.AnalyticEEP.NativeEulerCAPGradedScaleConnection

/-!
# The graded conditional-Fold EEP 2-cell

The arithmetic roles must not occupy disjoint one-hot slots: both inputs of a
Fold have to be evaluated on the same authenticated completion.  This module
therefore uses the full parent/child-slot fibre for every role and twists it
by the published sixfold orientation.  Arithmetic degree is retained:

* prime, Archimedean, and pole have degree one;
* collar has degree two;
* boundary has degree three.

The orientation characters then multiply exactly with Fold.  Coarsening is
the density-normalized conditional expectation, so the two nonlinear Fold
laws descend with explicit covariance memories.  These are genuine finite
2-cell identities derived before any Xi zero, centeredness, positivity, or
RH assertion.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPGradedConditionalFold2Cell

open scoped BigOperators QuadraticAlgebra
open MetaTile
open CAPSourceDisplacementTable
open NativeEEPSourceAddressedConditionalFold
open NativeEEPRoleLabelledHyperseam
open NativeEulerCAPGradedScaleConnection
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPTileFirst
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Conditional expectation in the native sixth-root coefficient ring -/

/-- Sixth-root coefficient fields on one authenticated Hat child fibre. -/
abbrev XiSlotField (parent : MetaTile) :=
  ChildSlot parent → AP.XiCoeff PhaseScalar

/-- Constant pullback into the occurrence fibre. -/
def xiSlotConstant (parent : MetaTile)
    (value : AP.XiCoeff PhaseScalar) : XiSlotField parent :=
  fun _ => value

/-- Density-normalized conditional average.  The scalar normalization lives
in `PhaseScalar`; no division in the outer sixth-root ring is required. -/
def xiSlotExpectation (parent : MetaTile)
    (state : XiSlotField parent) : AP.XiCoeff PhaseScalar :=
  (Fintype.card (ChildSlot parent) : PhaseScalar)⁻¹ •
    ∑ slot, state slot

/-- Occurrence detail invisible at the parent. -/
def xiSlotDetail (parent : MetaTile)
    (state : XiSlotField parent) : XiSlotField parent :=
  state - xiSlotConstant parent (xiSlotExpectation parent state)

/-- Pointwise graded Fold on a shared authenticated occurrence fibre. -/
def xiSlotFold (parent : MetaTile)
    (left right : XiSlotField parent) : XiSlotField parent :=
  left * right

@[simp]
theorem xiSlotExpectation_zero (parent : MetaTile) :
    xiSlotExpectation parent (0 : XiSlotField parent) = 0 := by
  simp [xiSlotExpectation]

theorem xiSlotExpectation_add (parent : MetaTile)
    (left right : XiSlotField parent) :
    xiSlotExpectation parent (left + right) =
      xiSlotExpectation parent left + xiSlotExpectation parent right := by
  simp [xiSlotExpectation, Finset.sum_add_distrib, smul_add]

theorem xiSlotExpectation_sub (parent : MetaTile)
    (left right : XiSlotField parent) :
    xiSlotExpectation parent (left - right) =
      xiSlotExpectation parent left - xiSlotExpectation parent right := by
  simp [xiSlotExpectation, Finset.sum_sub_distrib, smul_sub]

@[simp]
theorem xiSlotExpectation_constant (parent : MetaTile)
    (value : AP.XiCoeff PhaseScalar) :
    xiSlotExpectation parent (xiSlotConstant parent value) = value := by
  unfold xiSlotExpectation xiSlotConstant
  rw [Finset.sum_const, Finset.card_univ]
  have hcardNat : Fintype.card (ChildSlot parent) ≠ 0 :=
    Nat.ne_of_gt (childSlot_card_pos parent)
  have hcardPhase :
      (Fintype.card (ChildSlot parent) : PhaseScalar) ≠ 0 := by
    exact_mod_cast hcardNat
  rw [← Nat.cast_smul_eq_nsmul PhaseScalar]
  rw [← mul_smul]
  have hinverse :
      (Fintype.card (ChildSlot parent) : PhaseScalar)⁻¹ *
          (Fintype.card (ChildSlot parent) : PhaseScalar) = 1 := by
    exact inv_mul_cancel₀ hcardPhase
  rw [hinverse]
  exact one_smul PhaseScalar value

@[simp]
theorem xiSlotExpectation_detail (parent : MetaTile)
    (state : XiSlotField parent) :
    xiSlotExpectation parent (xiSlotDetail parent state) = 0 := by
  rw [xiSlotDetail, xiSlotExpectation_sub,
    xiSlotExpectation_constant, sub_self]

theorem xiSlotConstant_fold (parent : MetaTile)
    (left right : AP.XiCoeff PhaseScalar) :
    xiSlotConstant parent (left * right) =
      xiSlotFold parent (xiSlotConstant parent left)
        (xiSlotConstant parent right) := by
  funext slot
  rfl

theorem xiSlotExpectation_constant_fold_left (parent : MetaTile)
    (value : AP.XiCoeff PhaseScalar) (state : XiSlotField parent) :
    xiSlotExpectation parent
        (xiSlotFold parent (xiSlotConstant parent value) state) =
      value * xiSlotExpectation parent state := by
  unfold xiSlotExpectation xiSlotFold xiSlotConstant
  simp only [Pi.mul_apply]
  rw [← Finset.mul_sum]
  rw [Algebra.smul_def, Algebra.smul_def]
  ring

theorem xiSlotExpectation_constant_fold_right (parent : MetaTile)
    (state : XiSlotField parent) (value : AP.XiCoeff PhaseScalar) :
    xiSlotExpectation parent
        (xiSlotFold parent state (xiSlotConstant parent value)) =
      xiSlotExpectation parent state * value := by
  simpa [xiSlotFold, mul_comm] using
    xiSlotExpectation_constant_fold_left parent value state

/-- The exact sixth-root conditional-Fold covariance identity. -/
theorem xiSlotExpectation_fold_eq_parentFold_add_covariance
    (parent : MetaTile) (left right : XiSlotField parent) :
    xiSlotExpectation parent (xiSlotFold parent left right) =
      xiSlotExpectation parent left * xiSlotExpectation parent right +
        xiSlotExpectation parent
          (xiSlotFold parent (xiSlotDetail parent left)
            (xiSlotDetail parent right)) := by
  let leftMean := xiSlotExpectation parent left
  let rightMean := xiSlotExpectation parent right
  have hleft :
      left = xiSlotConstant parent leftMean + xiSlotDetail parent left := by
    funext slot
    simp [xiSlotDetail, xiSlotConstant, leftMean]
  have hright :
      right = xiSlotConstant parent rightMean + xiSlotDetail parent right := by
    funext slot
    simp [xiSlotDetail, xiSlotConstant, rightMean]
  have hexpand :
      xiSlotFold parent
          (xiSlotConstant parent leftMean + xiSlotDetail parent left)
          (xiSlotConstant parent rightMean + xiSlotDetail parent right) =
        xiSlotFold parent (xiSlotConstant parent leftMean)
            (xiSlotConstant parent rightMean) +
          xiSlotFold parent (xiSlotConstant parent leftMean)
            (xiSlotDetail parent right) +
          xiSlotFold parent (xiSlotDetail parent left)
            (xiSlotConstant parent rightMean) +
          xiSlotFold parent (xiSlotDetail parent left)
            (xiSlotDetail parent right) := by
    funext slot
    simp [xiSlotFold]
    ring
  calc
    xiSlotExpectation parent (xiSlotFold parent left right) =
        xiSlotExpectation parent
          (xiSlotFold parent
            (xiSlotConstant parent leftMean + xiSlotDetail parent left)
            (xiSlotConstant parent rightMean + xiSlotDetail parent right)) := by
          rw [← hleft, ← hright]
    _ = xiSlotExpectation parent
          (xiSlotFold parent (xiSlotConstant parent leftMean)
              (xiSlotConstant parent rightMean) +
            xiSlotFold parent (xiSlotConstant parent leftMean)
              (xiSlotDetail parent right) +
            xiSlotFold parent (xiSlotDetail parent left)
              (xiSlotConstant parent rightMean) +
            xiSlotFold parent (xiSlotDetail parent left)
              (xiSlotDetail parent right)) := by rw [hexpand]
    _ = leftMean * rightMean +
          xiSlotExpectation parent
            (xiSlotFold parent (xiSlotDetail parent left)
              (xiSlotDetail parent right)) := by
          rw [xiSlotExpectation_add, xiSlotExpectation_add,
            xiSlotExpectation_add]
          rw [← xiSlotConstant_fold,
            xiSlotExpectation_constant,
            xiSlotExpectation_constant_fold_left,
            xiSlotExpectation_constant_fold_right,
            xiSlotExpectation_detail, xiSlotExpectation_detail]
          ring
    _ = xiSlotExpectation parent left * xiSlotExpectation parent right +
          xiSlotExpectation parent
            (xiSlotFold parent (xiSlotDetail parent left)
              (xiSlotDetail parent right)) := by
          rfl

/-! ## Graded, orientation-addressed Euler fields -/

/-- Arithmetic degree in the named role chart. -/
def eepRoleDegree : EEPPortRole → ℕ
  | .prime => 1
  | .archimedean => 1
  | .pole => 1
  | .collar => 2
  | .boundary => 3

/-- Published sixfold orientation character at the degree of one role. -/
def gradedOccurrenceCharacter (parent : MetaTile)
    (role : EEPPortRole) (slot : ChildSlot parent) :
    AP.XiCoeff PhaseScalar :=
  (AP.xi : AP.XiCoeff PhaseScalar) ^
    (eepRoleDegree role * (sourceChildOrientation parent slot).1)

/-- One complete arithmetic role on every child of one authenticated parent.
All roles share the same completion fibre; only their arithmetic degree and
source coefficient differ. -/
def gradedEulerRoleField
    (cutoff : ℕ) (s : ℂ) (parent : MetaTile)
    (role : EEPPortRole) : XiSlotField parent :=
  fun slot =>
    gradedOccurrenceCharacter parent role slot *
      phaseCAPCoefficient (canonicalEEPRoleState cutoff s role)

theorem eepRoleDegree_foldPA :
    eepRoleDegree .collar =
      eepRoleDegree .archimedean + eepRoleDegree .prime := by
  decide

theorem eepRoleDegree_foldOC :
    eepRoleDegree .boundary =
      eepRoleDegree .pole + eepRoleDegree .collar := by
  decide

/-- The first native Fold holds pointwise on every authenticated occurrence. -/
theorem gradedEulerRoleField_foldPA
    (cutoff : ℕ) (s : ℂ) (parent : MetaTile) :
    gradedEulerRoleField cutoff s parent .collar =
      xiSlotFold parent
        (gradedEulerRoleField cutoff s parent .archimedean)
        (gradedEulerRoleField cutoff s parent .prime) := by
  funext slot
  unfold gradedEulerRoleField gradedOccurrenceCharacter xiSlotFold
  simp only [Pi.mul_apply, canonicalEEPRoleState_collar,
    canonicalEEPRoleState_archimedean, canonicalEEPRoleState_prime,
    map_mul]
  rw [eepRoleDegree_foldPA, add_mul, pow_add]
  simp [junctionCollarSource, phaseCAPCoefficient]
  ring

/-- The second native Fold holds pointwise on every authenticated occurrence. -/
theorem gradedEulerRoleField_foldOC
    (cutoff : ℕ) (s : ℂ) (parent : MetaTile) :
    gradedEulerRoleField cutoff s parent .boundary =
      xiSlotFold parent
        (gradedEulerRoleField cutoff s parent .pole)
        (gradedEulerRoleField cutoff s parent .collar) := by
  funext slot
  unfold gradedEulerRoleField gradedOccurrenceCharacter xiSlotFold
  simp only [Pi.mul_apply, canonicalEEPRoleState_boundary,
    canonicalEEPRoleState_pole, canonicalEEPRoleState_collar,
    map_mul]
  rw [eepRoleDegree_foldOC, add_mul, pow_add]
  simp [junctionBoundarySource, phaseCAPCoefficient]
  ring

/-! ## The two covariance memories and the finite 2-cell equations -/

/-- Detail memory produced by the prime--Archimedean Fold. -/
def foldPACovarianceMemory
    (cutoff : ℕ) (s : ℂ) (parent : MetaTile) :
    AP.XiCoeff PhaseScalar :=
  xiSlotExpectation parent
    (xiSlotFold parent
      (xiSlotDetail parent
        (gradedEulerRoleField cutoff s parent .archimedean))
      (xiSlotDetail parent
        (gradedEulerRoleField cutoff s parent .prime)))

/-- Detail memory produced by the pole--collar Fold. -/
def foldOCCovarianceMemory
    (cutoff : ℕ) (s : ℂ) (parent : MetaTile) :
    AP.XiCoeff PhaseScalar :=
  xiSlotExpectation parent
    (xiSlotFold parent
      (xiSlotDetail parent
        (gradedEulerRoleField cutoff s parent .pole))
      (xiSlotDetail parent
        (gradedEulerRoleField cutoff s parent .collar)))

/-- Coarse first-Fold law with its authenticated covariance face retained. -/
theorem coarseFoldPA_with_covariance
    (cutoff : ℕ) (s : ℂ) (parent : MetaTile) :
    xiSlotExpectation parent
        (gradedEulerRoleField cutoff s parent .collar) =
      xiSlotExpectation parent
          (gradedEulerRoleField cutoff s parent .archimedean) *
        xiSlotExpectation parent
          (gradedEulerRoleField cutoff s parent .prime) +
        foldPACovarianceMemory cutoff s parent := by
  rw [gradedEulerRoleField_foldPA]
  exact xiSlotExpectation_fold_eq_parentFold_add_covariance
    parent
    (gradedEulerRoleField cutoff s parent .archimedean)
    (gradedEulerRoleField cutoff s parent .prime)

/-- Coarse second-Fold law with its authenticated covariance face retained. -/
theorem coarseFoldOC_with_covariance
    (cutoff : ℕ) (s : ℂ) (parent : MetaTile) :
    xiSlotExpectation parent
        (gradedEulerRoleField cutoff s parent .boundary) =
      xiSlotExpectation parent
          (gradedEulerRoleField cutoff s parent .pole) *
        xiSlotExpectation parent
          (gradedEulerRoleField cutoff s parent .collar) +
        foldOCCovarianceMemory cutoff s parent := by
  rw [gradedEulerRoleField_foldOC]
  exact xiSlotExpectation_fold_eq_parentFold_add_covariance
    parent
    (gradedEulerRoleField cutoff s parent .pole)
    (gradedEulerRoleField cutoff s parent .collar)

/-- The complete finite graded conditional-Fold 2-cell. -/
structure GradedConditionalFold2Cell
    (cutoff : ℕ) (s : ℂ) (parent : MetaTile) where
  foldPA :
    xiSlotExpectation parent
        (gradedEulerRoleField cutoff s parent .collar) =
      xiSlotExpectation parent
          (gradedEulerRoleField cutoff s parent .archimedean) *
        xiSlotExpectation parent
          (gradedEulerRoleField cutoff s parent .prime) +
        foldPACovarianceMemory cutoff s parent
  foldOC :
    xiSlotExpectation parent
        (gradedEulerRoleField cutoff s parent .boundary) =
      xiSlotExpectation parent
          (gradedEulerRoleField cutoff s parent .pole) *
        xiSlotExpectation parent
          (gradedEulerRoleField cutoff s parent .collar) +
        foldOCCovarianceMemory cutoff s parent

/-- Every published Hat parent carries the finite 2-cell, for every spectral
parameter and cutoff. -/
def nativeGradedConditionalFold2Cell
    (cutoff : ℕ) (s : ℂ) (parent : MetaTile) :
    GradedConditionalFold2Cell cutoff s parent where
  foldPA := coarseFoldPA_with_covariance cutoff s parent
  foldOC := coarseFoldOC_with_covariance cutoff s parent

/-! ## Finite flatness of the conditional-Fold face -/

/-- Curvature of the prime--Archimedean conditional-Fold face.  This is
defined as the difference between the coarsened output and the complete
coarsened input, including the retained covariance channel. -/
def foldPACurvature
    (cutoff : ℕ) (s : ℂ) (parent : MetaTile) :
    AP.XiCoeff PhaseScalar :=
  xiSlotExpectation parent
      (gradedEulerRoleField cutoff s parent .collar) -
    (xiSlotExpectation parent
        (gradedEulerRoleField cutoff s parent .archimedean) *
      xiSlotExpectation parent
        (gradedEulerRoleField cutoff s parent .prime) +
      foldPACovarianceMemory cutoff s parent)

/-- Curvature of the pole--collar conditional-Fold face. -/
def foldOCCurvature
    (cutoff : ℕ) (s : ℂ) (parent : MetaTile) :
    AP.XiCoeff PhaseScalar :=
  xiSlotExpectation parent
      (gradedEulerRoleField cutoff s parent .boundary) -
    (xiSlotExpectation parent
        (gradedEulerRoleField cutoff s parent .pole) *
      xiSlotExpectation parent
        (gradedEulerRoleField cutoff s parent .collar) +
      foldOCCovarianceMemory cutoff s parent)

/-- The first finite conditional-Fold face is exactly flat. -/
@[simp]
theorem foldPACurvature_eq_zero
    (cutoff : ℕ) (s : ℂ) (parent : MetaTile) :
    foldPACurvature cutoff s parent = 0 := by
  rw [foldPACurvature, coarseFoldPA_with_covariance]
  exact sub_self _

/-- The second finite conditional-Fold face is exactly flat. -/
@[simp]
theorem foldOCCurvature_eq_zero
    (cutoff : ℕ) (s : ℂ) (parent : MetaTile) :
    foldOCCurvature cutoff s parent = 0 := by
  rw [foldOCCurvature, coarseFoldOC_with_covariance]
  exact sub_self _

/-- Both arithmetic faces of the native finite 2-cell have zero curvature.
This is the precise finite `D² = 0` statement: no detail is silently dropped
when a nonlinear Fold is coarsened. -/
theorem nativeGradedConditionalFold2Cell_flat
    (cutoff : ℕ) (s : ℂ) (parent : MetaTile) :
    foldPACurvature cutoff s parent = 0 ∧
      foldOCCurvature cutoff s parent = 0 := by
  exact ⟨foldPACurvature_eq_zero cutoff s parent,
    foldOCCurvature_eq_zero cutoff s parent⟩

end

end NativeEEPGradedConditionalFold2Cell
end AnalyticEEP
end HatHull
end EEPRH
