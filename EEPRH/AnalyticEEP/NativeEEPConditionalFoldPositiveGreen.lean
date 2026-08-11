import EEPRH.AnalyticEEP.NativeEEPConditionalFoldTwoCarrierResolution

/-!
# Positive finite Green form of the conditional-Fold face

The density conditional expectation has a canonical positive quadratic form:
the energy of the detail omitted at one coarsening step.  This file derives
its Pythagorean/Green identity directly on every authenticated Hat child
fibre.  It is the positive finite-energy side of the two-carrier resolution.

This local form is not advertised as the missing Euler--Mellin scale law.  A
global arithmetic theorem would still have to identify its completed value
on the canonical Euler current with the required parameter-weighted flux.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPConditionalFoldPositiveGreen

open scoped BigOperators
open MetaTile
open NativeEulerCAPOccurrencePorts

noncomputable section

/-- Real observables on one authenticated Hat child fibre. -/
abbrev RealSlotField (parent : MetaTile) :=
  ChildSlot parent → ℝ

/-- Density conditional expectation of a real observable. -/
def realSlotExpectation (parent : MetaTile)
    (state : RealSlotField parent) : ℝ :=
  (Fintype.card (ChildSlot parent) : ℝ)⁻¹ *
    ∑ slot, state slot

/-- Constant pullback to one real occurrence fibre. -/
def realSlotConstant (parent : MetaTile)
    (value : ℝ) : RealSlotField parent :=
  fun _ => value

/-- Pointwise product on the real occurrence fibre. -/
def realSlotFold (parent : MetaTile)
    (left right : RealSlotField parent) : RealSlotField parent :=
  left * right

/-- The detail channel orthogonal to constants at one finite fibre. -/
def realSlotDetail (parent : MetaTile)
    (state : RealSlotField parent) : RealSlotField parent :=
  state - realSlotConstant parent (realSlotExpectation parent state)

/-- Probability `L²` energy on one finite fibre. -/
def realSlotEnergy (parent : MetaTile)
    (state : RealSlotField parent) : ℝ :=
  realSlotExpectation parent (fun slot => (state slot) ^ 2)

/-- Positive Green/detail energy retained by one coarsening step. -/
def conditionalGreenEnergy (parent : MetaTile)
    (state : RealSlotField parent) : ℝ :=
  realSlotEnergy parent (realSlotDetail parent state)

@[simp]
theorem realSlotExpectation_constant (parent : MetaTile)
    (value : ℝ) :
    realSlotExpectation parent (realSlotConstant parent value) = value := by
  unfold realSlotExpectation realSlotConstant
  rw [Finset.sum_const, Finset.card_univ]
  simp only [nsmul_eq_mul]
  have hcard :
      (Fintype.card (ChildSlot parent) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (childSlot_card_pos parent)
  field_simp

theorem realSlotExpectation_add (parent : MetaTile)
    (left right : RealSlotField parent) :
    realSlotExpectation parent (left + right) =
      realSlotExpectation parent left +
        realSlotExpectation parent right := by
  simp [realSlotExpectation, Finset.sum_add_distrib]
  ring

theorem realSlotExpectation_sub (parent : MetaTile)
    (left right : RealSlotField parent) :
    realSlotExpectation parent (left - right) =
      realSlotExpectation parent left -
        realSlotExpectation parent right := by
  simp [realSlotExpectation, Finset.sum_sub_distrib]
  ring

@[simp]
theorem realSlotExpectation_detail (parent : MetaTile)
    (state : RealSlotField parent) :
    realSlotExpectation parent (realSlotDetail parent state) = 0 := by
  rw [realSlotDetail, realSlotExpectation_sub,
    realSlotExpectation_constant, sub_self]

theorem realSlotExpectation_constant_fold_left (parent : MetaTile)
    (value : ℝ) (state : RealSlotField parent) :
    realSlotExpectation parent
        (realSlotFold parent (realSlotConstant parent value) state) =
      value * realSlotExpectation parent state := by
  unfold realSlotExpectation realSlotFold realSlotConstant
  simp only [Pi.mul_apply]
  rw [← Finset.mul_sum]
  ring

theorem realSlotExpectation_constant_fold_right (parent : MetaTile)
    (state : RealSlotField parent) (value : ℝ) :
    realSlotExpectation parent
        (realSlotFold parent state (realSlotConstant parent value)) =
      realSlotExpectation parent state * value := by
  simpa [realSlotFold, mul_comm] using
    realSlotExpectation_constant_fold_left parent value state

/-- Real conditional-Fold covariance identity. -/
theorem realSlotExpectation_fold_eq_parentFold_add_covariance
    (parent : MetaTile) (left right : RealSlotField parent) :
    realSlotExpectation parent (realSlotFold parent left right) =
      realSlotExpectation parent left *
          realSlotExpectation parent right +
        realSlotExpectation parent
          (realSlotFold parent
            (realSlotDetail parent left)
            (realSlotDetail parent right)) := by
  let leftMean := realSlotExpectation parent left
  let rightMean := realSlotExpectation parent right
  have hleft :
      left = realSlotConstant parent leftMean +
        realSlotDetail parent left := by
    funext slot
    simp [realSlotDetail, realSlotConstant, leftMean]
  have hright :
      right = realSlotConstant parent rightMean +
        realSlotDetail parent right := by
    funext slot
    simp [realSlotDetail, realSlotConstant, rightMean]
  have hexpand :
      realSlotFold parent
          (realSlotConstant parent leftMean + realSlotDetail parent left)
          (realSlotConstant parent rightMean + realSlotDetail parent right) =
        realSlotFold parent (realSlotConstant parent leftMean)
            (realSlotConstant parent rightMean) +
          realSlotFold parent (realSlotConstant parent leftMean)
            (realSlotDetail parent right) +
          realSlotFold parent (realSlotDetail parent left)
            (realSlotConstant parent rightMean) +
          realSlotFold parent (realSlotDetail parent left)
            (realSlotDetail parent right) := by
    funext slot
    simp [realSlotFold]
    ring
  have hconstant :
      realSlotFold parent
          (realSlotConstant parent leftMean)
          (realSlotConstant parent rightMean) =
        realSlotConstant parent (leftMean * rightMean) := by
    rfl
  calc
    realSlotExpectation parent (realSlotFold parent left right) =
        realSlotExpectation parent
          (realSlotFold parent
            (realSlotConstant parent leftMean + realSlotDetail parent left)
            (realSlotConstant parent rightMean + realSlotDetail parent right)) := by
              rw [← hleft, ← hright]
    _ = realSlotExpectation parent
          (realSlotFold parent (realSlotConstant parent leftMean)
              (realSlotConstant parent rightMean) +
            realSlotFold parent (realSlotConstant parent leftMean)
              (realSlotDetail parent right) +
            realSlotFold parent (realSlotDetail parent left)
              (realSlotConstant parent rightMean) +
            realSlotFold parent (realSlotDetail parent left)
              (realSlotDetail parent right)) := by rw [hexpand]
    _ = leftMean * rightMean +
          realSlotExpectation parent
            (realSlotFold parent
              (realSlotDetail parent left)
              (realSlotDetail parent right)) := by
          simp only [realSlotExpectation_add,
            realSlotExpectation_constant_fold_left,
            realSlotExpectation_constant_fold_right,
            realSlotExpectation_detail, realSlotExpectation_constant]
          ring
    _ = realSlotExpectation parent left *
          realSlotExpectation parent right +
        realSlotExpectation parent
          (realSlotFold parent
            (realSlotDetail parent left)
            (realSlotDetail parent right)) := by rfl

/-- Exact finite Pythagorean/Green decomposition. -/
theorem realSlotEnergy_eq_mean_add_green
    (parent : MetaTile) (state : RealSlotField parent) :
    realSlotEnergy parent state =
      (realSlotExpectation parent state) ^ 2 +
        conditionalGreenEnergy parent state := by
  have hcov :=
    realSlotExpectation_fold_eq_parentFold_add_covariance
      parent state state
  have hfold :
      realSlotFold parent state state =
        fun slot => state slot ^ 2 := by
    funext slot
    simp [realSlotFold, pow_two]
  have hdetailFold :
      realSlotFold parent
          (realSlotDetail parent state)
          (realSlotDetail parent state) =
        fun slot => (realSlotDetail parent state slot) ^ 2 := by
    funext slot
    simp [realSlotFold, pow_two]
  rw [hfold, hdetailFold] at hcov
  change
    realSlotExpectation parent (fun slot => state slot ^ 2) =
      realSlotExpectation parent state ^ 2 +
        realSlotExpectation parent
          (fun slot => (realSlotDetail parent state slot) ^ 2)
  simpa [pow_two] using hcov

/-- The finite conditional Green energy is nonnegative. -/
theorem conditionalGreenEnergy_nonneg
    (parent : MetaTile) (state : RealSlotField parent) :
    0 ≤ conditionalGreenEnergy parent state := by
  unfold conditionalGreenEnergy realSlotEnergy realSlotExpectation
  apply mul_nonneg
  · exact inv_nonneg.mpr (by positivity)
  · exact Finset.sum_nonneg (fun slot _ => sq_nonneg _)

/-- Coarsening cannot increase the visible squared mean. -/
theorem mean_sq_le_realSlotEnergy
    (parent : MetaTile) (state : RealSlotField parent) :
    (realSlotExpectation parent state) ^ 2 ≤
      realSlotEnergy parent state := by
  rw [realSlotEnergy_eq_mean_add_green]
  exact le_add_of_nonneg_right
    (conditionalGreenEnergy_nonneg parent state)

/-- The exact finite positive Green package. -/
structure PositiveConditionalGreenFace (parent : MetaTile)
    (state : RealSlotField parent) : Prop where
  pythagorean :
    realSlotEnergy parent state =
      (realSlotExpectation parent state) ^ 2 +
        conditionalGreenEnergy parent state
  greenNonnegative :
    0 ≤ conditionalGreenEnergy parent state

/-- Every finite authenticated Hat fibre carries the positive Green face. -/
theorem nativePositiveConditionalGreenFace
    (parent : MetaTile) (state : RealSlotField parent) :
    PositiveConditionalGreenFace parent state :=
  ⟨realSlotEnergy_eq_mean_add_green parent state,
    conditionalGreenEnergy_nonneg parent state⟩

end

end NativeEEPConditionalFoldPositiveGreen
end AnalyticEEP
end HatHull
end EEPRH
