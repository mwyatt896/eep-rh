import EEPRH.AnalyticEEP.NativeHatThetaOrbitChannels
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The one-sided Hilbert carrier of Hat theta orbit channels

The Hat-frequency construction naturally produces a forward sequence of
channels: inflation moves channel `n` to channel `n + 1`.  This file packages
that channel direction in the canonical Hilbert space `ℓ²(ℕ, ℝ)`.

The native inflation carrier is the unilateral right shift

`(x₀, x₁, x₂, ...) ↦ (0, x₀, x₁, ...)`,

and deflation/aggregation is the successor-tail left shift

`(x₀, x₁, x₂, ...) ↦ (x₁, x₂, ...)`.

The construction proves, without any arithmetic selection premise:

* the right shift is a linear isometry;
* the left shift is a norm-one contraction and is surjective;
* left shift after right shift is exactly the identity (coisometry);
* the two shifts satisfy the expected Hilbert adjoint identity; and
* every state has the exact Pythagorean ledger

  `‖x‖² = ‖x 0‖² + ‖leftShift x‖²`.

This is an assumption-free fixed Hilbert carrier for the abstract
orbit-channel index.  It does not identify that index with legal local Hat
children or the hull's dynamical spectrum, claim that an Euler/Xi state
belongs to this carrier, prove that an arithmetic aggregation selects its
base channel, or imply the Riemann hypothesis.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatThetaChannelHilbert

open scoped ENNReal lp

noncomputable section

/-- The one-sided Hilbert sum of real Hat orbit channels. -/
abbrev HatThetaChannelHilbert :=
  ℓ²(ℕ, ℝ)

/-! ## Raw channel shifts and square-summability -/

/-- Zero-prepending unilateral right shift on raw channel sequences. -/
def rightShiftSequence
    (state : HatThetaChannelHilbert) :
    ℕ → ℝ
  | 0 => 0
  | depth + 1 => state depth

/-- Successor-tail left shift on raw channel sequences. -/
def leftShiftSequence
    (state : HatThetaChannelHilbert)
    (depth : ℕ) : ℝ :=
  state (depth + 1)

theorem rightShiftSequence_memℓp
    (state : HatThetaChannelHilbert) :
    Memℓp (rightShiftSequence state) 2 := by
  apply memℓp_gen
  apply (summable_nat_add_iff 1).mp
  simpa [rightShiftSequence] using
    (lp.memℓp state).summable (by norm_num)

theorem leftShiftSequence_memℓp
    (state : HatThetaChannelHilbert) :
    Memℓp (leftShiftSequence state) 2 := by
  apply memℓp_gen
  simpa [leftShiftSequence] using
    (summable_nat_add_iff 1).mpr
      ((lp.memℓp state).summable (by norm_num))

/-- The unilateral Hat inflation shift as an `ℓ²` state. -/
def rightShift
    (state : HatThetaChannelHilbert) :
    HatThetaChannelHilbert :=
  ⟨rightShiftSequence state,
    rightShiftSequence_memℓp state⟩

/-- The Hat deflation/aggregation tail as an `ℓ²` state. -/
def leftShift
    (state : HatThetaChannelHilbert) :
    HatThetaChannelHilbert :=
  ⟨leftShiftSequence state,
    leftShiftSequence_memℓp state⟩

@[simp]
theorem rightShift_zero_apply
    (state : HatThetaChannelHilbert) :
    rightShift state 0 = 0 := by
  rfl

@[simp]
theorem rightShift_succ_apply
    (state : HatThetaChannelHilbert)
    (depth : ℕ) :
    rightShift state (depth + 1) = state depth := by
  rfl

@[simp]
theorem leftShift_apply
    (state : HatThetaChannelHilbert)
    (depth : ℕ) :
    leftShift state depth = state (depth + 1) := by
  rfl

@[simp]
theorem leftShift_rightShift
    (state : HatThetaChannelHilbert) :
    leftShift (rightShift state) = state := by
  apply lp.ext
  funext depth
  rfl

/-! ## The base/tail decomposition and exact energy ledger -/

/-- Channel-zero component embedded as a one-point `ℓ²` state. -/
def baseChannel
    (state : HatThetaChannelHilbert) :
    HatThetaChannelHilbert :=
  lp.single 2 0 (state 0)

@[simp]
theorem baseChannel_zero_apply
    (state : HatThetaChannelHilbert) :
    baseChannel state 0 = state 0 := by
  simp [baseChannel]

@[simp]
theorem baseChannel_succ_apply
    (state : HatThetaChannelHilbert)
    (depth : ℕ) :
    baseChannel state (depth + 1) = 0 := by
  rw [baseChannel, lp.single_apply_ne]
  omega

/-- Reinserting the tail loses exactly the original base channel. -/
theorem baseChannel_add_shift_tail
    (state : HatThetaChannelHilbert) :
    baseChannel state +
        rightShift (leftShift state) =
      state := by
  apply lp.ext
  funext depth
  cases depth with
  | zero =>
      simp
  | succ depth =>
      simp

/-- The base channel is orthogonal to the reinserted successor tail. -/
theorem baseChannel_orthogonal_shift_tail
    (state : HatThetaChannelHilbert) :
    inner ℝ
        (baseChannel state)
        (rightShift (leftShift state)) =
      0 := by
  rw [baseChannel, lp.inner_single_left]
  simp

set_option maxHeartbeats 1000000 in
/-- Zero-prepending inflation preserves the Hilbert norm exactly. -/
theorem norm_rightShift
    (state : HatThetaChannelHilbert) :
    ‖rightShift state‖ = ‖state‖ := by
  have hshift :
      HasSum
          (fun depth : ℕ =>
            ‖rightShift state depth‖ ^ (2 : ℝ≥0∞).toReal)
          (‖state‖ ^ (2 : ℝ≥0∞).toReal) := by
    have htail :
        HasSum
            (fun depth : ℕ =>
              ‖rightShift state (depth + 1)‖ ^
                (2 : ℝ≥0∞).toReal)
            (‖state‖ ^ (2 : ℝ≥0∞).toReal) := by
      simpa using
        (lp.hasSum_norm (by norm_num) state)
    have hpadded :=
      HasSum.zero_add
        (f := fun depth : ℕ =>
          ‖rightShift state depth‖ ^
            (2 : ℝ≥0∞).toReal)
        htail
    simpa using hpadded
  have hsquares :
      ‖rightShift state‖ ^ 2 = ‖state‖ ^ 2 := by
    simpa using
      (lp.hasSum_norm (by norm_num)
        (rightShift state)).unique hshift
  nlinarith [norm_nonneg (rightShift state), norm_nonneg state]

/--
Exact Pythagorean channel ledger: total energy is base-channel energy plus
the energy of the deflated tail.
-/
theorem norm_sq_eq_base_add_tail
    (state : HatThetaChannelHilbert) :
    ‖state‖ ^ 2 =
      ‖state 0‖ ^ 2 +
        ‖leftShift state‖ ^ 2 := by
  have hpythagorean :=
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (baseChannel state)
      (rightShift (leftShift state))
      (baseChannel_orthogonal_shift_tail state)
  calc
    ‖state‖ ^ 2 =
        ‖baseChannel state +
            rightShift (leftShift state)‖ ^ 2 := by
          rw [baseChannel_add_shift_tail]
    _ =
        ‖baseChannel state‖ ^ 2 +
          ‖rightShift (leftShift state)‖ ^ 2 := by
            simpa only [pow_two] using hpythagorean
    _ =
        ‖state 0‖ ^ 2 +
          ‖leftShift state‖ ^ 2 := by
            rw [baseChannel, lp.norm_single (by norm_num),
              norm_rightShift]

/-- The left-shift aggregation never increases channel energy. -/
theorem norm_leftShift_le
    (state : HatThetaChannelHilbert) :
    ‖leftShift state‖ ≤ ‖state‖ := by
  have henergy := norm_sq_eq_base_add_tail state
  nlinarith [sq_nonneg ‖state 0‖,
    norm_nonneg state, norm_nonneg (leftShift state)]

/-! ## Linear-isometric inflation and coisometric deflation -/

/-- Right shift as a linear map. -/
def rightShiftLinearMap :
    HatThetaChannelHilbert →ₗ[ℝ]
      HatThetaChannelHilbert where
  toFun := rightShift
  map_add' left right := by
    apply lp.ext
    funext depth
    cases depth with
    | zero =>
        simp
    | succ depth =>
        rfl
  map_smul' scalar state := by
    apply lp.ext
    funext depth
    cases depth with
    | zero =>
        simp
    | succ depth =>
        rfl

/-- Hat inflation as the unilateral linear isometry on channel space. -/
def hatInflationShift :
    HatThetaChannelHilbert →ₗᵢ[ℝ]
      HatThetaChannelHilbert where
  toLinearMap := rightShiftLinearMap
  norm_map' := norm_rightShift

@[simp]
theorem hatInflationShift_apply
    (state : HatThetaChannelHilbert) :
    hatInflationShift state = rightShift state := by
  rfl

/-- Left shift as a linear map. -/
def leftShiftLinearMap :
    HatThetaChannelHilbert →ₗ[ℝ]
      HatThetaChannelHilbert where
  toFun := leftShift
  map_add' left right := by
    apply lp.ext
    funext depth
    rfl
  map_smul' scalar state := by
    apply lp.ext
    funext depth
    rfl

/--
Hat deflation/aggregation as a contraction.  Its norm bound is exactly one;
surjectivity below makes it a coisometry.
-/
def hatDeflationShift :
    HatThetaChannelHilbert →L[ℝ]
      HatThetaChannelHilbert :=
  leftShiftLinearMap.mkContinuous 1 (by
    intro state
    change ‖leftShift state‖ ≤ 1 * ‖state‖
    simpa using norm_leftShift_le state)

@[simp]
theorem hatDeflationShift_apply
    (state : HatThetaChannelHilbert) :
    hatDeflationShift state = leftShift state := by
  rfl

/-- Exact coisometry identity: deflation after inflation is the identity. -/
theorem hatDeflation_comp_hatInflation
    (state : HatThetaChannelHilbert) :
    hatDeflationShift
        (hatInflationShift state) =
      state := by
  exact leftShift_rightShift state

/-- The deflation/aggregation map is onto every one-sided channel state. -/
theorem hatDeflationShift_surjective :
    Function.Surjective hatDeflationShift := by
  intro state
  exact ⟨hatInflationShift state,
    hatDeflation_comp_hatInflation state⟩

/-- Abstract coisometry data, exposed without introducing any selection law. -/
theorem hatDeflationShift_has_isometric_rightInverse :
    ∃ inflation :
        HatThetaChannelHilbert →ₗᵢ[ℝ]
          HatThetaChannelHilbert,
      Function.LeftInverse
        hatDeflationShift inflation := by
  exact ⟨hatInflationShift,
    hatDeflation_comp_hatInflation⟩

/-! ## Exact Hilbert adjoint relation -/

set_option maxHeartbeats 1000000 in
/--
The right inflation shift and left deflation shift obey the exact Hilbert
adjoint identity.  Thus the concrete left shift is the adjoint channel of the
unilateral inflation isometry.
-/
theorem inner_hatInflationShift_left
    (left right : HatThetaChannelHilbert) :
    inner ℝ (hatInflationShift left) right =
      inner ℝ left (hatDeflationShift right) := by
  have htail :
      HasSum
          (fun depth : ℕ =>
            inner ℝ
              ((hatInflationShift left) depth)
              (right depth))
          (inner ℝ left
            (hatDeflationShift right)) := by
    have hshifted :
        HasSum
            (fun depth : ℕ =>
              inner ℝ
                ((hatInflationShift left) (depth + 1))
                (right (depth + 1)))
            (inner ℝ left
              (hatDeflationShift right)) := by
      refine
        (lp.hasSum_inner left
          (hatDeflationShift right)).congr ?_
      intro depth
      simp [mul_comm]
    have hpadded :=
      HasSum.zero_add
        (f := fun depth : ℕ =>
          inner ℝ
            ((hatInflationShift left) depth)
            (right depth))
        hshifted
    simpa using hpadded
  exact
    (lp.hasSum_inner
      (hatInflationShift left) right).unique htail

/-!
The carrier and its energy ledger are now complete at the functional-analytic
level.  Any later arithmetic use must separately construct a square-summable
Hat theta state and prove that its aggregation law is the required native
arithmetic one; none is postulated here.
-/

end

end NativeHatThetaChannelHilbert
end AnalyticEEP
end HatHull
end EEPRH
