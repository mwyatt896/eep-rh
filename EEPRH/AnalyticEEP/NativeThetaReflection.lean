import EEPRH.AnalyticEEP.NativeScaleOperator
import EEPRH.AnalyticEEP.NativeRealGammaEEP
import EEPRH.AnalyticEEP.NativeAnalyticEulerEEP

/-!
# Native Hat scale reflection and the PF-heat inversion boundary

This module isolates exactly how much of a theta-style reflection law is
already forced by the intrinsic Hat hierarchy.

There are two different notions that must not be conflated.

* On the two-sided hierarchy Hilbert space, inflation and deflation are exact
  adjoints.  Consequently every finite nearest-neighbour scale stencil has an
  exact reflected stencil, obtained by exchanging its inflation and deflation
  coefficients.  The normalized Hat scale adjacency is fixed by this
  reflection and is self-adjoint.
* On a finite PF cylinder, the current native heat flow fixes the coarse
  channel and exponentially damps the detail channel.  This is a genuine heat
  semigroup, but it is not a self-dual lattice Gaussian.  We prove a sharp
  rigidity theorem: away from the fixed time `t = 1`, equality of the states
  at `t` and `t⁻¹` holds exactly when the Hat detail channel vanishes.

Thus the present data gives exact inflation/deflation reflection at the
operator level, but it does not manufacture a nontrivial theta inversion
formula.  The positive-real native Gamma moment remains covariant with the
same detail damping, while the currently proved analytic Euler evaluation
lives only at integral exponents `k ≥ 2`; its critical reflection `1 - k`
lies strictly outside that domain.

No complex coordinate, classical Gamma function, zeta function, Xi function,
theta function, or desired functional equation is imported or assumed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open scoped Topology QuadraticAlgebra

noncomputable section

/-! ## Exact reflection of finite scale stencils -/

/--
A real nearest-neighbour stencil on the intrinsic two-sided Hat scale line.

`center` weights the present scale, `inflation` weights one native inflation
step, and `deflation` weights one native deflation step.
-/
structure NativeScaleStencil where
  center : ℝ
  inflation : ℝ
  deflation : ℝ

namespace NativeScaleStencil

/-- Reverse scale orientation by exchanging inflation and deflation. -/
def reflect
    (stencil : NativeScaleStencil) :
    NativeScaleStencil where
  center := stencil.center
  inflation := stencil.deflation
  deflation := stencil.inflation

@[simp]
theorem reflect_center
    (stencil : NativeScaleStencil) :
    stencil.reflect.center = stencil.center :=
  rfl

@[simp]
theorem reflect_inflation
    (stencil : NativeScaleStencil) :
    stencil.reflect.inflation = stencil.deflation :=
  rfl

@[simp]
theorem reflect_deflation
    (stencil : NativeScaleStencil) :
    stencil.reflect.deflation = stencil.inflation :=
  rfl

/-- Scale orientation reversal is an involution. -/
@[simp]
theorem reflect_reflect
    (stencil : NativeScaleStencil) :
    stencil.reflect.reflect = stencil := by
  cases stencil
  rfl

/-- Evaluate a finite scale stencil on the native two-sided Hat Hilbert space. -/
def operator
    (stencil : NativeScaleStencil) :
    TwoSidedScaleHilbert →L[ℝ]
      TwoSidedScaleHilbert :=
  stencil.center •
      ContinuousLinearMap.id ℝ TwoSidedScaleHilbert +
    stencil.inflation • scaleShiftCLM +
    stencil.deflation • scaleUnshiftCLM

@[simp]
theorem operator_apply
    (stencil : NativeScaleStencil)
    (state : TwoSidedScaleHilbert) :
    stencil.operator state =
      stencil.center • state +
        stencil.inflation • scaleShiftCLM state +
        stencil.deflation • scaleUnshiftCLM state :=
  rfl

/--
Exact native scale-reflection identity: reflecting a stencil gives its
Hilbert-space adjoint pairing.  This is the intrinsic
inflation-versus-deflation theorem.
-/
theorem inner_operator_eq_reflect
    (stencil : NativeScaleStencil)
    (left right : TwoSidedScaleHilbert) :
    inner ℝ (stencil.operator left) right =
      inner ℝ left (stencil.reflect.operator right) := by
  rw [operator_apply, operator_apply]
  simp only [inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [inner_scaleShiftCLM, inner_scaleUnshiftCLM]
  simp only [reflect_center, reflect_inflation,
    reflect_deflation]
  ring

/-- The normalized Hat adjacency stencil. -/
def adjacency : NativeScaleStencil where
  center := 0
  inflation := (2 : ℝ)⁻¹
  deflation := (2 : ℝ)⁻¹

/-- The adjacency stencil is fixed by native scale reflection. -/
@[simp]
theorem reflect_adjacency :
    adjacency.reflect = adjacency :=
  rfl

/-- Evaluating the reflected fixed stencil recovers the existing adjacency. -/
theorem operator_adjacency :
    adjacency.operator = nativeScaleAdjacency := by
  apply ContinuousLinearMap.ext
  intro state
  rw [operator_apply, nativeScaleAdjacency_apply]
  simp only [adjacency, zero_smul, zero_add]
  module

end NativeScaleStencil

/-! ## Native PF heat state and its exact reciprocal-time boundary -/

/--
The native PF heat state, named here only to expose the theta-style question.
It is the already constructed intrinsic coarse/detail Hat heat flow.
-/
def nativePFHeatState
    {depth : ℕ}
    (time : ℝ)
    (state : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  hatHeat time state

/-- Exact coarse/detail expression for the native PF heat state. -/
theorem nativePFHeatState_eq
    {depth : ℕ}
    (time : ℝ)
    (state : RefinedCylinderSpace depth) :
    nativePFHeatState time state =
      coarseProjection state +
        heatDamping time • detail state :=
  rfl

/-- Native PF heat remains an exact additive-time semigroup. -/
theorem nativePFHeatState_add
    {depth : ℕ}
    (first second : ℝ)
    (state : RefinedCylinderSpace depth) :
    nativePFHeatState (first + second) state =
      nativePFHeatState first
        (nativePFHeatState second state) :=
  hatHeat_add first second state

/-- Native chirality commutes with the PF heat state. -/
theorem refinedReflect_nativePFHeatState
    {depth : ℕ}
    (time : ℝ)
    (state : RefinedCylinderSpace depth) :
    refinedReflect (nativePFHeatState time state) =
      nativePFHeatState time (refinedReflect state) :=
  refinedReflect_hatHeat time state

/-- Legal normalized hierarchy refinements are fixed by native PF heat. -/
@[simp]
theorem nativePFHeatState_normalizedRefine
    {depth : ℕ}
    (time : ℝ)
    (state : CylinderSpace depth) :
    nativePFHeatState time (normalizedRefine state) =
      normalizedRefine state :=
  hatHeat_normalizedRefine time state

/-- Time one is the unique positive fixed point of reciprocal time. -/
@[simp]
theorem nativePFHeatState_one_reciprocal
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    nativePFHeatState 1 state =
      nativePFHeatState (1 : ℝ)⁻¹ state := by
  simp

/--
At every other positive time, the two damping coefficients at `t` and `t⁻¹`
are distinct.
-/
theorem heatDamping_ne_reciprocal
    {time : ℝ}
    (htime : 0 < time)
    (htime_ne_one : time ≠ 1) :
    heatDamping time ≠
      heatDamping time⁻¹ := by
  intro heq
  have harg :
      -time = -(time⁻¹) := by
    exact Real.exp_injective heq
  have htime_inv :
      time = time⁻¹ := by
    linarith
  have hmul :
      time * time = 1 := by
    have hmul_raw :
        time * time = time⁻¹ * time :=
      congrArg (fun value : ℝ => value * time)
        htime_inv
    calc
      time * time = time⁻¹ * time := hmul_raw
      _ = 1 := by
        exact inv_mul_cancel₀ htime.ne'
  have : time = 1 := by
    nlinarith [sq_nonneg (time - 1)]
  exact htime_ne_one this

/-- A refined state equals its coarse projection exactly when detail vanishes. -/
theorem detail_eq_zero_iff_eq_coarseProjection
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    detail state = 0 ↔
      state = coarseProjection state := by
  constructor
  · intro hdetail
    have hsplit := coarse_add_detail state
    rw [hdetail, add_zero] at hsplit
    exact hsplit.symm
  · intro hstate
    exact sub_eq_zero.mpr hstate

/--
Sharp reciprocal-time rigidity for the current native PF heat.

Away from `t = 1`, a state is unchanged by `t ↔ t⁻¹` precisely when it has
no Hat detail.  Therefore the current coarse/detail heat cannot itself be a
nontrivial self-dual theta heat kernel.
-/
theorem nativePFHeatState_reciprocal_eq_iff
    {depth : ℕ}
    {time : ℝ}
    (htime : 0 < time)
    (htime_ne_one : time ≠ 1)
    (state : RefinedCylinderSpace depth) :
    nativePFHeatState time state =
        nativePFHeatState time⁻¹ state ↔
      detail state = 0 := by
  constructor
  · intro heq
    have hdetail :=
      congrArg detail heq
    change
      detail (hatHeat time state) =
        detail (hatHeat time⁻¹ state) at hdetail
    rw [detail_hatHeat, detail_hatHeat] at hdetail
    have hzero :
        (heatDamping time -
            heatDamping time⁻¹) •
          detail state = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hdetail
    exact
      (smul_eq_zero.mp hzero).resolve_left
        (sub_ne_zero.mpr
          (heatDamping_ne_reciprocal
            htime htime_ne_one))
  · intro hdetail
    rw [nativePFHeatState_eq,
      nativePFHeatState_eq, hdetail]
    simp

/-- Equivalent geometric form of reciprocal-time rigidity. -/
theorem nativePFHeatState_reciprocal_eq_iff_coarse
    {depth : ℕ}
    {time : ℝ}
    (htime : 0 < time)
    (htime_ne_one : time ≠ 1)
    (state : RefinedCylinderSpace depth) :
    nativePFHeatState time state =
        nativePFHeatState time⁻¹ state ↔
      state = coarseProjection state := by
  rw [nativePFHeatState_reciprocal_eq_iff
    htime htime_ne_one]
  exact detail_eq_zero_iff_eq_coarseProjection state

/--
Contrapositive form: every nonzero Hat-detail state witnesses failure of a
reciprocal-time theta law for the current PF heat.
-/
theorem nativePFHeatState_not_reciprocal_of_detail_ne_zero
    {depth : ℕ}
    {time : ℝ}
    (htime : 0 < time)
    (htime_ne_one : time ≠ 1)
    {state : RefinedCylinderSpace depth}
    (hdetail : detail state ≠ 0) :
    nativePFHeatState time state ≠
      nativePFHeatState time⁻¹ state := by
  intro heq
  exact hdetail
    ((nativePFHeatState_reciprocal_eq_iff
      htime htime_ne_one state).mp heq)

/-! ## What Gamma and Euler currently contribute to reflection -/

/--
The positive-real native Gamma action follows the same hierarchy damping.
It supplies Mellin moments of PF heat, but no additional reciprocal-time
channel.
-/
theorem nativeRealGammaIntegral_scale_covariance
    {depth : ℕ}
    (parameter : ℝ)
    (step : ℕ)
    (state : RefinedCylinderSpace depth) :
    nativeRealGammaIntegral parameter
        (nativeScaleHeat step state) =
      hierarchyDamping ^ step •
        nativeRealGammaIntegral parameter state :=
  nativeRealGammaIntegral_nativeScaleHeat
    parameter step state

/--
The currently proved all-prime analytic Euler domain is one-sided under
critical reflection: if `k ≥ 2`, then `1 - k` is strictly negative.
-/
theorem reflectedAnalyticEulerExponent_negative
    (exponent : ℕ+)
    (hexponent : 2 ≤ exponent.1) :
    (1 : ℤ) - (exponent.1 : ℤ) < 0 := by
  omega

/--
Consequently no positive natural exponent realizes the critical reflection
of an exponent in the proved analytic Euler domain.
-/
theorem no_positiveAnalyticEulerExponent_reflect
    (exponent : ℕ+)
    (hexponent : 2 ≤ exponent.1) :
    ¬ ∃ reflected : ℕ+,
        (reflected.1 : ℤ) =
          (1 : ℤ) - (exponent.1 : ℤ) := by
  intro hreflected
  rcases hreflected with ⟨reflected, hreflected⟩
  have hpositive :
      0 < (reflected.1 : ℤ) := by
    exact_mod_cast reflected.2
  have hnegative :=
    reflectedAnalyticEulerExponent_negative
      exponent hexponent
  omega

end

end AnalyticEEP
end HatHull
end EEPRH
