import EEPRH.AnalyticEEP.NativeFiniteFourierScaleKernel
import EEPRH.AnalyticEEP.NativeSelfDualThetaKernel

/-!
# A finite native Poisson family and the exact finite/infinite boundary

This module combines two independently proved pieces of native EEP scale
analysis:

* the exact finite cyclic Fourier theory in
  `NativeFiniteFourierScaleKernel`; and
* the convergent, reflection-symmetric integral Hat hierarchy kernel in
  `NativeSelfDualThetaKernel`.

For every positive finite cycle we construct a nonconstant positive-time
family whose reciprocal-time transform is *exactly* normalized native
Fourier.  At time `1` the family is the previously constructed self-dual
finite Poisson kernel.  Pairing it with the central infinite Hat hierarchy
kernel gives a native finite/infinite Poisson--theta state with exact
reciprocal covariance and exact hierarchy reflection.

The last section proves why this is not yet an infinite Poisson summation
theorem: a finite cyclic scale orbit cannot embed directly into the
unquotiented infinite marked Hat orbit while preserving its full-period
shift.  A genuine limit therefore needs nonperiodic refinement/renormalizing
maps; it cannot be obtained by identifying the cyclic wrap with the infinite
scale shift.

No complex carrier, Gamma, zeta, Xi, RH statement, infinite theta identity,
or desired functional equation is imported or assumed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePoissonThetaBridge

open scoped BigOperators
open NativeSpectralParameterPlane
open NativeFiniteFourierScaleKernel

noncomputable section

/-! ## Normalized finite native Fourier -/

/-- Raw native Fourier divided by the positive square root of the cycle. -/
def normalizedFourier
    {cycle : ℕ}
    (_hcycle : 0 < cycle)
    (state : Fin cycle → ParameterPlane) :
    Fin cycle → ParameterPlane :=
  fun frequency =>
    (Real.sqrt cycle)⁻¹ •
      fourierRaw state frequency

/-- The positive normalization factor on every nonempty finite cycle. -/
theorem sqrt_cycle_pos
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    0 < Real.sqrt cycle := by
  exact Real.sqrt_pos.2
    (by exact_mod_cast hcycle)

/-- The delta channel in the normalization exchanged with the unit channel. -/
def normalizedDeltaChannel
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    Fin cycle → ParameterPlane :=
  fun index =>
    Real.sqrt cycle •
      deltaKernel hcycle index

/-- Normalized Fourier is additive. -/
theorem normalizedFourier_add
    {cycle : ℕ}
    (hcycle : 0 < cycle)
    (left right : Fin cycle → ParameterPlane) :
    normalizedFourier hcycle
        (fun index => left index + right index) =
      fun frequency =>
        normalizedFourier hcycle left frequency +
          normalizedFourier hcycle right frequency := by
  funext frequency
  unfold normalizedFourier
  rw [congrFun (fourierRaw_add left right) frequency]
  exact smul_add _ _ _

/-- Normalized Fourier commutes with real scalar multiplication. -/
theorem normalizedFourier_smul
    {cycle : ℕ}
    (hcycle : 0 < cycle)
    (scalar : ℝ)
    (state : Fin cycle → ParameterPlane) :
    normalizedFourier hcycle
        (fun index => scalar • state index) =
      fun frequency =>
        scalar •
          normalizedFourier hcycle state frequency := by
  funext frequency
  unfold normalizedFourier
  rw [congrFun (fourierRaw_smul scalar state)
    frequency]
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- Normalized Fourier sends the normalized delta channel to the unit channel. -/
theorem normalizedFourier_deltaChannel
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    normalizedFourier hcycle
        (normalizedDeltaChannel hcycle) =
      constantKernel := by
  have hsqrt_ne :
      Real.sqrt cycle ≠ 0 :=
    ne_of_gt (sqrt_cycle_pos hcycle)
  rw [show
      normalizedDeltaChannel hcycle =
        fun index =>
          Real.sqrt cycle •
            deltaKernel hcycle index by
      rfl]
  rw [normalizedFourier_smul]
  funext frequency
  unfold normalizedFourier
  rw [congrFun
    (fourierRaw_deltaKernel hcycle)
    frequency]
  rw [smul_smul, mul_inv_cancel₀ hsqrt_ne,
    one_smul]

/-- Normalized Fourier sends the unit channel back to normalized delta. -/
theorem normalizedFourier_constantKernel
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    normalizedFourier hcycle
        (constantKernel :
          Fin cycle → ParameterPlane) =
      normalizedDeltaChannel hcycle := by
  have hsqrt_ne :
      Real.sqrt cycle ≠ 0 :=
    ne_of_gt (sqrt_cycle_pos hcycle)
  have hsqrt_sq :
      Real.sqrt cycle * Real.sqrt cycle =
        (cycle : ℝ) :=
    Real.mul_self_sqrt
      (by exact_mod_cast (Nat.zero_le cycle))
  funext frequency
  unfold normalizedFourier
  rw [congrFun
    (fourierRaw_constantKernel hcycle)
    frequency]
  unfold normalizedDeltaChannel
  rw [smul_smul]
  congr 1
  calc
    (Real.sqrt cycle)⁻¹ * (cycle : ℝ) =
        (Real.sqrt cycle)⁻¹ *
          (Real.sqrt cycle *
            Real.sqrt cycle) := by
      rw [hsqrt_sq]
    _ = Real.sqrt cycle := by
      field_simp

/-! ## A nonconstant positive-time reciprocal family -/

/--
Weight of the normalized delta channel.

The factor `2` normalizes the central time `1` to coefficient `1`.
-/
def forwardWeight (time : ℝ) : ℝ :=
  2 * time / (1 + time)

/-- Weight of the constant channel. -/
def reverseWeight (time : ℝ) : ℝ :=
  2 / (1 + time)

/-- Both channels coincide at the self-dual time. -/
@[simp]
theorem forwardWeight_one :
    forwardWeight 1 = 1 := by
  norm_num [forwardWeight]

@[simp]
theorem reverseWeight_one :
    reverseWeight 1 = 1 := by
  norm_num [reverseWeight]

/-- Reciprocal time exchanges the forward and reverse weights. -/
theorem forwardWeight_inv
    {time : ℝ}
    (htime : 0 < time) :
    forwardWeight time⁻¹ =
      reverseWeight time := by
  have htime_ne : time ≠ 0 := ne_of_gt htime
  have hdenom :
      1 + time ≠ 0 := by linarith
  unfold forwardWeight reverseWeight
  field_simp
  ring

/-- Reciprocal time exchanges the reverse and forward weights. -/
theorem reverseWeight_inv
    {time : ℝ}
    (htime : 0 < time) :
    reverseWeight time⁻¹ =
      forwardWeight time := by
  have htime_ne : time ≠ 0 := ne_of_gt htime
  have hdenom :
      1 + time ≠ 0 := by linarith
  unfold forwardWeight reverseWeight
  field_simp
  ring

/-- Both native channel weights are strictly positive at positive time. -/
theorem nativeWeights_pos
    {time : ℝ}
    (htime : 0 < time) :
    0 < forwardWeight time ∧
      0 < reverseWeight time := by
  constructor
  · unfold forwardWeight
    positivity
  · unfold reverseWeight
    positivity

/--
Continuity expressed in the four intrinsic real coordinates of the EEP
parameter plane.  This avoids installing an external topology on the native
quadratic carrier.
-/
def CoordinatewiseContinuousAt
    (family : ℝ → ParameterPlane)
    (time : ℝ) :
    Prop :=
  ContinuousAt
      (fun t => coord00 (family t)) time ∧
    ContinuousAt
      (fun t => coord01 (family t)) time ∧
    ContinuousAt
      (fun t => coord10 (family t)) time ∧
    ContinuousAt
      (fun t => coord11 (family t)) time

/--
The finite positive-time native Poisson family.

It lives entirely in the intrinsic EEP parameter plane.  Reciprocal time
exchanges its normalized delta and constant channels.
-/
def finitePoissonThetaKernel
    {cycle : ℕ}
    (hcycle : 0 < cycle)
    (time : ℝ) :
    Fin cycle → ParameterPlane :=
  fun index =>
    forwardWeight time •
        normalizedDeltaChannel hcycle index +
      reverseWeight time •
        constantKernel index

/-- The finite family is continuous at every positive time in all EEP coordinates. -/
theorem finitePoissonThetaKernel_coordinatewise_continuousAt
    {cycle : ℕ}
    (hcycle : 0 < cycle)
    (index : Fin cycle)
    {time : ℝ}
    (htime : 0 < time) :
    CoordinatewiseContinuousAt
      (fun t =>
        finitePoissonThetaKernel hcycle t index)
      time := by
  have hdenom :
      1 + time ≠ 0 := by
    linarith
  constructor
  · simp only [finitePoissonThetaKernel, coord00]
    unfold forwardWeight reverseWeight
    fun_prop
  constructor
  · simp only [finitePoissonThetaKernel, coord01]
    unfold forwardWeight reverseWeight
    fun_prop
  constructor
  · simp only [finitePoissonThetaKernel, coord10]
    unfold forwardWeight reverseWeight
    fun_prop
  · simp only [finitePoissonThetaKernel, coord11]
    unfold forwardWeight reverseWeight
    fun_prop

/-- At time `1` the family is exactly the finite self-dual scale kernel. -/
theorem finitePoissonThetaKernel_one
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    finitePoissonThetaKernel hcycle 1 =
      nativeScaleKernel hcycle := by
  funext index
  simp [finitePoissonThetaKernel,
    normalizedDeltaChannel, nativeScaleKernel]

/-- Exact finite reciprocal-time Poisson/Fourier covariance. -/
theorem finitePoissonThetaKernel_reciprocal
    {cycle : ℕ}
    (hcycle : 0 < cycle)
    {time : ℝ}
    (htime : 0 < time) :
    finitePoissonThetaKernel hcycle time⁻¹ =
      normalizedFourier hcycle
        (finitePoissonThetaKernel hcycle time) := by
  rw [show
      finitePoissonThetaKernel hcycle time =
        fun index =>
          forwardWeight time •
              normalizedDeltaChannel hcycle index +
            reverseWeight time •
              constantKernel index by
      rfl]
  rw [normalizedFourier_add,
    normalizedFourier_smul,
    normalizedFourier_smul,
    normalizedFourier_deltaChannel,
    normalizedFourier_constantKernel]
  funext index
  simp only [finitePoissonThetaKernel,
    forwardWeight_inv htime,
    reverseWeight_inv htime]
  ac_rfl

/-- The central kernel is fixed by normalized native Fourier. -/
theorem finitePoissonThetaKernel_one_fixed
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    normalizedFourier hcycle
        (finitePoissonThetaKernel hcycle 1) =
      finitePoissonThetaKernel hcycle 1 := by
  rw [← finitePoissonThetaKernel_reciprocal
    hcycle (show (0 : ℝ) < 1 by norm_num)]
  norm_num

/-! ## Coupling to the genuine infinite Hat hierarchy kernel -/

/-- Finite phase data paired with a genuine infinite Hat hierarchy state. -/
@[ext]
structure NativePoissonThetaState
    (cycle : ℕ) where
  finiteState :
    Fin cycle → ParameterPlane
  hierarchyState :
    TwoSidedScaleHilbert

/--
The strongest current finite/infinite native family: the nontrivial finite
Poisson channel is paired with the independently constructed central
self-dual Hat hierarchy kernel.
-/
def nativePoissonThetaState
    {cycle : ℕ}
    (hcycle : 0 < cycle)
    (time : ℝ) :
    NativePoissonThetaState cycle where
  finiteState :=
    finitePoissonThetaKernel hcycle time
  hierarchyState :=
    nativeSelfDualKernel 0

/-- Reflection applies normalized Fourier to the finite channel. -/
def reflectNativePoissonThetaState
    {cycle : ℕ}
    (hcycle : 0 < cycle)
    (state : NativePoissonThetaState cycle) :
    NativePoissonThetaState cycle where
  finiteState :=
    normalizedFourier hcycle state.finiteState
  hierarchyState :=
    state.hierarchyState

/-- Exact reciprocal covariance of the combined native state. -/
theorem nativePoissonThetaState_reciprocal
    {cycle : ℕ}
    (hcycle : 0 < cycle)
    {time : ℝ}
    (htime : 0 < time) :
    nativePoissonThetaState hcycle time⁻¹ =
      reflectNativePoissonThetaState hcycle
        (nativePoissonThetaState hcycle time) := by
  apply NativePoissonThetaState.ext
  · exact
      finitePoissonThetaKernel_reciprocal
        hcycle htime
  · rfl

/-- Reflection is involutive on the constructed positive-time family. -/
theorem nativePoissonThetaState_reflect_reflect
    {cycle : ℕ}
    (hcycle : 0 < cycle)
    {time : ℝ}
    (htime : 0 < time) :
    reflectNativePoissonThetaState hcycle
        (reflectNativePoissonThetaState hcycle
          (nativePoissonThetaState hcycle time)) =
      nativePoissonThetaState hcycle time := by
  rw [← nativePoissonThetaState_reciprocal
    hcycle htime]
  rw [← nativePoissonThetaState_reciprocal
    hcycle (inv_pos.mpr htime)]
  rw [inv_inv]

/-- The hierarchy channel is independently fixed by scale reflection. -/
theorem nativePoissonThetaState_hierarchy_reflection
    {cycle : ℕ}
    (hcycle : 0 < cycle)
    (time : ℝ) :
    reflectedNativeSelfDualKernel 0 =
      (nativePoissonThetaState hcycle time).hierarchyState := by
  exact nativeSelfDualKernel_zero_reflection

/-! ## The exact obstruction to a direct finite/infinite identification -/

/-- Iterating native inflation translates the marked hierarchy by the period. -/
theorem shift_iterate_markedScaleHierarchy
    (center : ℤ) :
    ∀ period : ℕ,
      (TwoSidedHierarchy.shift^[period])
          (markedScaleHierarchy center) =
        markedScaleHierarchy
          (center - period) := by
  intro period
  induction period generalizing center with
  | zero =>
      simp
  | succ period ih =>
      rw [Function.iterate_succ_apply,
        shift_markedScaleHierarchy, ih]
      congr 1
      push_cast
      ring

/-- No positive native scale period fixes a marked infinite Hat hierarchy. -/
theorem markedScaleHierarchy_no_positive_period
    (center : ℤ)
    {period : ℕ}
    (hperiod : 0 < period) :
    (TwoSidedHierarchy.shift^[period])
          (markedScaleHierarchy center) ≠
      markedScaleHierarchy center := by
  rw [shift_iterate_markedScaleHierarchy]
  intro heq
  have hcenter :=
    markedScaleHierarchy_injective heq
  have hperiod_zero :
      (period : ℤ) = 0 := by
    linarith
  have hperiod_pos :
      (0 : ℤ) < period := by
    exact_mod_cast hperiod
  exact (ne_of_gt hperiod_pos) hperiod_zero

/--
An exact cyclic wrap cannot be identified with the unquotiented marked
infinite Hat orbit while preserving native scale shift.

This is the concrete missing compatibility behind a continuous/infinite
Poisson bridge: finite approximants require nonperiodic refinement or
renormalization maps, not a direct periodic embedding.
-/
theorem no_exact_cyclic_marker_wrap
    {cycle : ℕ}
    (hcycle : 0 < cycle)
    (liftZero : TwoSidedHierarchy)
    (hzero :
      liftZero = markedScaleHierarchy 0) :
    (TwoSidedHierarchy.shift^[cycle]) liftZero ≠
      liftZero := by
  subst liftZero
  exact
    markedScaleHierarchy_no_positive_period
      0 hcycle

/-!
## Exact boundary

The positive-time finite family and its reciprocal Fourier covariance are
fully constructed, and its infinite Hat component is a genuine convergent
self-dual state.  What is *not* constructed is a continuous family in the
infinite hierarchy Hilbert space agreeing with every translated integral
kernel and intertwining reciprocal time with a bounded scale-reflection
operator.

The no-period theorem above rules out the most direct attempted bridge:
identifying cyclic wraparound with the unquotiented integral marker orbit.
A later infinite Poisson theorem must supply compatible nonperiodic
refinement/renormalization maps and prove convergence through them.
-/

end

end NativePoissonThetaBridge
end AnalyticEEP
end HatHull
end EEPRH
