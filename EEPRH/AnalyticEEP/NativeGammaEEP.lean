import EEPRH.AnalyticEEP.NativeArchimedeanIntegral

/-!
# Native integral Gamma moments on the Hat scale ray

This module constructs the positive-integral part of a Gamma factor directly
from the intrinsic Hat heat trajectory.  For `order : ℕ`, the scalar moment

`∫ t in (0,∞), t ^ order * heatDamping t`

is proved integrable and equal to `order !` without importing or using
Mathlib's Gamma function.  The corresponding `GammaEEP` value is this moment
embedded on the scalar line of the quadratic Hat coefficient plane.

We also integrate the same moment against a finite-cylinder Hat detail state.
The result is exactly `order ! • detail state`; hence it commutes with
chirality, transforms covariantly under native integer-scale heat, and
vanishes on legal PF-normalized refinements.

The achieved domain is the positive integral Gamma ray, indexed so that
`gammaEEP order` represents the classical indexing convention
`Γ(order + 1)`.  No interpolation to arbitrary positive real parameters,
analytic continuation, zeta function, Xi function, or spectral determinant
is defined here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open Real Set Filter MeasureTheory
open scoped Topology QuadraticAlgebra

noncomputable section

/-! ## A native antiderivative for every integral heat moment -/

/--
Polynomial tail paired with the Hat heat damping.  It is defined recursively
so that its derivative is `tail order - t ^ order`.
-/
def nativeMomentTail : ℕ → ℝ → ℝ
  | 0, _ => 1
  | order + 1, time =>
      time ^ (order + 1) +
        (order + 1 : ℝ) * nativeMomentTail order time

@[simp]
theorem nativeMomentTail_zero (time : ℝ) :
    nativeMomentTail 0 time = 1 :=
  rfl

@[simp]
theorem nativeMomentTail_succ
    (order : ℕ) (time : ℝ) :
    nativeMomentTail (order + 1) time =
      time ^ (order + 1) +
        (order + 1 : ℝ) * nativeMomentTail order time :=
  rfl

/-- Exact derivative identity for the recursively constructed moment tail. -/
theorem hasDerivAt_nativeMomentTail
    (order : ℕ) (time : ℝ) :
    HasDerivAt
      (nativeMomentTail order)
      (nativeMomentTail order time - time ^ order)
      time := by
  induction order with
  | zero =>
      have h :=
        hasDerivAt_const time (1 : ℝ)
      have hfun :
          (fun _ : ℝ => (1 : ℝ)) =ᶠ[nhds time]
            nativeMomentTail 0 :=
        Filter.Eventually.of_forall
          (fun _ => rfl)
      have h' :=
        h.congr_of_eventuallyEq hfun
      simpa [nativeMomentTail] using h'
  | succ order ih =>
      have hpow :
          HasDerivAt
            (fun x : ℝ => x ^ (order + 1))
            ((order + 1 : ℝ) * time ^ order)
            time := by
        convert!
          (hasDerivAt_id time).pow (order + 1)
          using 1
        all_goals simp
      have htail :=
        ih.const_mul (order + 1 : ℝ)
      have hsum :
          HasDerivAt
            (fun x : ℝ =>
              x ^ (order + 1) +
                (order + 1 : ℝ) *
                  nativeMomentTail order x)
            ((order + 1 : ℝ) * time ^ order +
              (order + 1 : ℝ) *
                (nativeMomentTail order time -
                  time ^ order))
            time :=
        hpow.add htail
      have hfun :
          (fun x : ℝ =>
            x ^ (order + 1) +
              (order + 1 : ℝ) *
                nativeMomentTail order x) =ᶠ[nhds time]
            nativeMomentTail (order + 1) :=
        Filter.Eventually.of_forall
          (fun _ => rfl)
      have hsum' :=
        hsum.congr_of_eventuallyEq hfun
      have hderiv :
          (order + 1 : ℝ) * time ^ order +
                (order + 1 : ℝ) *
                  (nativeMomentTail order time -
                    time ^ order) =
            nativeMomentTail (order + 1) time -
              time ^ (order + 1) := by
        simp only [nativeMomentTail_succ]
        ring
      rwa [hderiv] at hsum'

/-- Value of the moment tail at the origin. -/
@[simp]
theorem nativeMomentTail_at_zero
    (order : ℕ) :
    nativeMomentTail order 0 =
      (Nat.factorial order : ℝ) := by
  induction order with
  | zero =>
      simp [nativeMomentTail]
  | succ order ih =>
      rw [nativeMomentTail_succ, ih]
      simp [Nat.factorial_succ]

/--
The exponentially damped moment tail tends to zero along the native positive
scale ray.
-/
theorem nativeMomentTail_mul_heatDamping_tendsto_zero
    (order : ℕ) :
    Tendsto
      (fun time : ℝ =>
        nativeMomentTail order time *
          heatDamping time)
      atTop (nhds 0) := by
  induction order with
  | zero =>
      simpa [nativeMomentTail, heatDamping] using
        Real.tendsto_exp_neg_atTop_nhds_zero
  | succ order ih =>
      have hpow :
          Tendsto
            (fun time : ℝ =>
              time ^ (order + 1) *
                Real.exp (-time))
            atTop (nhds 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
          (order + 1)
      have htail :
          Tendsto
            (fun time : ℝ =>
              (order + 1 : ℝ) *
                (nativeMomentTail order time *
                  Real.exp (-time)))
            atTop (nhds 0) := by
        simpa [heatDamping] using
          ih.const_mul (order + 1 : ℝ)
      simpa only [add_zero] using
        (hpow.add htail).congr
          (fun time => by
            simp [nativeMomentTail, heatDamping,
              pow_succ]
            ring)

/-- Native antiderivative of the nonnegative integral heat moment. -/
def nativeMomentPrimitive
    (order : ℕ) (time : ℝ) :
    ℝ :=
  -Real.exp (-time) * nativeMomentTail order time

/-- The native primitive differentiates to the integral heat moment. -/
theorem hasDerivAt_nativeMomentPrimitive
    (order : ℕ) (time : ℝ) :
    HasDerivAt
      (nativeMomentPrimitive order)
      (time ^ order * heatDamping time)
      time := by
  have hexp :
      HasDerivAt
        (fun x : ℝ => -Real.exp (-x))
        (Real.exp (-time))
        time := by
    convert!
      (((hasDerivAt_id time).const_mul (-1 : ℝ)).exp.const_mul
        (-1 : ℝ)) using 1
    · simp
    · simp
  have htail :=
    hasDerivAt_nativeMomentTail order time
  convert! hexp.mul htail using 1
  · simp [heatDamping]
    ring

/-- The native moment primitive vanishes at infinite Hat scale. -/
theorem nativeMomentPrimitive_tendsto_zero
    (order : ℕ) :
    Tendsto
      (nativeMomentPrimitive order)
      atTop (nhds 0) := by
  have h :=
    (nativeMomentTail_mul_heatDamping_tendsto_zero
      order).neg
  simpa only [neg_zero] using
    h.congr
      (fun time => by
        simp [nativeMomentPrimitive, heatDamping]
        ring)

/-! ## Scalar native Gamma moments -/

/-- Scalar Mellin moment of the intrinsic Hat heat damping. -/
def nativeGammaMomentIntegrand
    (order : ℕ) (time : ℝ) :
    ℝ :=
  time ^ order * heatDamping time

/-- Every positive-integral native Gamma moment is integrable. -/
theorem nativeGammaMomentIntegrable
    (order : ℕ) :
    IntegrableOn
      (nativeGammaMomentIntegrand order)
      (Ioi 0) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (g := nativeMomentPrimitive order)
    (l := 0)
  · intro time _
    exact hasDerivAt_nativeMomentPrimitive order time
  · intro time htime
    exact mul_nonneg
      (pow_nonneg htime.le order)
      (Real.exp_nonneg _)
  · exact nativeMomentPrimitive_tendsto_zero order

/--
Exact scalar value of the native heat moment, proved from the primitive rather
than imported Gamma theory.
-/
theorem integral_nativeGammaMomentIntegrand
    (order : ℕ) :
    (∫ time : ℝ in Ioi 0,
      nativeGammaMomentIntegrand order time) =
      (Nat.factorial order : ℝ) := by
  have h :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := (0 : ℝ))
      (f := nativeMomentPrimitive order)
      (f' := nativeGammaMomentIntegrand order)
      (m := (0 : ℝ))
      (fun time _ =>
        hasDerivAt_nativeMomentPrimitive order time)
      (nativeGammaMomentIntegrable order)
      (nativeMomentPrimitive_tendsto_zero order)
  simpa [nativeMomentPrimitive] using h

/-- Finite-horizon scalar native Gamma moment. -/
def finiteNativeGammaMoment
    (order : ℕ) (horizon : ℝ) :
    ℝ :=
  ∫ time : ℝ in 0..horizon,
    nativeGammaMomentIntegrand order time

/--
Finite-horizon scalar moments converge to the exact factorial completion.
-/
theorem finiteNativeGammaMoment_tendsto_factorial
    (order : ℕ) :
    Tendsto
      (finiteNativeGammaMoment order)
      atTop
      (nhds (Nat.factorial order : ℝ)) := by
  have h :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi
      (f := nativeGammaMomentIntegrand order)
      0
      (nativeGammaMomentIntegrable order)
      tendsto_id
  rw [integral_nativeGammaMomentIntegrand] at h
  exact h

/-- Native Hat/EEP scalar line. -/
def nativeEEPScalar (value : ℝ) : Hat.Coeff ℝ :=
  Hat.mk value 0

/--
Positive-integral Gamma factor inside the native quadratic Hat plane.
`gammaEEP order` is the intrinsic counterpart of `Γ(order + 1)`.
-/
def gammaEEP (order : ℕ) : Hat.Coeff ℝ :=
  nativeEEPScalar
    (∫ time : ℝ in Ioi 0,
      nativeGammaMomentIntegrand order time)

/-- Exact factorial evaluation of the native integral Gamma factor. -/
theorem gammaEEP_eq_factorial
    (order : ℕ) :
    gammaEEP order =
      nativeEEPScalar
        (Nat.factorial order : ℝ) := by
  rw [gammaEEP, integral_nativeGammaMomentIntegrand]

/-- Native Gamma normalization: the zero-th heat moment has unit mass. -/
@[simp]
theorem gammaEEP_zero :
    gammaEEP 0 = 1 := by
  rw [gammaEEP_eq_factorial]
  ext <;> simp [nativeEEPScalar]

/--
Gamma functional equation on the achieved positive-integral domain.
-/
theorem gammaEEP_succ
    (order : ℕ) :
    gammaEEP (order + 1) =
      nativeEEPScalar (order + 1 : ℝ) *
        gammaEEP order := by
  rw [gammaEEP_eq_factorial, gammaEEP_eq_factorial]
  change
    Hat.mk (Nat.factorial (order + 1) : ℝ) 0 =
      Hat.mk (order + 1 : ℝ) 0 *
        Hat.mk (Nat.factorial order : ℝ) 0
  rw [Hat.mk_mul_mk]
  ext <;> simp [Nat.factorial_succ]

/-- The real scalar coordinate of every integral native Gamma value is positive. -/
theorem gammaEEP_re_pos
    (order : ℕ) :
    0 < (gammaEEP order).re := by
  rw [gammaEEP_eq_factorial]
  simp only [nativeEEPScalar, Hat.mk_re]
  exact_mod_cast Nat.factorial_pos order

/-- Native Gamma has no zero on its achieved positive-integral ray. -/
theorem gammaEEP_ne_zero
    (order : ℕ) :
    gammaEEP order ≠ 0 := by
  intro hzero
  have hre :
      (gammaEEP order).re = (0 : Hat.Coeff ℝ).re :=
    congrArg QuadraticAlgebra.re hzero
  have : (gammaEEP order).re = 0 := by
    simpa using hre
  linarith [gammaEEP_re_pos order]

/--
Apart from the standard `0! = 1!` collision, the native integral Gamma ray
has no collisions.
-/
theorem gammaEEP_injective_above_one
    {left right : ℕ}
    (hlarge : 1 < left ∨ 1 < right) :
    gammaEEP left = gammaEEP right ↔
      left = right := by
  constructor
  · intro heq
    rw [gammaEEP_eq_factorial,
      gammaEEP_eq_factorial] at heq
    have hre :
        (Nat.factorial left : ℝ) =
          (Nat.factorial right : ℝ) := by
      exact congrArg QuadraticAlgebra.re heq
    have hfactorial :
        Nat.factorial left =
          Nat.factorial right := by
      exact_mod_cast hre
    exact
      (Nat.factorial_inj' hlarge).mp
        hfactorial
  · rintro rfl
    rfl

/-- Chirality fixes every native scalar Gamma factor. -/
@[simp]
theorem conj_gammaEEP
    (order : ℕ) :
    Hat.conj (gammaEEP order) =
      gammaEEP order := by
  rw [gammaEEP_eq_factorial]
  simp [nativeEEPScalar]

/-! ## Hat-state-valued Gamma moments -/

/-- Mellin-weighted native Hat detail trajectory. -/
def nativeGammaTrajectory
    {depth : ℕ}
    (order : ℕ)
    (state : RefinedCylinderSpace depth)
    (time : ℝ) :
    RefinedCylinderSpace depth :=
  nativeGammaMomentIntegrand order time •
    detail state

/-- Every Hat-state-valued integral Gamma trajectory is Bochner integrable. -/
theorem nativeGammaTrajectory_integrable
    {depth : ℕ}
    (order : ℕ)
    (state : RefinedCylinderSpace depth) :
    IntegrableOn
      (nativeGammaTrajectory order state)
      (Ioi 0) := by
  exact
    (nativeGammaMomentIntegrable order).smul_const
      (detail state)

/-- Completed positive-integral Gamma action on one Hat detail state. -/
def nativeGammaIntegral
    {depth : ℕ}
    (order : ℕ)
    (state : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  ∫ time : ℝ in Ioi 0,
    nativeGammaTrajectory order state time

/-- Exact factorial law for the completed state-valued Gamma action. -/
theorem nativeGammaIntegral_eq
    {depth : ℕ}
    (order : ℕ)
    (state : RefinedCylinderSpace depth) :
    nativeGammaIntegral order state =
      (Nat.factorial order : ℝ) •
        detail state := by
  unfold nativeGammaIntegral nativeGammaTrajectory
  rw [_root_.integral_smul_const]
  rw [integral_nativeGammaMomentIntegrand]

/--
The completed native Gamma action vanishes exactly when the underlying Hat
detail vanishes.
-/
theorem nativeGammaIntegral_eq_zero_iff
    {depth : ℕ}
    (order : ℕ)
    (state : RefinedCylinderSpace depth) :
    nativeGammaIntegral order state = 0 ↔
      detail state = 0 := by
  rw [nativeGammaIntegral_eq]
  exact smul_eq_zero.trans
    (or_iff_right
      (by
        exact_mod_cast
          (Nat.factorial_ne_zero order)))

/-- Finite-horizon state-valued native Gamma moment. -/
def finiteNativeGammaIntegral
    {depth : ℕ}
    (order : ℕ)
    (horizon : ℝ)
    (state : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  ∫ time : ℝ in 0..horizon,
    nativeGammaTrajectory order state time

/--
Finite-horizon state-valued moments converge to the completed native Gamma
action.
-/
theorem finiteNativeGammaIntegral_tendsto
    {depth : ℕ}
    (order : ℕ)
    (state : RefinedCylinderSpace depth) :
    Tendsto
      (fun horizon : ℝ =>
        finiteNativeGammaIntegral
          order horizon state)
      atTop
      (nhds (nativeGammaIntegral order state)) := by
  exact
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi
      (f := nativeGammaTrajectory order state)
      0
      (nativeGammaTrajectory_integrable order state)
      tendsto_id

/-- State-valued native Gamma normalization recovers exactly the Hat detail. -/
@[simp]
theorem nativeGammaIntegral_zero
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    nativeGammaIntegral 0 state =
      detail state := by
  rw [nativeGammaIntegral_eq]
  simp

/-- State-valued Gamma recurrence on the positive-integral domain. -/
theorem nativeGammaIntegral_succ
    {depth : ℕ}
    (order : ℕ)
    (state : RefinedCylinderSpace depth) :
    nativeGammaIntegral (order + 1) state =
      (order + 1 : ℝ) •
        nativeGammaIntegral order state := by
  rw [nativeGammaIntegral_eq, nativeGammaIntegral_eq]
  simp only [Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  rw [smul_smul]

/-- The native Gamma action commutes with Hat chirality. -/
theorem refinedReflect_nativeGammaIntegral
    {depth : ℕ}
    (order : ℕ)
    (state : RefinedCylinderSpace depth) :
    refinedReflect
        (nativeGammaIntegral order state) =
      nativeGammaIntegral order
        (refinedReflect state) := by
  rw [nativeGammaIntegral_eq,
    nativeGammaIntegral_eq,
    refinedReflect_smul,
    refinedReflect_detail]

/--
The native Gamma action is covariant under every discrete hierarchy heat
scale.
-/
theorem nativeGammaIntegral_nativeScaleHeat
    {depth : ℕ}
    (order step : ℕ)
    (state : RefinedCylinderSpace depth) :
    nativeGammaIntegral order
        (nativeScaleHeat step state) =
      hierarchyDamping ^ step •
        nativeGammaIntegral order state := by
  rw [nativeGammaIntegral_eq,
    nativeGammaIntegral_eq,
    detail_nativeScaleHeat]
  simp [smul_smul, mul_comm]

/-- Legal PF-normalized refinements have no native Gamma detail component. -/
@[simp]
theorem nativeGammaIntegral_normalizedRefine
    {depth : ℕ}
    (order : ℕ)
    (state : CylinderSpace depth) :
    nativeGammaIntegral order
        (normalizedRefine state) =
      0 := by
  rw [nativeGammaIntegral_eq]
  have hdetail :
      detail (normalizedRefine state) = 0 := by
    unfold detail
    rw [coarseProjection_normalizedRefine]
    simp
  rw [hdetail, smul_zero]

end

end AnalyticEEP
end HatHull
end EEPRH
