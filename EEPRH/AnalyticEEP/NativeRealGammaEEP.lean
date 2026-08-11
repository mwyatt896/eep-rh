import EEPRH.AnalyticEEP.NativeGammaEEP
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Positive-real native Gamma moments on the Hat heat ray

This file extends the positive-integral construction in `NativeGammaEEP` to
every positive real parameter.  The construction remains intrinsic to the
real Hat heat law:

`Γ_EEP(s) = ∫ t in (0,∞), t ^ (s - 1) * exp (-t)`.

Here `^` is real power.  We prove convergence directly by splitting the heat
ray at one: local real-power integrability controls the origin, while
polynomial-versus-exponential asymptotics controls infinity.  We do not
import or invoke Mathlib's Gamma API.

The resulting moment is strictly positive, hence nonzero, and satisfies the
positive-real recurrence

`Γ_EEP(s + 1) = s * Γ_EEP(s)`.

Embedding the real moment on the scalar line of `Hat.Coeff ℝ` gives the
positive-real EEP factor.  No complex scalar, analytic continuation, zeta
function, Xi function, or spectral determinant is introduced here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open Real Set Filter MeasureTheory
open scoped Topology QuadraticAlgebra

noncomputable section

/-! ## Positive-real Mellin integrability -/

/-- Mellin-weighted intrinsic Hat heat damping at positive real parameter. -/
def nativeRealGammaIntegrand
    (parameter time : ℝ) :
    ℝ :=
  time ^ (parameter - 1) * heatDamping time

/--
At infinity, every real Mellin weight times the Hat heat damping is
exponentially dominated.  This proof uses only real-power asymptotics.
-/
theorem nativeRealGammaIntegrableOn_Ioi_one
    (parameter : ℝ) :
    IntegrableOn
      (nativeRealGammaIntegrand parameter)
      (Ioi 1) := by
  apply integrable_of_isBigO_exp_neg
    (a := (1 : ℝ))
    (b := (1 / 2 : ℝ))
  · norm_num
  · apply ContinuousOn.mul
    · intro time htime
      exact
        (continuousAt_id.rpow_const
          (Or.inl (by
            have : 0 < time := lt_of_lt_of_le zero_lt_one htime
            exact this.ne'))).continuousWithinAt
    · intro time _
      unfold heatDamping
      fun_prop
  · have hpower :
        (fun time : ℝ => time ^ (parameter - 1)) =o[atTop]
          (fun time : ℝ => Real.exp ((1 / 2 : ℝ) * time)) :=
      isLittleO_rpow_exp_pos_mul_atTop
        (parameter - 1)
        (by norm_num)
    have hheat :
        heatDamping =O[atTop] heatDamping :=
      Asymptotics.isBigO_refl _ _
    have hproduct :=
      hpower.mul_isBigO hheat
    have htarget :
        (fun time : ℝ =>
          Real.exp ((1 / 2 : ℝ) * time) *
            heatDamping time) =ᶠ[atTop]
        (fun time : ℝ =>
          Real.exp (-(1 / 2 : ℝ) * time)) := by
      filter_upwards with time
      unfold heatDamping
      rw [← Real.exp_add]
      congr 1
      ring
    exact
      (hproduct.congr' Filter.EventuallyEq.rfl htarget).isBigO

/--
The positive-real Mellin moment is integrable on the full nonnegative Hat
heat ray.
-/
theorem nativeRealGammaIntegrable
    {parameter : ℝ}
    (hparameter : 0 < parameter) :
    IntegrableOn
      (nativeRealGammaIntegrand parameter)
      (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    integrableOn_union]
  constructor
  · rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    apply IntegrableOn.mul_continuousOn
    · exact
        (intervalIntegrable_iff_integrableOn_Icc_of_le
          zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow'
            (by linarith : -1 < parameter - 1))
    · intro time _
      unfold heatDamping
      fun_prop
    · exact isCompact_Icc
  · exact nativeRealGammaIntegrableOn_Ioi_one parameter

/-! ## The positive-real native Gamma factor -/

/-- Positive-real native Gamma moment as a real scalar. -/
def nativeRealGamma
    (parameter : ℝ) :
    ℝ :=
  ∫ time : ℝ in Ioi 0,
    nativeRealGammaIntegrand parameter time

/-- The positive-real native Gamma moment is strictly positive. -/
theorem nativeRealGamma_pos
    {parameter : ℝ}
    (hparameter : 0 < parameter) :
    0 < nativeRealGamma parameter := by
  unfold nativeRealGamma
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsubset :
        Ioc (1 : ℝ) 2 ⊆
          Function.support
            (nativeRealGammaIntegrand parameter) ∩
              Ioi 0 := by
      intro time htime
      constructor
      · change
          nativeRealGammaIntegrand parameter time ≠ 0
        exact ne_of_gt
          (mul_pos
            (Real.rpow_pos_of_pos
              (zero_lt_one.trans htime.1)
              (parameter - 1))
            (Real.exp_pos _))
      · exact zero_lt_one.trans htime.1
    have hmono :
        volume (Ioc (1 : ℝ) 2) ≤
          volume
            (Function.support
              (nativeRealGammaIntegrand parameter) ∩
                Ioi 0) :=
      measure_mono hsubset
    have hpositive :
        0 < volume (Ioc (1 : ℝ) 2) := by
      simp
    exact lt_of_lt_of_le hpositive hmono
  · exact
      ae_restrict_of_forall_mem measurableSet_Ioi
        (fun time htime =>
          mul_nonneg
            (Real.rpow_nonneg htime.le _)
            (Real.exp_nonneg _))
  · exact nativeRealGammaIntegrable hparameter

/-- The positive-real native Gamma moment never vanishes. -/
theorem nativeRealGamma_ne_zero
    {parameter : ℝ}
    (hparameter : 0 < parameter) :
    nativeRealGamma parameter ≠ 0 :=
  ne_of_gt (nativeRealGamma_pos hparameter)

/-! ## Functional equation, proved by native heat integration by parts -/

/--
The boundary current `t^s exp(-t)` vanishes at the origin for positive
parameter.
-/
theorem nativeRealGamma_boundary_zero
    {parameter : ℝ}
    (hparameter : 0 < parameter) :
    Tendsto
      (fun time : ℝ =>
        time ^ parameter * heatDamping time)
      (𝓝[>] 0)
      (𝓝 0) := by
  have hpower :
      Tendsto
        (fun time : ℝ => time ^ parameter)
        (𝓝 0)
        (𝓝 0) := by
    have hcontinuous :
        ContinuousAt
          (fun time : ℝ => time ^ parameter)
          0 :=
      (show
        ContinuousAt (fun time : ℝ => time) 0
        from continuousAt_id).rpow_const
          (Or.inr hparameter.le)
    simpa [Real.zero_rpow hparameter.ne'] using
      hcontinuous.tendsto
  have hheat :
      Tendsto heatDamping (𝓝 0) (𝓝 1) := by
    unfold heatDamping
    simpa using
      (show
        Tendsto
          (fun time : ℝ => Real.exp (-time))
          (𝓝 0)
          (𝓝 (Real.exp (-(0 : ℝ)))) from
        continuousAt_neg.rexp.tendsto)
  have hpower' :=
    hpower.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  have hheat' :=
    hheat.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  simpa using hpower'.mul hheat'

/--
The boundary current `t^s exp(-t)` vanishes at infinite hierarchy time.
-/
theorem nativeRealGamma_boundary_infty
    (parameter : ℝ) :
    Tendsto
      (fun time : ℝ =>
        time ^ parameter * heatDamping time)
      atTop
      (𝓝 0) := by
  unfold heatDamping
  simpa [one_mul] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      parameter 1 one_pos

/--
Positive-real Gamma recurrence, derived directly from the intrinsic Hat heat
ray by improper integration by parts.
-/
theorem nativeRealGamma_add_one
    {parameter : ℝ}
    (hparameter : 0 < parameter) :
    nativeRealGamma (parameter + 1) =
      parameter * nativeRealGamma parameter := by
  let u : ℝ → ℝ :=
    fun time => time ^ parameter
  let u' : ℝ → ℝ :=
    fun time =>
      parameter * time ^ (parameter - 1)
  let v : ℝ → ℝ :=
    heatDamping
  let v' : ℝ → ℝ :=
    fun time => -heatDamping time
  have hu :
      ∀ time ∈ Ioi (0 : ℝ),
        HasDerivAt u (u' time) time := by
    intro time htime
    exact
      Real.hasDerivAt_rpow_const
        (Or.inl htime.ne')
  have hv :
      ∀ time ∈ Ioi (0 : ℝ),
        HasDerivAt v (v' time) time := by
    intro time _
    unfold v v' heatDamping
    simpa using
      (hasDerivAt_id time).neg.exp
  have huv' :
      IntegrableOn (u * v') (Ioi (0 : ℝ)) := by
    have h :=
      nativeRealGammaIntegrable
        (show 0 < parameter + 1 by linarith)
    refine h.neg.congr_fun ?_ measurableSet_Ioi
    intro time htime
    dsimp [u, v', nativeRealGammaIntegrand]
    rw [show parameter + 1 - 1 = parameter by ring]
    ring
  have hu'v :
      IntegrableOn (u' * v) (Ioi (0 : ℝ)) := by
    apply MeasureTheory.Integrable.congr
      (MeasureTheory.Integrable.const_mul
        (nativeRealGammaIntegrable hparameter)
        parameter)
    exact
      ae_restrict_of_forall_mem measurableSet_Ioi
        (fun time _ => by
          dsimp [u', v, nativeRealGammaIntegrand]
          ring)
  have hparts :=
    integral_Ioi_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ))
      (a' := (0 : ℝ))
      (b' := (0 : ℝ))
      hu hv huv' hu'v
      (by
        change
          Tendsto
            (fun time : ℝ =>
              time ^ parameter * heatDamping time)
            (𝓝[>] 0)
            (𝓝 0)
        exact nativeRealGamma_boundary_zero hparameter)
      (by
        change
          Tendsto
            (fun time : ℝ =>
              time ^ parameter * heatDamping time)
            atTop
            (𝓝 0)
        exact nativeRealGamma_boundary_infty parameter)
  unfold nativeRealGamma
  simp only [u, u', v, v', zero_sub] at hparts
  have hleft :
      (fun time : ℝ =>
        time ^ parameter * -heatDamping time) =
      (fun time : ℝ =>
        -(time ^ parameter * heatDamping time)) := by
    funext time
    ring
  rw [hleft, integral_neg] at hparts
  have hright :
      (fun time : ℝ =>
        parameter * time ^ (parameter - 1) *
          heatDamping time) =
      (fun time : ℝ =>
        parameter *
          (time ^ (parameter - 1) *
            heatDamping time)) := by
    funext time
    ring
  rw [hright, integral_const_mul] at hparts
  have hparameter_index :
      parameter + 1 - 1 = parameter := by
    ring
  change
    (∫ time : ℝ in Ioi 0,
      time ^ (parameter + 1 - 1) *
        heatDamping time) =
      parameter *
        ∫ time : ℝ in Ioi 0,
          time ^ (parameter - 1) *
            heatDamping time
  rw [hparameter_index]
  linarith

/--
The positive-real construction extends the previously proved positive
integral ray exactly.
-/
theorem nativeRealGamma_nat_add_one
    (order : ℕ) :
    nativeRealGamma ((order : ℝ) + 1) =
      (Nat.factorial order : ℝ) := by
  unfold nativeRealGamma
  simpa [nativeRealGammaIntegrand,
    nativeGammaMomentIntegrand] using
    integral_nativeGammaMomentIntegrand order

/-- Native positive-real Gamma has unit mass at parameter one. -/
@[simp]
theorem nativeRealGamma_one :
    nativeRealGamma 1 = 1 := by
  simpa using nativeRealGamma_nat_add_one 0

/-! ## Scalar-line realization in the Hat plane -/

/-- Positive-real native Gamma factor on the scalar line of the Hat plane. -/
def realGammaEEP
    (parameter : ℝ) :
    Hat.Coeff ℝ :=
  nativeEEPScalar (nativeRealGamma parameter)

/-- The real coordinate of `realGammaEEP` is the native heat moment. -/
@[simp]
theorem realGammaEEP_re
    (parameter : ℝ) :
    (realGammaEEP parameter).re =
      nativeRealGamma parameter :=
  rfl

/-- The Hat coordinate of `realGammaEEP` vanishes. -/
@[simp]
theorem realGammaEEP_hat
    (parameter : ℝ) :
    (realGammaEEP parameter).im = 0 :=
  rfl

/-- Positive-real EEP Gamma recurrence. -/
theorem realGammaEEP_add_one
    {parameter : ℝ}
    (hparameter : 0 < parameter) :
    realGammaEEP (parameter + 1) =
      nativeEEPScalar parameter *
        realGammaEEP parameter := by
  unfold realGammaEEP
  rw [nativeRealGamma_add_one hparameter]
  change
    Hat.mk (parameter * nativeRealGamma parameter) 0 =
      Hat.mk parameter 0 *
        Hat.mk (nativeRealGamma parameter) 0
  rw [Hat.mk_mul_mk]
  ext <;> simp

/-- Every positive-real EEP Gamma factor is nonzero. -/
theorem realGammaEEP_ne_zero
    {parameter : ℝ}
    (hparameter : 0 < parameter) :
    realGammaEEP parameter ≠ 0 := by
  intro hzero
  have hre :=
    congrArg QuadraticAlgebra.re hzero
  simp only [realGammaEEP_re] at hre
  exact
    (nativeRealGamma_ne_zero hparameter) hre

/-- Chirality fixes every positive-real native scalar Gamma factor. -/
@[simp]
theorem conj_realGammaEEP
    (parameter : ℝ) :
    Hat.conj (realGammaEEP parameter) =
      realGammaEEP parameter := by
  unfold realGammaEEP nativeEEPScalar
  ext <;> simp

/-- On integral parameters, `realGammaEEP` agrees with `gammaEEP`. -/
theorem realGammaEEP_nat_add_one
    (order : ℕ) :
    realGammaEEP ((order : ℝ) + 1) =
      gammaEEP order := by
  rw [realGammaEEP, nativeRealGamma_nat_add_one,
    gammaEEP_eq_factorial]

/-! ## Positive-real Hat-state-valued moments -/

/-- Positive-real Mellin-weighted native Hat detail trajectory. -/
def nativeRealGammaTrajectory
    {depth : ℕ}
    (parameter : ℝ)
    (state : RefinedCylinderSpace depth)
    (time : ℝ) :
    RefinedCylinderSpace depth :=
  nativeRealGammaIntegrand parameter time •
    detail state

/-- Every positive-real Hat Gamma trajectory is Bochner integrable. -/
theorem nativeRealGammaTrajectory_integrable
    {depth : ℕ}
    {parameter : ℝ}
    (hparameter : 0 < parameter)
    (state : RefinedCylinderSpace depth) :
    IntegrableOn
      (nativeRealGammaTrajectory parameter state)
      (Ioi 0) := by
  exact
    (nativeRealGammaIntegrable hparameter).smul_const
      (detail state)

/-- Completed positive-real Gamma action on one Hat detail state. -/
def nativeRealGammaIntegral
    {depth : ℕ}
    (parameter : ℝ)
    (state : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  ∫ time : ℝ in Ioi 0,
    nativeRealGammaTrajectory parameter state time

/-- The completed action is scalar multiplication by the native moment. -/
theorem nativeRealGammaIntegral_eq
    {depth : ℕ}
    (parameter : ℝ)
    (state : RefinedCylinderSpace depth) :
    nativeRealGammaIntegral parameter state =
      nativeRealGamma parameter • detail state := by
  unfold nativeRealGammaIntegral
    nativeRealGammaTrajectory
    nativeRealGamma
  rw [_root_.integral_smul_const]

/-- Positive-real Gamma action is faithful on the Hat detail channel. -/
theorem nativeRealGammaIntegral_eq_zero_iff
    {depth : ℕ}
    {parameter : ℝ}
    (hparameter : 0 < parameter)
    (state : RefinedCylinderSpace depth) :
    nativeRealGammaIntegral parameter state = 0 ↔
      detail state = 0 := by
  rw [nativeRealGammaIntegral_eq]
  exact smul_eq_zero.trans
    (or_iff_right
      (nativeRealGamma_ne_zero hparameter))

/-- Finite-horizon positive-real state-valued native Gamma moment. -/
def finiteNativeRealGammaIntegral
    {depth : ℕ}
    (parameter horizon : ℝ)
    (state : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  ∫ time : ℝ in 0..horizon,
    nativeRealGammaTrajectory parameter state time

/--
Finite-horizon positive-real moments converge to their completed Hat action.
-/
theorem finiteNativeRealGammaIntegral_tendsto
    {depth : ℕ}
    {parameter : ℝ}
    (hparameter : 0 < parameter)
    (state : RefinedCylinderSpace depth) :
    Tendsto
      (fun horizon : ℝ =>
        finiteNativeRealGammaIntegral
          parameter horizon state)
      atTop
      (nhds
        (nativeRealGammaIntegral parameter state)) := by
  exact
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi
      (f := nativeRealGammaTrajectory parameter state)
      0
      (nativeRealGammaTrajectory_integrable
        hparameter state)
      tendsto_id

/-- At parameter one the positive-real Gamma action recovers Hat detail. -/
@[simp]
theorem nativeRealGammaIntegral_one
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    nativeRealGammaIntegral 1 state =
      detail state := by
  rw [nativeRealGammaIntegral_eq,
    nativeRealGamma_one,
    one_smul]

/-- Positive-real state-valued Gamma functional equation. -/
theorem nativeRealGammaIntegral_add_one
    {depth : ℕ}
    {parameter : ℝ}
    (hparameter : 0 < parameter)
    (state : RefinedCylinderSpace depth) :
    nativeRealGammaIntegral (parameter + 1) state =
      parameter •
        nativeRealGammaIntegral parameter state := by
  rw [nativeRealGammaIntegral_eq,
    nativeRealGammaIntegral_eq,
    nativeRealGamma_add_one hparameter,
    smul_smul]

/-- Positive-real Gamma action commutes with Hat chirality. -/
theorem refinedReflect_nativeRealGammaIntegral
    {depth : ℕ}
    (parameter : ℝ)
    (state : RefinedCylinderSpace depth) :
    refinedReflect
        (nativeRealGammaIntegral parameter state) =
      nativeRealGammaIntegral parameter
        (refinedReflect state) := by
  rw [nativeRealGammaIntegral_eq,
    nativeRealGammaIntegral_eq,
    refinedReflect_smul,
    refinedReflect_detail]

/--
Positive-real Gamma action is covariant under native integer-scale heat.
-/
theorem nativeRealGammaIntegral_nativeScaleHeat
    {depth : ℕ}
    (parameter : ℝ)
    (step : ℕ)
    (state : RefinedCylinderSpace depth) :
    nativeRealGammaIntegral parameter
        (nativeScaleHeat step state) =
      hierarchyDamping ^ step •
        nativeRealGammaIntegral parameter state := by
  rw [nativeRealGammaIntegral_eq,
    nativeRealGammaIntegral_eq,
    detail_nativeScaleHeat]
  simp [smul_smul, mul_comm]

/-- Legal PF-normalized refinements have no positive-real Gamma detail. -/
@[simp]
theorem nativeRealGammaIntegral_normalizedRefine
    {depth : ℕ}
    (parameter : ℝ)
    (state : CylinderSpace depth) :
    nativeRealGammaIntegral parameter
        (normalizedRefine state) =
      0 := by
  rw [nativeRealGammaIntegral_eq]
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
