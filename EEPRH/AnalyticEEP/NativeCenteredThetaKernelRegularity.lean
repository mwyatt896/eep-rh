import EEPRH.AnalyticEEP.NativeCenteredThetaXiNormalization
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Positivity and continuity of the centered theta kernel

This file removes the first analytic field from the centered theta-gauge
candidate.  The differentiated theta kernel is strictly positive on the
positive scale ray.  On scales at least one this follows termwise from
`2 * pi * n^2 - 3 / scale^2 > 0`; reciprocal-scale symmetry transports the
result to all positive scales.

Continuity is derived from the already proved differentiability of the
Gaussian heat moments.  No zero, spectral parameter, admission law, or
critical-line statement occurs here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCenteredThetaKernelRegularity

open NativeCenteredThetaXiNormalization
open NativeHedenmalmThetaGaugeCandidate

noncomputable section

/-- The published differentiated-theta summands form a genuine summable
series at every positive scale. -/
theorem summable_centeredThetaKernelTerm
    {scale : ℝ} (hscale : 0 < scale) :
    Summable (fun index : ℕ =>
      centeredThetaKernelTerm index scale) := by
  have hfour :=
    summable_centeredHeatMomentTerm 4 (sq_pos_of_pos hscale)
  have htwo :=
    summable_centeredHeatMomentTerm 2 (sq_pos_of_pos hscale)
  have hcombined :
      Summable (fun index : ℕ =>
        2 * Real.pi * centeredHeatMomentTerm 4 index (scale ^ 2) -
          3 * scale⁻¹ ^ 2 *
            centeredHeatMomentTerm 2 index (scale ^ 2)) :=
    (hfour.mul_left (2 * Real.pi)).sub
      (htwo.mul_left (3 * scale⁻¹ ^ 2))
  exact hcombined.congr (fun index => by
    exact (centeredThetaKernelTerm_eq_heatMomentTerms
      index scale).symm)

/-- Every summand is nonnegative on the large-scale chart. -/
theorem centeredThetaKernelTerm_nonneg_of_one_le
    {scale : ℝ} (hscale : 1 ≤ scale) (index : ℕ) :
    0 ≤ centeredThetaKernelTerm index scale := by
  let n : ℝ := (index : ℝ) + 1
  have hn : 1 ≤ n := by
    dsimp [n]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le index)
  have hinv : scale⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hscale
  have hinv_nonneg : 0 ≤ scale⁻¹ := by
    positivity
  have hinv_sq : scale⁻¹ ^ 2 ≤ 1 := by
    nlinarith
  have hpi : 3 < 2 * Real.pi := by
    nlinarith [Real.pi_gt_three]
  have hcoefficient :
      0 < 2 * Real.pi * n ^ 2 - 3 * scale⁻¹ ^ 2 := by
    have hn_sq : 1 ≤ n ^ 2 := by nlinarith
    nlinarith
  unfold centeredThetaKernelTerm
  dsimp
  change
    0 ≤ n ^ 2 *
      (2 * Real.pi * n ^ 2 - 3 * scale⁻¹ ^ 2) *
        Real.exp (-Real.pi * n ^ 2 * scale ^ 2)
  exact mul_nonneg
    (mul_nonneg (sq_nonneg n) hcoefficient.le)
    (Real.exp_pos _).le

/-- The first summand is strictly positive on the large-scale chart. -/
theorem centeredThetaKernelTerm_zero_pos_of_one_le
    {scale : ℝ} (hscale : 1 ≤ scale) :
    0 < centeredThetaKernelTerm 0 scale := by
  let n : ℝ := (((0 + 1 : ℕ) : ℕ) : ℝ)
  have hinv : scale⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hscale
  have hinv_nonneg : 0 ≤ scale⁻¹ := by
    positivity
  have hinv_sq : scale⁻¹ ^ 2 ≤ 1 := by
    nlinarith
  have hpi : 3 < 2 * Real.pi := by
    nlinarith [Real.pi_gt_three]
  unfold centeredThetaKernelTerm
  norm_num
  have hcoef : 0 < 2 * Real.pi - 3 * scale⁻¹ ^ 2 := by
    nlinarith
  have hcoef' : 0 < 2 * Real.pi - 3 * (scale ^ 2)⁻¹ := by
    simpa only [inv_pow] using hcoef
  exact mul_pos hcoef' (Real.exp_pos _)

/-- The centered theta kernel is strictly positive on scales at least one. -/
theorem centeredThetaKernel_pos_of_one_le
    {scale : ℝ} (hscale : 1 ≤ scale) :
    0 < centeredThetaKernel scale := by
  have hscale_pos : 0 < scale := lt_of_lt_of_le zero_lt_one hscale
  have hsum :
      0 < ∑' index : ℕ, centeredThetaKernelTerm index scale :=
    (summable_centeredThetaKernelTerm hscale_pos).tsum_pos
      (centeredThetaKernelTerm_nonneg_of_one_le hscale)
      0
      (centeredThetaKernelTerm_zero_pos_of_one_le hscale)
  unfold centeredThetaKernel
  have hpow : 0 < scale ^ (9 / 2 : ℝ) :=
    Real.rpow_pos_of_pos hscale_pos _
  positivity

/-- Strict positivity on the whole positive scale ray. -/
theorem centeredThetaKernel_pos
    {scale : ℝ} (hscale : 0 < scale) :
    0 < centeredThetaKernel scale := by
  by_cases hone : 1 ≤ scale
  · exact centeredThetaKernel_pos_of_one_le hone
  · have hsmall : scale < 1 := lt_of_not_ge hone
    have hinv_one : 1 ≤ 1 / scale := by
      exact (le_div_iff₀ hscale).2 (by simpa using hsmall.le)
    rw [centeredThetaKernel_reciprocal hscale]
    exact centeredThetaKernel_pos_of_one_le hinv_one

/-- Strict positivity in logarithmic scale. -/
theorem centeredThetaLogKernel_pos (x : ℝ) :
    0 < centeredThetaLogKernel x := by
  unfold centeredThetaLogKernel
  exact centeredThetaKernel_pos (Real.exp_pos x)

/-- Continuity of the kernel on the positive scale ray. -/
theorem continuousAt_centeredThetaKernel
    {scale : ℝ} (hscale : 0 < scale) :
    ContinuousAt centeredThetaKernel scale := by
  have hfour :
      ContinuousAt (centeredHeatMoment 4) (scale ^ 2) :=
    (hasDerivAt_centeredHeatMoment 4
      (sq_pos_of_pos hscale)).continuousAt
  have htwo :
      ContinuousAt (centeredHeatMoment 2) (scale ^ 2) :=
    (hasDerivAt_centeredHeatMoment 2
      (sq_pos_of_pos hscale)).continuousAt
  have hsquare :
      ContinuousAt (fun z : ℝ => z ^ 2) scale := by
    fun_prop
  have hfourComp :
      ContinuousAt
        (fun z : ℝ => centeredHeatMoment 4 (z ^ 2)) scale :=
    by
      have hcomp := ContinuousAt.comp
        (f := fun z : ℝ => z ^ 2) (x := scale)
        hfour hsquare
      simpa [Function.comp_def] using hcomp
  have htwoComp :
      ContinuousAt
        (fun z : ℝ => centeredHeatMoment 2 (z ^ 2)) scale :=
    by
      have hcomp := ContinuousAt.comp
        (f := fun z : ℝ => z ^ 2) (x := scale)
        htwo hsquare
      simpa [Function.comp_def] using hcomp
  have heq : centeredThetaKernel =ᶠ[nhds scale]
      (fun z : ℝ =>
        Real.pi * z ^ (9 / 2 : ℝ) *
          (2 * Real.pi * centeredHeatMoment 4 (z ^ 2) -
            3 * z⁻¹ ^ 2 * centeredHeatMoment 2 (z ^ 2))) := by
    filter_upwards [Ioi_mem_nhds hscale] with z hz
    exact centeredThetaKernel_eq_heatMoments hz.ne'
  have hpow :
      ContinuousAt (fun z : ℝ => z ^ (9 / 2 : ℝ)) scale :=
    (continuousAt_id.rpow continuousAt_const (Or.inl hscale.ne'))
  have hinv : ContinuousAt (fun z : ℝ => z⁻¹) scale :=
    continuousAt_inv₀ hscale.ne'
  have hrhs : ContinuousAt
      (fun z : ℝ =>
        Real.pi * z ^ (9 / 2 : ℝ) *
          (2 * Real.pi * centeredHeatMoment 4 (z ^ 2) -
            3 * z⁻¹ ^ 2 * centeredHeatMoment 2 (z ^ 2))) scale := by
    fun_prop
  exact hrhs.congr_of_eventuallyEq heq

/-- Continuity of the logarithmic kernel at every scale. -/
theorem continuousAt_centeredThetaLogKernel (x : ℝ) :
    ContinuousAt centeredThetaLogKernel x := by
  unfold centeredThetaLogKernel
  exact
    (continuousAt_centeredThetaKernel (Real.exp_pos x)).comp
      Real.continuous_exp.continuousAt

/-- Global continuity of the logarithmic theta kernel. -/
theorem continuous_centeredThetaLogKernel :
    Continuous centeredThetaLogKernel :=
  continuous_iff_continuousAt.mpr
    continuousAt_centeredThetaLogKernel

/-- Differentiability of the theta kernel at every positive scale. -/
theorem differentiableAt_centeredThetaKernel
    {scale : ℝ} (hscale : 0 < scale) :
    DifferentiableAt ℝ centeredThetaKernel scale := by
  have hfour :
      DifferentiableAt ℝ (centeredHeatMoment 4) (scale ^ 2) :=
    (hasDerivAt_centeredHeatMoment 4
      (sq_pos_of_pos hscale)).differentiableAt
  have htwo :
      DifferentiableAt ℝ (centeredHeatMoment 2) (scale ^ 2) :=
    (hasDerivAt_centeredHeatMoment 2
      (sq_pos_of_pos hscale)).differentiableAt
  have hsquare :
      DifferentiableAt ℝ (fun z : ℝ => z ^ 2) scale := by
    fun_prop
  have hfourComp :
      DifferentiableAt ℝ
        (fun z : ℝ => centeredHeatMoment 4 (z ^ 2)) scale := by
    simpa [Function.comp_def] using
      DifferentiableAt.comp (f := fun z : ℝ => z ^ 2)
        scale hfour hsquare
  have htwoComp :
      DifferentiableAt ℝ
        (fun z : ℝ => centeredHeatMoment 2 (z ^ 2)) scale := by
    simpa [Function.comp_def] using
      DifferentiableAt.comp (f := fun z : ℝ => z ^ 2)
        scale htwo hsquare
  have hpow :
      DifferentiableAt ℝ (fun z : ℝ => z ^ (9 / 2 : ℝ)) scale :=
    differentiableAt_id.rpow_const (Or.inl hscale.ne')
  have hinv :
      DifferentiableAt ℝ (fun z : ℝ => z⁻¹) scale :=
    differentiableAt_inv hscale.ne'
  have hrhs : DifferentiableAt ℝ
      (fun z : ℝ =>
        Real.pi * z ^ (9 / 2 : ℝ) *
          (2 * Real.pi * centeredHeatMoment 4 (z ^ 2) -
            3 * z⁻¹ ^ 2 * centeredHeatMoment 2 (z ^ 2))) scale := by
    fun_prop
  have heq : centeredThetaKernel =ᶠ[nhds scale]
      (fun z : ℝ =>
        Real.pi * z ^ (9 / 2 : ℝ) *
          (2 * Real.pi * centeredHeatMoment 4 (z ^ 2) -
            3 * z⁻¹ ^ 2 * centeredHeatMoment 2 (z ^ 2))) := by
    filter_upwards [Ioi_mem_nhds hscale] with z hz
    exact centeredThetaKernel_eq_heatMoments hz.ne'
  exact hrhs.congr_of_eventuallyEq heq

/-- Differentiability of the positive theta kernel in logarithmic scale. -/
theorem differentiableAt_centeredThetaLogKernel (x : ℝ) :
    DifferentiableAt ℝ centeredThetaLogKernel x := by
  unfold centeredThetaLogKernel
  exact
    (differentiableAt_centeredThetaKernel (Real.exp_pos x)).comp
      x Real.differentiableAt_exp

/-- Global differentiability of the logarithmic theta kernel. -/
theorem differentiable_centeredThetaLogKernel :
    Differentiable ℝ centeredThetaLogKernel :=
  fun x => differentiableAt_centeredThetaLogKernel x

end

end NativeCenteredThetaKernelRegularity
end AnalyticEEP
end HatHull
end EEPRH
