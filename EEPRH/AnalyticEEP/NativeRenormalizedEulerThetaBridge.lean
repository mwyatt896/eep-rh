import EEPRH.AnalyticEEP.NativeThetaMellinContinuationBoundary
import EEPRH.AnalyticEEP.NativePositiveRealEulerEEP
import EEPRH.AnalyticEEP.NativeRealGammaEEP
import EEPRH.AnalyticEEP.NativeEulerLegalHierarchyState
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# A renormalized native Euler--theta observable

The logarithmically translated Gaussian mass on the full integral Hat orbit
is periodic, so it cannot be the decaying remainder required by a Mellin
continuation argument.  This file constructs a different, arithmetic
observable from the already proved native Hat heat law.

For positive hierarchy time `t`, the `n`-th nonconstant arithmetic mode is

`exp (-t (n+1)²)`.

The constant mode has been removed.  The resulting theta remainder

`2 ∑ n ≥ 0, exp (-t (n+1)²)`

is positive, summable, and tends to zero as `t → +∞`.  Thus the missing
decay is now obtained without asserting a classical theta identity.

We also prove the finite-cutoff Mellin bridge entirely from the native heat
moment:

`∫ t^(σ/2-1) · Θ_N(t) dt
   = 2 Γ_EEP(σ/2) · ∑_{1 ≤ n ≤ N} n^(-σ)`.

The finite Dirichlet factors converge to the already constructed
positive-real native Euler value for `σ > 1`.  This gives a rigorous,
noncircular outer-ray Euler--theta bridge.  It does not provide reciprocal
Poisson summation or continuation through the critical strip.

No classical Gamma, zeta, Xi, or Riemann-hypothesis object is imported or
used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeRenormalizedEulerThetaBridge

open scoped BigOperators Topology QuadraticAlgebra
open Filter MeasureTheory Set
open NativeThetaMellinContinuationBoundary
open NativeInfinitePoissonRenormalization
open NativePositiveRealEuler
open NativeAnalyticEuler
open NativeSpectralEulerHalfPlane
open NativeEulerLegalHierarchyState

noncomputable section

/-! ## The constant-mode-subtracted arithmetic heat observable -/

/-- The square frequency of the `mode`-th nonconstant arithmetic channel. -/
def arithmeticModeRate (mode : ℕ) : ℝ :=
  ((mode + 1 : ℕ) : ℝ) ^ 2

/-- One nonconstant arithmetic heat mode. -/
def arithmeticThetaMode
    (time : ℝ)
    (mode : ℕ) :
    ℝ :=
  heatDamping (arithmeticModeRate mode * time)

/-- Every arithmetic mode has strictly positive frequency. -/
theorem arithmeticModeRate_pos
    (mode : ℕ) :
    0 < arithmeticModeRate mode := by
  unfold arithmeticModeRate
  positivity

/--
The quadratic mode frequency is computed by the native EEP Fold itself.

This makes the square frequency an internal arithmetic operation; it does
not claim that the positive integer label is a Hat substitution eigenvalue.
-/
theorem arithmeticModeRate_cell_eq_fold_square
    (mode : ℕ) :
    analyticScalar (arithmeticModeRate mode) =
      analyticFold
        (analyticScalar ((mode + 1 : ℕ) : ℝ))
        (analyticScalar ((mode + 1 : ℕ) : ℝ)) := by
  rw [← analyticScalar_mul]
  congr 1
  simp [arithmeticModeRate, pow_two]

/-- Every arithmetic heat mode is strictly positive. -/
theorem arithmeticThetaMode_pos
    (time : ℝ)
    (mode : ℕ) :
    0 < arithmeticThetaMode time mode := by
  unfold arithmeticThetaMode heatDamping
  exact Real.exp_pos _

/-- Every arithmetic heat mode is nonnegative. -/
theorem arithmeticThetaMode_nonneg
    (time : ℝ)
    (mode : ℕ) :
    0 ≤ arithmeticThetaMode time mode :=
  (arithmeticThetaMode_pos time mode).le

/--
At every positive time the nonconstant arithmetic modes are summable.

The proof uses a geometric majorant `exp(-t)^(n+1)`; no theta theorem is
invoked.
-/
theorem summable_arithmeticThetaMode
    {time : ℝ}
    (htime : 0 < time) :
    Summable (arithmeticThetaMode time) := by
  have hratio :
      ‖Real.exp (-time)‖ < 1 := by
    rw [Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),
      Real.exp_lt_one_iff]
    linarith
  have hgeometric :
      Summable
        (fun mode : ℕ =>
          Real.exp (-time) ^ (mode + 1)) :=
    (summable_geometric_of_norm_lt_one hratio).comp_injective
      Nat.succ_injective
  apply hgeometric.of_norm_bounded
  intro mode
  rw [Real.norm_eq_abs,
    abs_of_pos (arithmeticThetaMode_pos time mode),
    ← Real.exp_nat_mul]
  unfold arithmeticThetaMode arithmeticModeRate heatDamping
  apply Real.exp_le_exp.mpr
  have hmode :
      (mode + 1 : ℝ) ≤ (mode + 1 : ℝ) ^ 2 := by
    have hone : (1 : ℝ) ≤ (mode + 1 : ℕ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le mode)
    nlinarith
  have hmul :=
    mul_le_mul_of_nonneg_right hmode htime.le
  push_cast at hmul ⊢
  nlinarith

/--
The renormalized native arithmetic theta remainder.

The constant mode has been removed, so only the two signed copies of every
positive arithmetic frequency remain.
-/
def renormalizedArithmeticTheta
    (time : ℝ) :
    ℝ :=
  2 * ∑' mode : ℕ, arithmeticThetaMode time mode

/-- The renormalized remainder is strictly positive at positive time. -/
theorem renormalizedArithmeticTheta_pos
    {time : ℝ}
    (htime : 0 < time) :
    0 < renormalizedArithmeticTheta time := by
  unfold renormalizedArithmeticTheta
  apply mul_pos (by norm_num)
  exact
    (summable_arithmeticThetaMode htime).tsum_pos
      (fun mode => arithmeticThetaMode_nonneg time mode)
      0
      (arithmeticThetaMode_pos time 0)

/-! ## Genuine decay after removal of the constant channel -/

/-- Every fixed nonconstant arithmetic heat mode decays at positive infinity. -/
theorem arithmeticThetaMode_tendsto_zero
    (mode : ℕ) :
    Tendsto
      (fun time : ℝ => arithmeticThetaMode time mode)
      atTop
      (𝓝 0) := by
  simpa [arithmeticThetaMode, heatDamping] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      0 (arithmeticModeRate mode)
      (arithmeticModeRate_pos mode)

/--
For all `t ≥ 1`, the arithmetic heat modes are dominated by the summable
unit-time Gaussian.
-/
theorem arithmeticThetaMode_le_unitGaussian
    {time : ℝ}
    (htime : 1 ≤ time)
    (mode : ℕ) :
    ‖arithmeticThetaMode time mode‖ ≤
      infiniteGaussianWeight (-1) (mode : ℤ) := by
  rw [Real.norm_eq_abs,
    abs_of_pos (arithmeticThetaMode_pos time mode)]
  unfold arithmeticThetaMode arithmeticModeRate
    heatDamping infiniteGaussianWeight
  apply Real.exp_le_exp.mpr
  push_cast
  have hrate :
      0 ≤ ((mode : ℝ) + 1) ^ 2 := sq_nonneg _
  nlinarith

/--
The renormalized native arithmetic theta remainder decays to zero at
positive infinity.
-/
theorem renormalizedArithmeticTheta_tendsto_zero :
    Tendsto renormalizedArithmeticTheta atTop (𝓝 0) := by
  have hsum :
      Summable
        (fun mode : ℕ =>
          infiniteGaussianWeight (-1) (mode : ℤ)) := by
    simpa [infiniteGaussianWeight] using
      summable_nat_infiniteGaussianWeight (-1)
  have hterms :
      Tendsto
        (fun time : ℝ =>
          ∑' mode : ℕ, arithmeticThetaMode time mode)
        atTop
        (𝓝 (∑' _mode : ℕ, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hsum
    · exact arithmeticThetaMode_tendsto_zero
    · filter_upwards [eventually_ge_atTop (1 : ℝ)]
        with time htime mode
      exact arithmeticThetaMode_le_unitGaussian htime mode
  change
    Tendsto
      (fun time : ℝ =>
        2 * ∑' mode : ℕ,
          arithmeticThetaMode time mode)
      atTop (𝓝 0)
  simpa using hterms.const_mul 2

/-! ## Native EEP and completed legal-Hat realizations -/

/-- The renormalized theta remainder on the scalar line of the native EEP. -/
def renormalizedArithmeticThetaCell
    (time : ℝ) :
    AnalyticCarrier :=
  analyticScalar (renormalizedArithmeticTheta time)

@[simp]
theorem renormalizedArithmeticThetaCell_re
    (time : ℝ) :
    (renormalizedArithmeticThetaCell time).re =
      renormalizedArithmeticTheta time :=
  rfl

@[simp]
theorem renormalizedArithmeticThetaCell_hat
    (time : ℝ) :
    (renormalizedArithmeticThetaCell time).im = 0 :=
  rfl

/-- The same value in the faithful two-coordinate native phase carrier. -/
def renormalizedArithmeticThetaPhase
    (time : ℝ) :
    PhaseScalar :=
  phaseMk (renormalizedArithmeticTheta time) 0

/--
The remainder as a full exact legal Hat hierarchy, not merely a real scalar
calculated beside the EEP.
-/
def renormalizedArithmeticThetaLegalHierarchy
    (time : ℝ) :
    CompletedLegalPhaseHierarchy :=
  phaseLegalHierarchy
    (renormalizedArithmeticThetaPhase time)

/-- Every finite level is obtained by the proved legal PF refinement. -/
theorem renormalizedArithmeticThetaLegalHierarchy_refine
    (time : ℝ)
    {source target : ℕ}
    (h : source ≤ target) :
    finitePhaseRefine h
        ((renormalizedArithmeticThetaLegalHierarchy time).finite source) =
      (renormalizedArithmeticThetaLegalHierarchy time).finite target :=
  (renormalizedArithmeticThetaLegalHierarchy time).refine h

/-- Root evaluation recovers the native theta phase exactly. -/
theorem evaluateRoot_renormalizedArithmeticThetaLegalHierarchy
    (time : ℝ) :
    evaluateRootPhase
        ((renormalizedArithmeticThetaLegalHierarchy time).finite 0) =
      renormalizedArithmeticThetaPhase time := by
  simp [renormalizedArithmeticThetaLegalHierarchy,
    renormalizedArithmeticThetaPhase]

/-- One completed legal Hat channel carrying the renormalized remainder. -/
def completedRenormalizedArithmeticTheta
    (time : ℝ) :
    AnalyticHilbertCompletion :=
  scalarToCompletedHierarchy
    (renormalizedArithmeticTheta time)

/--
The completed legal-Hat realization inherits the proved decay to the zero
completed state.
-/
theorem completedRenormalizedArithmeticTheta_tendsto_zero :
    Tendsto
      completedRenormalizedArithmeticTheta
      atTop
      (𝓝 0) := by
  change
    Tendsto
      (fun time : ℝ =>
        scalarToCompletedHierarchy
          (renormalizedArithmeticTheta time))
      atTop
      (𝓝 0)
  simpa [Function.comp_def,
    scalarToCompletedHierarchy_apply] using
    (scalarToCompletedHierarchy.continuous.tendsto 0).comp
      renormalizedArithmeticTheta_tendsto_zero

/-! ## Finite-cutoff native Mellin bridge -/

/-- Finite nonconstant theta remainder through `cutoff` modes. -/
def finiteRenormalizedArithmeticTheta
    (cutoff : ℕ)
    (time : ℝ) :
    ℝ :=
  2 * ∑ mode ∈ Finset.range cutoff,
    arithmeticThetaMode time mode

/-- One Mellin-weighted arithmetic heat mode. -/
def arithmeticThetaMellinMode
    (parameter : ℝ)
    (mode : ℕ)
    (time : ℝ) :
    ℝ :=
  time ^ (parameter - 1) *
    arithmeticThetaMode time mode

/--
One arithmetic mode is integrable on the positive heat ray whenever the
Mellin parameter is positive.
-/
theorem arithmeticThetaMellinMode_integrableOn
    {parameter : ℝ}
    (hparameter : 0 < parameter)
    (mode : ℕ) :
    IntegrableOn
      (arithmeticThetaMellinMode parameter mode)
      (Ioi 0) := by
  let rate := arithmeticModeRate mode
  have hrate : 0 < rate :=
    arithmeticModeRate_pos mode
  have hbase :
      IntegrableOn
        (nativeRealGammaIntegrand parameter)
        (Ioi 0) :=
    nativeRealGammaIntegrable hparameter
  have hcomp :
      IntegrableOn
        (fun time : ℝ =>
          nativeRealGammaIntegrand parameter
            (rate * time))
        (Ioi 0) := by
    exact
      (integrableOn_Ioi_comp_mul_left_iff
        (nativeRealGammaIntegrand parameter)
        0 hrate).2
        (by simpa using hbase)
  have hscale :
      IntegrableOn
        (fun time : ℝ =>
          rate ^ (1 - parameter) *
            nativeRealGammaIntegrand parameter
              (rate * time))
        (Ioi 0) :=
    hcomp.const_mul _
  refine hscale.congr_fun ?_ measurableSet_Ioi
  intro time htime
  unfold arithmeticThetaMellinMode
    arithmeticThetaMode nativeRealGammaIntegrand
    heatDamping
  dsimp [rate]
  rw [Real.mul_rpow
    (arithmeticModeRate_pos mode).le htime.le]
  have hrate_ne :
      arithmeticModeRate mode ≠ 0 :=
    ne_of_gt (arithmeticModeRate_pos mode)
  have hfactor :
      arithmeticModeRate mode ^ (1 - parameter) *
          arithmeticModeRate mode ^ (parameter - 1) =
        1 := by
    rw [← Real.rpow_add (arithmeticModeRate_pos mode)]
    norm_num
  calc
    arithmeticModeRate mode ^ (1 - parameter) *
          (arithmeticModeRate mode ^ (parameter - 1) *
            time ^ (parameter - 1) *
              Real.exp (-(arithmeticModeRate mode * time))) =
      (arithmeticModeRate mode ^ (1 - parameter) *
          arithmeticModeRate mode ^ (parameter - 1)) *
        time ^ (parameter - 1) *
          Real.exp (-(arithmeticModeRate mode * time)) := by
        ring
    _ =
      time ^ (parameter - 1) *
        Real.exp (-(arithmeticModeRate mode * time)) := by
      rw [hfactor, one_mul]

/--
The Mellin moment of one nonconstant arithmetic heat mode is the native
Gamma moment times the expected inverse-power factor.
-/
theorem integral_arithmeticThetaMellinMode
    {parameter : ℝ}
    (_hparameter : 0 < parameter)
    (mode : ℕ) :
    (∫ time : ℝ in Ioi 0,
      arithmeticThetaMellinMode parameter mode time) =
      (arithmeticModeRate mode) ^ (-parameter) *
        nativeRealGamma parameter := by
  let rate := arithmeticModeRate mode
  have hrate : 0 < rate :=
    arithmeticModeRate_pos mode
  have hchange :=
    integral_comp_mul_left_Ioi
      (nativeRealGammaIntegrand parameter)
      0 hrate
  have hscaled :
      (∫ time : ℝ in Ioi 0,
        nativeRealGammaIntegrand parameter
          (rate * time)) =
      rate ^ (parameter - 1) *
        ∫ time : ℝ in Ioi 0,
          arithmeticThetaMellinMode parameter mode time := by
    calc
      (∫ time : ℝ in Ioi 0,
        nativeRealGammaIntegrand parameter
          (rate * time)) =
        ∫ time : ℝ in Ioi 0,
          rate ^ (parameter - 1) *
            arithmeticThetaMellinMode parameter mode time := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro time htime
        have htime_pos : 0 < time := htime
        unfold nativeRealGammaIntegrand
          arithmeticThetaMellinMode arithmeticThetaMode
          heatDamping
        dsimp [rate]
        rw [Real.mul_rpow hrate.le htime_pos.le]
        ring
      _ =
        rate ^ (parameter - 1) *
          ∫ time : ℝ in Ioi 0,
            arithmeticThetaMellinMode parameter mode time := by
        rw [MeasureTheory.integral_const_mul]
  have hchange' :
      (∫ time : ℝ in Ioi 0,
        nativeRealGammaIntegrand parameter
          (rate * time)) =
      rate⁻¹ * nativeRealGamma parameter := by
    simpa [nativeRealGamma, smul_eq_mul] using hchange
  apply
    (mul_left_cancel₀
      (ne_of_gt
        (Real.rpow_pos_of_pos hrate (parameter - 1))))
  calc
    rate ^ (parameter - 1) *
        (∫ time : ℝ in Ioi 0,
          arithmeticThetaMellinMode parameter mode time) =
      rate⁻¹ * nativeRealGamma parameter := by
        rw [← hchange', hscaled]
    _ =
      rate ^ (parameter - 1) *
        (rate ^ (-parameter) *
          nativeRealGamma parameter) := by
      rw [← mul_assoc, ← Real.rpow_add
        hrate]
      rw [show parameter - 1 + -parameter = (-1 : ℝ) by ring]
      rw [Real.rpow_neg_one]
  /-
  The cancellation above is legitimate because the arithmetic rate is
  strictly positive.
  -/

/-- The finite inverse-power arithmetic sum matching the theta cutoff. -/
def finitePositiveDirichletSum
    (cutoff : ℕ)
    (σ : ℝ) :
    ℝ :=
  ∑ mode ∈ Finset.range cutoff,
    realPowerTerm σ (mode + 1)

/-- Quadratic heat frequency becomes the expected inverse `σ`-power. -/
theorem arithmeticModeRate_rpow_neg_half
    (σ : ℝ)
    (mode : ℕ) :
    (arithmeticModeRate mode) ^ (-(σ / 2)) =
      realPowerTerm σ (mode + 1) := by
  unfold arithmeticModeRate realPowerTerm
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul
    (by positivity :
      0 ≤ ((mode + 1 : ℕ) : ℝ))]
  rw [← Real.rpow_neg
    (by positivity :
      0 ≤ ((mode + 1 : ℕ) : ℝ))]
  congr 1
  ring

/--
The finite-cutoff Mellin transform of the decaying native theta remainder
is exactly native Gamma times the matching native Dirichlet cutoff.
-/
theorem integral_finiteRenormalizedArithmeticTheta
    {σ : ℝ}
    (hσ : 1 < σ)
    (cutoff : ℕ) :
    (∫ time : ℝ in Ioi 0,
      time ^ (σ / 2 - 1) *
        finiteRenormalizedArithmeticTheta cutoff time) =
      2 * nativeRealGamma (σ / 2) *
        finitePositiveDirichletSum cutoff σ := by
  have hhalf : 0 < σ / 2 := by linarith
  calc
    (∫ time : ℝ in Ioi 0,
      time ^ (σ / 2 - 1) *
        finiteRenormalizedArithmeticTheta cutoff time) =
      ∫ time : ℝ in Ioi 0,
        2 * ∑ mode ∈ Finset.range cutoff,
          arithmeticThetaMellinMode (σ / 2) mode time := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro time htime
      unfold finiteRenormalizedArithmeticTheta
        arithmeticThetaMellinMode
      change
        time ^ (σ / 2 - 1) *
            (2 * ∑ mode ∈ Finset.range cutoff,
              arithmeticThetaMode time mode) =
          2 * ∑ mode ∈ Finset.range cutoff,
            time ^ (σ / 2 - 1) *
              arithmeticThetaMode time mode
      calc
        time ^ (σ / 2 - 1) *
            (2 * ∑ mode ∈ Finset.range cutoff,
              arithmeticThetaMode time mode) =
          2 * (time ^ (σ / 2 - 1) *
            ∑ mode ∈ Finset.range cutoff,
              arithmeticThetaMode time mode) := by ring
        _ =
          2 * ∑ mode ∈ Finset.range cutoff,
            time ^ (σ / 2 - 1) *
              arithmeticThetaMode time mode := by
          rw [Finset.mul_sum]
    _ =
      2 * ∑ mode ∈ Finset.range cutoff,
        ∫ time : ℝ in Ioi 0,
          arithmeticThetaMellinMode (σ / 2) mode time := by
      rw [MeasureTheory.integral_const_mul]
      rw [MeasureTheory.integral_finsetSum]
      intro mode hmode
      exact arithmeticThetaMellinMode_integrableOn hhalf mode
    _ =
      2 * nativeRealGamma (σ / 2) *
        finitePositiveDirichletSum cutoff σ := by
      unfold finitePositiveDirichletSum
      simp_rw [integral_arithmeticThetaMellinMode hhalf]
      rw [Finset.mul_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro mode hmode
      rw [arithmeticModeRate_rpow_neg_half]
      ring

/--
The finite Mellin bridge is an equality inside the native quadratic Hat
carrier, with its multiplication performed by the existing EEP Fold.
-/
theorem cell_integral_finiteRenormalizedArithmeticTheta
    {σ : ℝ}
    (hσ : 1 < σ)
    (cutoff : ℕ) :
    analyticScalar
        (∫ time : ℝ in Ioi 0,
          time ^ (σ / 2 - 1) *
            finiteRenormalizedArithmeticTheta cutoff time) =
      analyticFold
        (analyticScalar
          (2 * nativeRealGamma (σ / 2)))
        (analyticScalar
          (finitePositiveDirichletSum cutoff σ)) := by
  rw [integral_finiteRenormalizedArithmeticTheta hσ cutoff]
  exact
    analyticScalar_mul
      (2 * nativeRealGamma (σ / 2))
      (finitePositiveDirichletSum cutoff σ)

/-! ## Convergence to the already proved native Euler factor -/

/--
The positive-index Dirichlet tail is exactly the all-natural native Euler
sum because the zero arithmetic term vanishes for `σ > 1`.
-/
theorem tsum_positiveDirichlet_eq_allPrime
    {σ : ℝ}
    (hσ : 1 < σ) :
    (∑' mode : ℕ,
      realPowerTerm σ (mode + 1)) =
      realAllPrimeEulerValue σ := by
  have hsum := realPowerTerm_summable hσ
  have hsplit := hsum.sum_add_tsum_nat_add 1
  change
    (∑' mode : ℕ,
      realPowerTerm σ (mode + 1)) =
      NativePositiveRealEuler.realAllPrimeEulerValue σ
  simpa [NativePositiveRealEuler.realAllPrimeEulerValue,
    realPowerTerm_zero hσ] using hsplit

/-- The finite Dirichlet cutoffs converge to the native Euler value. -/
theorem finitePositiveDirichletSum_tendsto
    {σ : ℝ}
    (hσ : 1 < σ) :
    Tendsto
      (fun cutoff : ℕ =>
        finitePositiveDirichletSum cutoff σ)
      atTop
      (𝓝 (realAllPrimeEulerValue σ)) := by
  unfold finitePositiveDirichletSum
  rw [← tsum_positiveDirichlet_eq_allPrime hσ]
  exact
    (realPowerTerm_summable hσ).comp_injective
      Nat.succ_injective
      |>.hasSum.tendsto_sum_nat

/--
Consequently the finite native theta--Mellin moments converge to the exact
native Gamma--Euler product throughout `σ > 1`.
-/
theorem finiteThetaMellin_tendsto_nativeGammaEuler
    {σ : ℝ}
    (hσ : 1 < σ) :
    Tendsto
      (fun cutoff : ℕ =>
        ∫ time : ℝ in Ioi 0,
          time ^ (σ / 2 - 1) *
            finiteRenormalizedArithmeticTheta cutoff time)
      atTop
      (𝓝
        (2 * nativeRealGamma (σ / 2) *
          realAllPrimeEulerValue σ)) := by
  have hrewrite :
      (fun cutoff : ℕ =>
        ∫ time : ℝ in Ioi 0,
          time ^ (σ / 2 - 1) *
            finiteRenormalizedArithmeticTheta cutoff time) =
      (fun cutoff : ℕ =>
        2 * nativeRealGamma (σ / 2) *
          finitePositiveDirichletSum cutoff σ) := by
    funext cutoff
    exact integral_finiteRenormalizedArithmeticTheta hσ cutoff
  rw [hrewrite]
  exact
    (finitePositiveDirichletSum_tendsto hσ).const_mul
      (2 * nativeRealGamma (σ / 2))

/-! ## The full positive-ray Mellin identity -/

/--
The full Mellin transform of the decaying native theta remainder is exactly
the already constructed native Gamma--Euler product on `σ > 1`.
-/
theorem integral_renormalizedArithmeticTheta_eq_nativeGammaEuler
    {σ : ℝ}
    (hσ : 1 < σ) :
    (∫ time : ℝ in Ioi 0,
      time ^ (σ / 2 - 1) *
        renormalizedArithmeticTheta time) =
      2 * nativeRealGamma (σ / 2) *
        NativePositiveRealEuler.realAllPrimeEulerValue σ := by
  have hhalf : 0 < σ / 2 := by linarith
  let F : ℕ → ℝ → ℝ :=
    fun mode time =>
      2 * arithmeticThetaMellinMode (σ / 2) mode time
  have hFint :
      ∀ mode : ℕ,
        IntegrableOn (F mode) (Ioi 0) := by
    intro mode
    exact
      (arithmeticThetaMellinMode_integrableOn
        hhalf mode).const_mul 2
  have hsumIntegralNorm :
      Summable
        (fun mode : ℕ =>
          ∫ time : ℝ in Ioi 0,
            ‖F mode time‖) := by
    have hbase :
        Summable
          (fun mode : ℕ =>
            (2 * nativeRealGamma (σ / 2)) *
              realPowerTerm σ (mode + 1)) :=
      ((realPowerTerm_summable hσ).comp_injective
        Nat.succ_injective).mul_left
          (2 * nativeRealGamma (σ / 2))
    apply hbase.congr
    intro mode
    symm
    calc
      (∫ time : ℝ in Ioi 0,
        ‖F mode time‖) =
        2 * (∫ time : ℝ in Ioi 0,
          arithmeticThetaMellinMode
            (σ / 2) mode time) := by
        rw [show
          (∫ time : ℝ in Ioi 0,
            ‖F mode time‖) =
            ∫ time : ℝ in Ioi 0,
              F mode time by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro time htime
          change ‖F mode time‖ = F mode time
          rw [Real.norm_eq_abs, abs_of_nonneg]
          unfold F arithmeticThetaMellinMode
          exact mul_nonneg
            (by norm_num)
            (mul_nonneg
              (Real.rpow_nonneg htime.le _)
              (arithmeticThetaMode_nonneg time mode))]
        rw [MeasureTheory.integral_const_mul]
      _ =
        2 * (arithmeticModeRate mode) ^ (-(σ / 2)) *
          nativeRealGamma (σ / 2) := by
        rw [integral_arithmeticThetaMellinMode hhalf]
        ring
      _ =
        (2 * nativeRealGamma (σ / 2)) *
          realPowerTerm σ (mode + 1) := by
        rw [arithmeticModeRate_rpow_neg_half]
        ring
  have hinterchange :=
    MeasureTheory.integral_tsum_of_summable_integral_norm
      hFint hsumIntegralNorm
  calc
    (∫ time : ℝ in Ioi 0,
      time ^ (σ / 2 - 1) *
        renormalizedArithmeticTheta time) =
      ∫ time : ℝ in Ioi 0,
        ∑' mode : ℕ, F mode time := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro time htime
      unfold F renormalizedArithmeticTheta
      change
        time ^ (σ / 2 - 1) *
            (2 * ∑' mode : ℕ,
              arithmeticThetaMode time mode) =
          ∑' mode : ℕ,
            2 * arithmeticThetaMellinMode
              (σ / 2) mode time
      calc
        time ^ (σ / 2 - 1) *
            (2 * ∑' mode : ℕ,
              arithmeticThetaMode time mode) =
          2 * (time ^ (σ / 2 - 1) *
            ∑' mode : ℕ,
              arithmeticThetaMode time mode) := by ring
        _ =
          2 * ∑' mode : ℕ,
            time ^ (σ / 2 - 1) *
              arithmeticThetaMode time mode := by
          rw [← tsum_mul_left]
        _ =
          ∑' mode : ℕ,
            2 * (time ^ (σ / 2 - 1) *
              arithmeticThetaMode time mode) := by
          rw [← tsum_mul_left]
        _ =
          ∑' mode : ℕ,
            2 * arithmeticThetaMellinMode
              (σ / 2) mode time := by
          apply tsum_congr
          intro mode
          rfl
    _ =
      ∑' mode : ℕ,
        ∫ time : ℝ in Ioi 0,
          F mode time := by
      exact hinterchange.symm
    _ =
      ∑' mode : ℕ,
        (2 * nativeRealGamma (σ / 2)) *
          realPowerTerm σ (mode + 1) := by
      apply tsum_congr
      intro mode
      calc
        (∫ time : ℝ in Ioi 0,
          F mode time) =
          2 * (∫ time : ℝ in Ioi 0,
            arithmeticThetaMellinMode
              (σ / 2) mode time) := by
          rw [MeasureTheory.integral_const_mul]
        _ =
          (2 * nativeRealGamma (σ / 2)) *
            realPowerTerm σ (mode + 1) := by
          rw [integral_arithmeticThetaMellinMode hhalf,
            arithmeticModeRate_rpow_neg_half]
          ring
    _ =
      2 * nativeRealGamma (σ / 2) *
        (∑' mode : ℕ,
          realPowerTerm σ (mode + 1)) := by
      rw [tsum_mul_left]
    _ =
      2 * nativeRealGamma (σ / 2) *
        NativePositiveRealEuler.realAllPrimeEulerValue σ := by
      rw [tsum_positiveDirichlet_eq_allPrime hσ]

/--
The achieved bridge, together with the exact remaining boundary.

The first conjunct supplies a genuinely decaying, constant-mode-subtracted
native theta observable.  The second gives its cutoff Mellin bridge to the
native Gamma--Euler product.  Reciprocal-time self-duality and critical-strip
continuation are not consequences of these facts.
-/
theorem nativeRenormalizedEulerThetaBridge
    {σ : ℝ}
    (hσ : 1 < σ) :
    Tendsto renormalizedArithmeticTheta atTop (𝓝 0) ∧
      Tendsto
        (fun cutoff : ℕ =>
          ∫ time : ℝ in Ioi 0,
            time ^ (σ / 2 - 1) *
              finiteRenormalizedArithmeticTheta cutoff time)
        atTop
        (𝓝
          (2 * nativeRealGamma (σ / 2) *
            realAllPrimeEulerValue σ)) :=
  ⟨renormalizedArithmeticTheta_tendsto_zero,
    finiteThetaMellin_tendsto_nativeGammaEuler hσ⟩

/--
The full theorem-level achievement and its exact continuation boundary.

The remainder decays inside the completed legal Hat carrier and its full
positive-ray Mellin transform is the native Gamma--Euler value.  Nonetheless,
the already-proved outer reflection envelope still admits two distinct strip
fillers.  A reciprocal Poisson/self-duality theorem is therefore genuinely
additional data rather than a consequence smuggled into this construction.
-/
theorem nativeRenormalizedEulerThetaBridge_full_and_boundary
    {σ : ℝ}
    (hσ : 1 < σ) :
    Tendsto
        completedRenormalizedArithmeticTheta
        atTop
        (𝓝 0) ∧
      (∫ time : ℝ in Ioi 0,
        time ^ (σ / 2 - 1) *
          renormalizedArithmeticTheta time) =
        2 * nativeRealGamma (σ / 2) *
          NativePositiveRealEuler.realAllPrimeEulerValue σ ∧
      (∃ left right : ReflectiveOuterExtension,
        left ≠ right) :=
  ⟨completedRenormalizedArithmeticTheta_tendsto_zero,
    integral_renormalizedArithmeticTheta_eq_nativeGammaEuler hσ,
    reflectedOuterEuler_extension_not_unique⟩

end

end NativeRenormalizedEulerThetaBridge
end AnalyticEEP
end HatHull
end EEPRH
