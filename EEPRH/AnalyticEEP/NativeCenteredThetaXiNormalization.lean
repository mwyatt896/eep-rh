import EEPRH.AnalyticEEP.NativeHedenmalmThetaGaugeCandidate
import EEPRH.AnalyticEEP.NativeClassicalXiAgreement
import EEPRH.AnalyticEEP.NativeArithmeticThetaReciprocity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exact normalization of the centered theta Mellin channel

This module begins the independent proof of the centered theta--Xi
comparison.  The first layer is deliberately finite and termwise: after the
square-scale substitution `y = t^2`, one differentiated theta mode is a
linear combination of two ordinary Gamma kernels.  Its integral can
therefore be evaluated without any interchange of an infinite sum and an
integral.

No zero, critical-line statement, Riemann-hypothesis statement, or centered
theta analytic-law structure is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCenteredThetaXiNormalization

open Complex Filter MeasureTheory Set
open NativeHedenmalmThetaGaugeCandidate
open NativeArithmeticThetaReciprocity
open NativeRenormalizedEulerThetaBridge

noncomputable section

set_option maxHeartbeats 1000000

/-- A reusable Bochner-series criterion: summable `L¹` norms make the
pointwise `tsum` integrable.  This packages the convergence fact needed to
split the centered fourth- and second-moment channels. -/
theorem integrable_tsum_of_summable_integral_norm
    {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {F : ℕ → X → E} {mu : Measure X}
    (hFint : ∀ index, Integrable (F index) mu)
    (hFsum : Summable (fun index =>
      ∫ x, ‖F index x‖ ∂mu)) :
    Integrable (fun x => ∑' index, F index x) mu := by
  have hmeas :
      AEStronglyMeasurable (fun x => ∑' index, F index x) mu :=
    AEStronglyMeasurable.tsum (fun index =>
      (hFint index).aestronglyMeasurable)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    (∫⁻ x, ‖∑' index, F index x‖ₑ ∂mu) ≤
        ∫⁻ x, ∑' index, ‖F index x‖ₑ ∂mu := by
      apply lintegral_mono
      intro x
      exact enorm_tsum_le_tsum_enorm
    _ = ∑' index, ∫⁻ x, ‖F index x‖ₑ ∂mu := by
      rw [lintegral_tsum]
      intro index
      exact (hFint index).aestronglyMeasurable.enorm
    _ = ∑' index,
        ENNReal.ofReal (∫ x, ‖F index x‖ ∂mu) := by
      apply tsum_congr
      intro index
      exact (ofReal_integral_norm_eq_lintegral_enorm
        (hFint index)).symm
    _ < ⊤ :=
      (hFsum.tsum_ofReal_ne_top).lt_top

/-- The classical centered spectral point `s = 1/2 + i alpha`. -/
def centeredS (alpha : ℂ) : ℂ :=
  (1 / 2 : ℂ) + Complex.I * alpha

/-- Positive square frequency of the `index`-th theta mode. -/
def centeredModeRate (index : ℕ) : ℝ :=
  Real.pi * (((index + 1 : ℕ) : ℝ) ^ 2)

theorem centeredModeRate_pos (index : ℕ) :
    0 < centeredModeRate index := by
  unfold centeredModeRate
  positivity

/--
One centered theta summand after the substitution `y = t^2`.  The factor
`1/2` from `dt/t = dy/(2y)` has already been included.
-/
def centeredSquareScaleTerm
    (alpha : ℂ) (index : ℕ) (y : ℝ) : ℂ :=
  let n : ℝ := ((index + 1 : ℕ) : ℝ)
  let s := centeredS alpha
  ((Real.pi ^ 2 * n ^ 4 : ℝ) : ℂ) *
      (y : ℂ) ^ ((s + 4) / 2 - 1) *
      Complex.exp (-(centeredModeRate index * y)) -
    (((3 / 2 : ℝ) * Real.pi * n ^ 2 : ℝ) : ℂ) *
      (y : ℂ) ^ ((s + 2) / 2 - 1) *
      Complex.exp (-(centeredModeRate index * y))

/-- Closed form of one centered mode after Mellin integration. -/
def centeredModeMellinValue
    (alpha : ℂ) (index : ℕ) : ℂ :=
  let n : ℝ := ((index + 1 : ℕ) : ℝ)
  let s := centeredS alpha
  ((Real.pi : ℂ) ^ (-s / 2)) *
    ((n : ℂ) ^ (-s)) *
    ((s * (s - 1)) / 4) *
    Complex.Gamma (s / 2)

/-- The two Gamma exponents lie in the convergence half-plane whenever
`Re(s) > 1`. -/
theorem centeredGammaExponent_pos
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    0 < (((centeredS alpha + 4) / 2 : ℂ).re) ∧
      0 < (((centeredS alpha + 2) / 2 : ℂ).re) := by
  constructor <;>
    norm_num [Complex.div_re] <;>
    linarith

/-- The elementary Gamma kernel used below is integrable on the positive
half-line.  This is the convergence statement hidden behind the closed
Gamma-integral formula. -/
theorem integrableOn_cpow_mul_exp_neg_mul_Ioi
    {a : ℂ} {r : ℝ}
    (ha : 0 < a.re) (hr : 0 < r) :
    IntegrableOn
      (fun y : ℝ =>
        (y : ℂ) ^ (a - 1) * Complex.exp (-(r * y)))
      (Ioi 0) := by
  have hGamma := Complex.GammaIntegral_convergent ha
  rw [← mul_zero r, ← integrableOn_Ioi_comp_mul_left_iff _ _ hr] at hGamma
  refine IntegrableOn.congr_fun
    (hGamma.const_mul (1 / (r : ℂ) ^ (a - 1))) ?_ measurableSet_Ioi
  intro y hy
  have hy' : 0 < y := hy
  change
    1 / (r : ℂ) ^ (a - 1) *
        ((Real.exp (-(r * y)) : ℂ) *
          ((r * y : ℝ) : ℂ) ^ (a - 1)) =
      (y : ℂ) ^ (a - 1) * Complex.exp (-(r * y))
  rw [show Complex.exp (-(r * y)) =
      (Real.exp (-(r * y)) : ℂ) by
        simpa only [Complex.ofReal_neg, Complex.ofReal_mul] using
          (Complex.ofReal_exp (-(r * y))).symm]
  rw [mul_comm ((Real.exp (-(r * y)) : ℝ) : ℂ), ← mul_assoc]
  rw [Complex.ofReal_mul, mul_cpow_ofReal_nonneg hr.le hy'.le]
  have hcpow : (r : ℂ) ^ (a - 1) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]
    exact Or.inl (ofReal_ne_zero.mpr hr.ne')
  field_simp [hcpow]

/-- The convergence companion to `hasSum_mellin_pi_mul`: the same absolute
summability hypotheses imply that the Mellin integral is genuine, not merely
the default value of a totalized Bochner integral. -/
theorem mellinConvergent_of_hasSum_pi_gaussians
    {a : ℕ → ℂ} {q : ℕ → ℝ}
    {F : ℝ → ℂ} {s : ℂ}
    (hq : ∀ index, a index = 0 ∨ 0 < q index)
    (hs : 0 < s.re)
    (hF : ∀ t ∈ Ioi (0 : ℝ),
      HasSum
        (fun index =>
          a index * Real.exp (-Real.pi * q index * t))
        (F t))
    (h_sum : Summable fun index =>
      ‖a index‖ / (q index) ^ s.re) :
    MellinConvergent F s := by
  let G : ℕ → ℝ → ℂ :=
    fun index t =>
      (t : ℂ) ^ (s - 1) *
        (a index * Real.exp (-Real.pi * q index * t))
  have hGint : ∀ index,
      IntegrableOn (G index) (Ioi 0) := by
    intro index
    rcases hq index with hai | hqi
    · simp [G, hai]
    · have hp : 0 < Real.pi * q index :=
        mul_pos Real.pi_pos hqi
      have hbase :=
        integrableOn_cpow_mul_exp_neg_mul_Ioi hs hp
      refine IntegrableOn.congr_fun
        (hbase.const_mul (a index)) ?_ measurableSet_Ioi
      intro t ht
      unfold G
      simp only
      rw [show -(((Real.pi * q index : ℝ) : ℂ) * (t : ℂ)) =
          ((-((Real.pi * q index) * t) : ℝ) : ℂ) by
            norm_num [Complex.ofReal_mul]]
      rw [← Complex.ofReal_exp]
      ring
  have hGnormSum : Summable (fun index =>
      ∫ t : ℝ in Ioi 0, ‖G index t‖) := by
    have hbase :=
      (h_sum.mul_left
        (Real.Gamma s.re * Real.pi ^ (-s.re)))
    apply hbase.congr
    intro index
    rcases hq index with hai | hqi
    · simp [G, hai]
    · have hp : 0 < Real.pi * q index :=
        mul_pos Real.pi_pos hqi
      have hreal :=
        Real.integral_rpow_mul_exp_neg_mul_Ioi hs hp
      simp_rw [← neg_mul (Real.pi * q index), one_div,
        Real.inv_rpow hp.le, ← div_eq_inv_mul] at hreal
      rw [show (∫ t : ℝ in Ioi 0, ‖G index t‖) =
          ‖a index‖ *
            (∫ t : ℝ in Ioi 0,
              t ^ (s.re - 1) *
                Real.exp (-((Real.pi * q index) * t))) by
        unfold G
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have ht0 : 0 ≤ t := le_of_lt ht
        simp only
        rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
          Real.abs_exp,
          Complex.norm_cpow_eq_rpow_re_of_pos ht (s - 1)]
        simp only [sub_re, one_re]
        rw [show -Real.pi * q index * t =
            -((Real.pi * q index) * t) by ring]
        ring]
      have hreal' :
          (∫ t : ℝ in Ioi 0,
            t ^ (s.re - 1) *
              Real.exp (-((Real.pi * q index) * t))) =
            Real.Gamma s.re /
              (Real.pi * q index) ^ s.re := by
        convert hreal using 1 <;> ring
      rw [hreal']
      rw [Real.mul_rpow Real.pi_pos.le hqi.le]
      rw [Real.rpow_neg Real.pi_pos.le]
      have hpipow : Real.pi ^ s.re ≠ 0 := by positivity
      have hqpow : (q index) ^ s.re ≠ 0 := by positivity
      field_simp [hpipow, hqpow]
  have hTsum : IntegrableOn
      (fun t : ℝ => ∑' index, G index t)
      (Ioi 0) := by
    exact integrable_tsum_of_summable_integral_norm
      hGint hGnormSum
  rw [MellinConvergent]
  refine IntegrableOn.congr_fun hTsum ?_ measurableSet_Ioi
  intro t ht
  unfold G
  change (∑' index : ℕ,
      (t : ℂ) ^ (s - 1) *
        (a index * Real.exp (-Real.pi * q index * t))) =
    (t : ℂ) ^ (s - 1) * F t
  rw [tsum_mul_left, (hF t ht).tsum_eq]

/-! ## The convergent differentiated-theta series on `Re(s) > 1` -/

/-- The closed half-plane expression produced by the differentiated theta
kernel.  The coefficient is `1/4`; with the project's normalization of
`eepXi`, this is one half of `eepXi`. -/
def centeredThetaHalfPlaneValue (alpha : ℂ) : ℂ :=
  let s := centeredS alpha
  ((Real.pi : ℂ) ^ (-s / 2)) *
    Complex.Gamma (s / 2) *
    riemannZeta s *
    ((s * (s - 1)) / 4)

/-- The integrated centered modes form an absolutely summable series in the
ordinary Euler half-plane. -/
theorem summable_centeredModeMellinValue
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    Summable (fun index : ℕ =>
      centeredModeMellinValue alpha index) := by
  let s := centeredS alpha
  let C : ℂ :=
    ((Real.pi : ℂ) ^ (-s / 2)) *
      ((s * (s - 1)) / 4) *
      Complex.Gamma (s / 2)
  have hsum :=
    (summable_riemannZetaSummand hs).comp_injective
      Nat.succ_injective
  have hsum' :
      Summable (fun index : ℕ =>
        (((index + 1 : ℕ) : ℂ) ^ (-s))) := by
    apply (summable_congr
      (g := (fun n : ℕ =>
        riemannZetaSummandHom
          (ne_zero_of_one_lt_re hs) n) ∘ Nat.succ) ?_).mpr
      hsum.of_norm
    intro index
    symm
    simp [Function.comp_apply, riemannZetaSummandHom, s]
  apply (hsum'.mul_left C).congr
  intro index
  simp only [centeredModeMellinValue]
  dsimp [C, s]
  ring

/-- Summing the independently integrated modes gives the exact differentiated
theta--Gamma--zeta expression on `Re(s) > 1`. -/
theorem tsum_centeredModeMellinValue
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    (∑' index : ℕ, centeredModeMellinValue alpha index) =
      centeredThetaHalfPlaneValue alpha := by
  let s := centeredS alpha
  let C : ℂ :=
    ((Real.pi : ℂ) ^ (-s / 2)) *
      ((s * (s - 1)) / 4) *
      Complex.Gamma (s / 2)
  calc
    (∑' index : ℕ, centeredModeMellinValue alpha index) =
        ∑' index : ℕ,
          C * (((index + 1 : ℕ) : ℂ) ^ (-s)) := by
      apply tsum_congr
      intro index
      simp only [centeredModeMellinValue]
      dsimp [C, s]
      ring
    _ = C * ∑' index : ℕ,
          (((index + 1 : ℕ) : ℂ) ^ (-s)) := by
      rw [tsum_mul_left]
    _ = C * riemannZeta s := by
      apply congrArg (C * ·)
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
      apply tsum_congr
      intro index
      dsimp [s]
      simp only [Nat.cast_add, Nat.cast_one]
      simp [cpow_neg, one_div]
    _ = centeredThetaHalfPlaneValue alpha := by
      dsimp [centeredThetaHalfPlaneValue, C, s]
      ring

/-- On the Euler half-plane, the differentiated theta series is exactly half
of the project's standard entire Xi normalization.  This theorem records the
normalization coefficient explicitly. -/
theorem two_mul_tsum_centeredModeMellinValue_eq_eepXi
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    2 * (∑' index : ℕ,
      centeredModeMellinValue alpha index) =
      EEPRH.Hat.eepXi (centeredS alpha) := by
  rw [tsum_centeredModeMellinValue hs]
  have hs0 : centeredS alpha ≠ 0 :=
    ne_zero_of_one_lt_re hs
  have hs1 : centeredS alpha ≠ 1 := by
    intro hone
    have hre := congrArg Complex.re hone
    simp at hre
    linarith
  rw [EEPRH.Hat.eepXi_eq_completed hs0 hs1]
  rw [← EEPRH.Hat.gamma_mul_riemannZeta_eq_completed hs]
  dsimp [centeredThetaHalfPlaneValue]
  rw [Complex.Gammaℝ_def]
  ring

/-! ## Weighted Gaussian moments and the infinite interchange -/

/-- One positive-index Gaussian heat moment. -/
def centeredHeatMomentTerm
    (power : ℕ) (index : ℕ) (y : ℝ) : ℝ :=
  let n : ℝ := ((index + 1 : ℕ) : ℝ)
  n ^ power * Real.exp (-Real.pi * n ^ 2 * y)

/-- The corresponding infinite Gaussian heat moment. -/
def centeredHeatMoment (power : ℕ) (y : ℝ) : ℝ :=
  ∑' index : ℕ, centeredHeatMomentTerm power index y

/-- Polynomially weighted positive-index Gaussians are summable at every
positive scale. -/
theorem summable_centeredHeatMomentTerm
    (power : ℕ) {y : ℝ} (hy : 0 < y) :
    Summable (fun index : ℕ =>
      centeredHeatMomentTerm power index y) := by
  let r : ℝ := Real.pi * y
  have hr : 0 < r := mul_pos Real.pi_pos hy
  have hbase :=
    (Real.summable_pow_mul_exp_neg_nat_mul power hr).comp_injective
      Nat.succ_injective
  refine hbase.of_nonneg_of_le ?_ ?_
  · intro index
    unfold centeredHeatMomentTerm
    positivity
  · intro index
    let n : ℝ := ((index + 1 : ℕ) : ℝ)
    have hn1 : 1 ≤ n := by
      dsimp [n]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le index)
    have hnn : n ≤ n ^ 2 := by nlinarith
    have hexp :
        Real.exp (-Real.pi * n ^ 2 * y) ≤
          Real.exp (-r * n) := by
      apply Real.exp_le_exp.mpr
      dsimp [r]
      nlinarith [mul_pos Real.pi_pos hy]
    change n ^ power * Real.exp (-Real.pi * n ^ 2 * y) ≤
      n ^ power * Real.exp (-r * n)
    exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- The defining `tsum` is represented by its genuine Gaussian series on
positive scales. -/
theorem hasSum_centeredHeatMoment
    (power : ℕ) {y : ℝ} (hy : 0 < y) :
    HasSum
      (fun index : ℕ => centeredHeatMomentTerm power index y)
      (centeredHeatMoment power y) :=
  (summable_centeredHeatMomentTerm power hy).hasSum

/-! ## Differentiating the primitive Gaussian hierarchy -/

/-- A single Gaussian moment differentiates to the moment two degrees
higher.  This is the finite local identity from which the differentiated
theta kernel is obtained. -/
theorem hasDerivAt_centeredHeatMomentTerm
    (power index : ℕ) (y : ℝ) :
    HasDerivAt (centeredHeatMomentTerm power index)
      (-Real.pi * centeredHeatMomentTerm (power + 2) index y) y := by
  let n : ℝ := ((index + 1 : ℕ) : ℝ)
  change
    HasDerivAt
      (fun z : ℝ =>
        n ^ power * Real.exp (-Real.pi * n ^ 2 * z))
      (-Real.pi *
        (n ^ (power + 2) *
          Real.exp (-Real.pi * n ^ 2 * y))) y
  have hinner :
      HasDerivAt (fun z : ℝ => -Real.pi * n ^ 2 * z)
        (-Real.pi * n ^ 2) y := by
    simpa only [mul_one] using
      (hasDerivAt_id' y).const_mul (-Real.pi * n ^ 2)
  have h :
      HasDerivAt
        (fun z : ℝ =>
          n ^ power * Real.exp (-Real.pi * n ^ 2 * z))
        (n ^ power *
          (Real.exp (-Real.pi * n ^ 2 * y) *
            (-Real.pi * n ^ 2))) y := by
    exact hinner.exp.const_mul (n ^ power)
  convert h using 1
  rw [pow_add]
  ring

/-- On the positive scale ray the Gaussian hierarchy may be differentiated
termwise.  The proof uses a locally uniform Gaussian majorant, rather than
assuming an interchange of an infinite sum and a derivative. -/
theorem hasDerivAt_centeredHeatMoment
    (power : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (centeredHeatMoment power)
      (-Real.pi * centeredHeatMoment (power + 2) y) y := by
  let lower : ℝ := y / 2
  let u : ℕ → ℝ := fun index =>
    Real.pi * centeredHeatMomentTerm (power + 2) index lower
  have hlower : 0 < lower := by
    dsimp [lower]
    linarith
  have hu : Summable u := by
    exact
      (summable_centeredHeatMomentTerm (power + 2) hlower).mul_left
        Real.pi
  have hopen : IsOpen (Set.Ioi lower) := isOpen_Ioi
  have hconnected : IsPreconnected (Set.Ioi lower) := isPreconnected_Ioi
  have hderiv : ∀ index z, z ∈ Set.Ioi lower →
      HasDerivAt (centeredHeatMomentTerm power index)
        (-Real.pi * centeredHeatMomentTerm (power + 2) index z) z := by
    intro index z hz
    exact hasDerivAt_centeredHeatMomentTerm power index z
  have hbound : ∀ index z, z ∈ Set.Ioi lower →
      ‖-Real.pi * centeredHeatMomentTerm (power + 2) index z‖ ≤
        u index := by
    intro index z hz
    let n : ℝ := ((index + 1 : ℕ) : ℝ)
    have hn : 0 ≤ n := by
      dsimp [n]
      positivity
    have hexp :
        Real.exp (-Real.pi * n ^ 2 * z) ≤
          Real.exp (-Real.pi * n ^ 2 * lower) := by
      apply Real.exp_le_exp.mpr
      have hcoef : 0 ≤ Real.pi * n ^ 2 := by positivity
      calc
        -Real.pi * n ^ 2 * z = -(Real.pi * n ^ 2) * z := by ring
        _ ≤ -(Real.pi * n ^ 2) * lower :=
          mul_le_mul_of_nonpos_left hz.le (neg_nonpos.mpr hcoef)
        _ = -Real.pi * n ^ 2 * lower := by ring
    unfold u centeredHeatMomentTerm
    change
      |-Real.pi *
          (n ^ (power + 2) *
            Real.exp (-Real.pi * n ^ 2 * z))| ≤
        Real.pi *
          (n ^ (power + 2) *
            Real.exp (-Real.pi * n ^ 2 * lower))
    have hnonneg :
        0 ≤ n ^ (power + 2) *
          Real.exp (-Real.pi * n ^ 2 * z) := by positivity
    have hnonpos :
        -Real.pi *
            (n ^ (power + 2) *
              Real.exp (-Real.pi * n ^ 2 * z)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr Real.pi_pos.le) hnonneg
    rw [abs_of_nonpos hnonpos]
    rw [show
      -(-Real.pi *
          (n ^ (power + 2) *
            Real.exp (-Real.pi * n ^ 2 * z))) =
        Real.pi *
          (n ^ (power + 2) *
            Real.exp (-Real.pi * n ^ 2 * z)) by ring]
    change
      Real.pi *
          (n ^ (power + 2) *
            Real.exp (-Real.pi * n ^ 2 * z)) ≤
        Real.pi *
          (n ^ (power + 2) *
            Real.exp (-Real.pi * n ^ 2 * lower))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp (by positivity))
      Real.pi_pos.le
  have hy_mem : y ∈ Set.Ioi lower := by
    change y / 2 < y
    linarith
  have hsum : Summable
      (fun index => centeredHeatMomentTerm power index y) :=
    summable_centeredHeatMomentTerm power hy
  have hterm :=
    hasDerivAt_tsum_of_isPreconnected
      (g := fun index => centeredHeatMomentTerm power index)
      (g' := fun index z =>
        -Real.pi * centeredHeatMomentTerm (power + 2) index z)
      (u := u) (t := Set.Ioi lower) (y₀ := y) (y := y)
      hu hopen hconnected hderiv hbound hy_mem hsum hy_mem
  change HasDerivAt
      (fun z => ∑' index, centeredHeatMomentTerm power index z)
      (∑' index,
        -Real.pi * centeredHeatMomentTerm (power + 2) index y) y at hterm
  rw [tsum_mul_left] at hterm
  exact hterm

/-- The complete Jacobi theta clock in the positive square-scale variable.
The neutral channel is retained, because it is required by reciprocal-scale
Poisson symmetry. -/
def centeredFullTheta (y : ℝ) : ℝ :=
  1 + 2 * centeredHeatMoment 0 y

/-- The native arithmetic theta is exactly the complete centered Gaussian
clock after the normalization `time = pi * y`. -/
theorem fullArithmeticTheta_pi_mul_eq_centeredFullTheta
    {y : ℝ} (hy : 0 < y) :
    fullArithmeticTheta (Real.pi * y) = centeredFullTheta y := by
  unfold fullArithmeticTheta centeredFullTheta
    renormalizedArithmeticTheta centeredHeatMoment
  congr 1
  apply congrArg (fun value : ℝ => 2 * value)
  apply tsum_congr
  intro index
  unfold arithmeticThetaMode arithmeticModeRate heatDamping
    centeredHeatMomentTerm
  dsimp
  congr 1
  push_cast
  ring

/-- Exact reciprocal-scale law for the complete centered Gaussian clock. -/
theorem centeredFullTheta_reciprocal
    {y : ℝ} (hy : 0 < y) :
    centeredFullTheta y =
      (1 / y ^ (1 / 2 : ℝ)) * centeredFullTheta (1 / y) := by
  rw [← fullArithmeticTheta_pi_mul_eq_centeredFullTheta hy,
    fullArithmeticTheta_pi_mul_reciprocal hy]
  have hyinv : 0 < 1 / y := one_div_pos.mpr hy
  rw [show Real.pi / y = Real.pi * (1 / y) by
      field_simp [hy.ne'],
    fullArithmeticTheta_pi_mul_eq_centeredFullTheta hyinv]

/-- First scale derivative of the complete centered clock. -/
def centeredFullThetaDeriv (y : ℝ) : ℝ :=
  -2 * Real.pi * centeredHeatMoment 2 y

/-- Second scale derivative of the complete centered clock. -/
def centeredFullThetaSecond (y : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * centeredHeatMoment 4 y

/-- The first derivative of the complete theta clock is the second Gaussian
moment. -/
theorem hasDerivAt_centeredFullTheta
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt centeredFullTheta (centeredFullThetaDeriv y) y := by
  change HasDerivAt
    (fun z => 1 + 2 * centeredHeatMoment 0 z)
    (-2 * Real.pi * centeredHeatMoment 2 y) y
  have h :=
    ((hasDerivAt_centeredHeatMoment 0 hy).const_mul 2).const_add 1
  refine h.congr_deriv ?_
  norm_num
  ring

/-- The derivative clock differentiates once more to the fourth Gaussian
moment. -/
theorem hasDerivAt_centeredFullThetaDeriv
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt centeredFullThetaDeriv (centeredFullThetaSecond y) y := by
  change HasDerivAt
    (fun z => -2 * Real.pi * centeredHeatMoment 2 z)
    (2 * Real.pi ^ 2 * centeredHeatMoment 4 y) y
  have h :=
    (hasDerivAt_centeredHeatMoment 2 hy).const_mul
      (-2 * Real.pi)
  refine h.congr_deriv ?_
  norm_num
  ring

/-! ## Differentiated reciprocal-scale law -/

/-- The reciprocal presentation of the complete theta clock. -/
def centeredThetaReciprocalSide (y : ℝ) : ℝ :=
  y ^ (-1 / 2 : ℝ) * centeredFullTheta (1 / y)

/-- The exact first derivative produced by the product and reciprocal chain
rules.  It is intentionally left in unsimplified local-routing form so that
its provenance from the primitive reciprocal law remains visible. -/
def centeredThetaReciprocalFirst (y : ℝ) : ℝ :=
  (1 * (-1 / 2 : ℝ) * y ^ ((-1 / 2 : ℝ) - 1)) *
      centeredFullTheta (1 / y) +
    y ^ (-1 / 2 : ℝ) *
      (centeredFullThetaDeriv (1 / y) * (-1 / y ^ 2))

/-- The reciprocal presentation has the derivative dictated by the local
product and inversion rules. -/
theorem hasDerivAt_centeredThetaReciprocalSide
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt centeredThetaReciprocalSide
      (centeredThetaReciprocalFirst y) y := by
  have hyinv : 0 < 1 / y := one_div_pos.mpr hy
  have hpow :=
    (hasDerivAt_id y).rpow_const
      (p := (-1 / 2 : ℝ)) (Or.inl hy.ne')
  have hinv :
      HasDerivAt (fun z : ℝ => 1 / z) (-1 / y ^ 2) y := by
    simpa only [one_div, neg_div] using (hasDerivAt_inv hy.ne')
  have htheta :=
    (hasDerivAt_centeredFullTheta hyinv).comp y hinv
  change HasDerivAt
      (fun z : ℝ =>
        z ^ (-1 / 2 : ℝ) * centeredFullTheta (1 / z))
      (centeredThetaReciprocalFirst y) y
  exact hpow.mul htheta

/-- Differentiating the primitive theta reciprocity gives the exact first
reciprocal transport law. -/
theorem centeredFullThetaDeriv_eq_reciprocalFirst
    {y : ℝ} (hy : 0 < y) :
    centeredFullThetaDeriv y = centeredThetaReciprocalFirst y := by
  have heq :
      centeredFullTheta =ᶠ[nhds y] centeredThetaReciprocalSide := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    unfold centeredThetaReciprocalSide
    have hcoefficient :
        1 / z ^ (1 / 2 : ℝ) = z ^ (-1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg hz.le]
      simp only [one_div]
    rw [centeredFullTheta_reciprocal hz, hcoefficient]
  have hleft := hasDerivAt_centeredFullTheta hy
  have hright :=
    (hasDerivAt_centeredThetaReciprocalSide hy).congr_of_eventuallyEq
      heq
  exact hleft.unique hright

/-- Multiplying a real scale power by the derivative of inversion lowers its
homogeneity by two. -/
theorem rpow_mul_one_div_sq
    {y : ℝ} (hy : 0 < y) (a : ℝ) :
    y ^ a * (1 / y ^ 2) = y ^ (a - 2) := by
  have hnegTwo :
      1 / y ^ 2 = y ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hy.le]
    norm_num [Real.rpow_natCast, one_div]
  rw [hnegTwo, ← Real.rpow_add hy]
  congr 1

/-- Simplified first reciprocal derivative. -/
def centeredThetaReciprocalFirstSimple (y : ℝ) : ℝ :=
  (-1 / 2 : ℝ) * y ^ (-3 / 2 : ℝ) * centeredFullTheta (1 / y) -
    y ^ (-5 / 2 : ℝ) * centeredFullThetaDeriv (1 / y)

/-- The local-routing derivative and its homogeneous closed form agree. -/
theorem centeredThetaReciprocalFirst_eq_simple
    {y : ℝ} (hy : 0 < y) :
    centeredThetaReciprocalFirst y =
      centeredThetaReciprocalFirstSimple y := by
  have hhalf :
      ((-1 / 2 : ℝ) - 1) = (-3 / 2 : ℝ) := by ring
  have hscale := rpow_mul_one_div_sq hy (-1 / 2 : ℝ)
  unfold centeredThetaReciprocalFirst
    centeredThetaReciprocalFirstSimple
  rw [hhalf]
  calc
    (1 * (-1 / 2 : ℝ) * y ^ (-3 / 2 : ℝ)) *
          centeredFullTheta (1 / y) +
        y ^ (-1 / 2 : ℝ) *
          (centeredFullThetaDeriv (1 / y) * (-1 / y ^ 2)) =
      (-1 / 2 : ℝ) * y ^ (-3 / 2 : ℝ) *
          centeredFullTheta (1 / y) -
        (y ^ (-1 / 2 : ℝ) * (1 / y ^ 2)) *
          centeredFullThetaDeriv (1 / y) := by ring
    _ = _ := by
      rw [hscale]
      norm_num

/-- First reciprocal law in homogeneous closed form. -/
theorem centeredFullThetaDeriv_reciprocal
    {y : ℝ} (hy : 0 < y) :
    centeredFullThetaDeriv y =
      centeredThetaReciprocalFirstSimple y := by
  rw [centeredFullThetaDeriv_eq_reciprocalFirst hy,
    centeredThetaReciprocalFirst_eq_simple hy]

/-- Closed form of the second reciprocal derivative. -/
def centeredThetaReciprocalSecond (y : ℝ) : ℝ :=
  (3 / 4 : ℝ) * y ^ (-5 / 2 : ℝ) * centeredFullTheta (1 / y) +
    3 * y ^ (-7 / 2 : ℝ) * centeredFullThetaDeriv (1 / y) +
    y ^ (-9 / 2 : ℝ) * centeredFullThetaSecond (1 / y)

/-- The homogeneous first reciprocal derivative differentiates to the stated
second reciprocal channel. -/
theorem hasDerivAt_centeredThetaReciprocalFirstSimple
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt centeredThetaReciprocalFirstSimple
      (centeredThetaReciprocalSecond y) y := by
  have hyinv : 0 < 1 / y := one_div_pos.mpr hy
  have hinv :
      HasDerivAt (fun z : ℝ => 1 / z) (-1 / y ^ 2) y := by
    simpa only [one_div, neg_div] using (hasDerivAt_inv hy.ne')
  have htheta :=
    (hasDerivAt_centeredFullTheta hyinv).comp y hinv
  have hthetaDeriv :=
    (hasDerivAt_centeredFullThetaDeriv hyinv).comp y hinv
  have hpowThree :=
    (hasDerivAt_id' y).rpow_const
      (p := (-3 / 2 : ℝ)) (Or.inl hy.ne')
  have hpowFive :=
    (hasDerivAt_id' y).rpow_const
      (p := (-5 / 2 : ℝ)) (Or.inl hy.ne')
  have hleft :=
    (hpowThree.const_mul (-1 / 2 : ℝ)).mul htheta
  have hright := hpowFive.mul hthetaDeriv
  have hscaleThree := rpow_mul_one_div_sq hy (-3 / 2 : ℝ)
  have hscaleFive := rpow_mul_one_div_sq hy (-5 / 2 : ℝ)
  have hxThree :
      y ^ (-3 / 2 : ℝ) * (-1 / y ^ 2) =
        -y ^ (-7 / 2 : ℝ) := by
    calc
      y ^ (-3 / 2 : ℝ) * (-1 / y ^ 2) =
          -(y ^ (-3 / 2 : ℝ) * (1 / y ^ 2)) := by ring
      _ = -y ^ (-7 / 2 : ℝ) := by
        rw [hscaleThree]
        norm_num
  have hxFive :
      y ^ (-5 / 2 : ℝ) * (-1 / y ^ 2) =
        -y ^ (-9 / 2 : ℝ) := by
    calc
      y ^ (-5 / 2 : ℝ) * (-1 / y ^ 2) =
          -(y ^ (-5 / 2 : ℝ) * (1 / y ^ 2)) := by ring
      _ = -y ^ (-9 / 2 : ℝ) := by
        rw [hscaleFive]
        norm_num
  have hmiddle :
      (-1 / 2 : ℝ) * y ^ (-3 / 2 : ℝ) *
          (centeredFullThetaDeriv (1 / y) * (-1 / y ^ 2)) =
        (1 / 2 : ℝ) * y ^ (-7 / 2 : ℝ) *
          centeredFullThetaDeriv (1 / y) := by
    calc
      (-1 / 2 : ℝ) * y ^ (-3 / 2 : ℝ) *
          (centeredFullThetaDeriv (1 / y) * (-1 / y ^ 2)) =
        (-1 / 2 : ℝ) *
          ((y ^ (-3 / 2 : ℝ) * (-1 / y ^ 2)) *
            centeredFullThetaDeriv (1 / y)) := by ring
      _ = (1 / 2 : ℝ) * y ^ (-7 / 2 : ℝ) *
          centeredFullThetaDeriv (1 / y) := by
        rw [hxThree]
        ring
  have hlast :
      y ^ (-5 / 2 : ℝ) *
          (centeredFullThetaSecond (1 / y) * (-1 / y ^ 2)) =
        -y ^ (-9 / 2 : ℝ) * centeredFullThetaSecond (1 / y) := by
    rw [show y ^ (-5 / 2 : ℝ) *
        (centeredFullThetaSecond (1 / y) * (-1 / y ^ 2)) =
      (y ^ (-5 / 2 : ℝ) * (-1 / y ^ 2)) *
        centeredFullThetaSecond (1 / y) by ring,
      hxFive]
  have hraw := hleft.sub hright
  change HasDerivAt centeredThetaReciprocalFirstSimple _ y at hraw
  refine hraw.congr_deriv ?_
  unfold centeredThetaReciprocalSecond
  rw [show (-3 / 2 : ℝ) - 1 = -5 / 2 by ring,
    show (-5 / 2 : ℝ) - 1 = -7 / 2 by ring]
  simp only [Function.comp_apply]
  rw [hmiddle, hlast]
  ring

/-- Differentiating the first reciprocal law gives the exact second
reciprocal transport law. -/
theorem centeredFullThetaSecond_reciprocal
    {y : ℝ} (hy : 0 < y) :
    centeredFullThetaSecond y =
      centeredThetaReciprocalSecond y := by
  have heq :
      centeredFullThetaDeriv =ᶠ[nhds y]
        centeredThetaReciprocalFirstSimple := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact centeredFullThetaDeriv_reciprocal hz
  have hleft := hasDerivAt_centeredFullThetaDeriv hy
  have hright :=
    (hasDerivAt_centeredThetaReciprocalFirstSimple hy).congr_of_eventuallyEq
      heq
  exact hleft.unique hright

/-! ## The reciprocal invariant differentiated-theta current -/

/-- The scale-balanced second-order theta current.  The exponents are forced
by the square-scale Jacobian of the centered Mellin channel. -/
def centeredThetaInvariantCurrent (y : ℝ) : ℝ :=
  y ^ (9 / 4 : ℝ) * centeredFullThetaSecond y +
    (3 / 2 : ℝ) * y ^ (5 / 4 : ℝ) * centeredFullThetaDeriv y

/-- Product rule for real scale powers on the positive ray. -/
theorem rpow_mul_rpow
    {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    y ^ a * y ^ b = y ^ (a + b) := by
  exact (Real.rpow_add hy a b).symm

/-- The differentiated theta current is invariant under reciprocal scale.
This is the exact cancellation of the neutral first-derivative terms after
twice differentiating Poisson reciprocity. -/
theorem centeredThetaInvariantCurrent_reciprocal
    {y : ℝ} (hy : 0 < y) :
    centeredThetaInvariantCurrent y =
      centeredThetaInvariantCurrent (1 / y) := by
  have hyinv : 0 < 1 / y := one_div_pos.mpr hy
  have h95 :
      y ^ (9 / 4 : ℝ) * y ^ (-5 / 2 : ℝ) =
        y ^ (-1 / 4 : ℝ) := by
    rw [rpow_mul_rpow hy]
    norm_num
  have h97 :
      y ^ (9 / 4 : ℝ) * y ^ (-7 / 2 : ℝ) =
        y ^ (-5 / 4 : ℝ) := by
    rw [rpow_mul_rpow hy]
    norm_num
  have h99 :
      y ^ (9 / 4 : ℝ) * y ^ (-9 / 2 : ℝ) =
        y ^ (-9 / 4 : ℝ) := by
    rw [rpow_mul_rpow hy]
    norm_num
  have h53 :
      y ^ (5 / 4 : ℝ) * y ^ (-3 / 2 : ℝ) =
        y ^ (-1 / 4 : ℝ) := by
    rw [rpow_mul_rpow hy]
    norm_num
  have h55 :
      y ^ (5 / 4 : ℝ) * y ^ (-5 / 2 : ℝ) =
        y ^ (-5 / 4 : ℝ) := by
    rw [rpow_mul_rpow hy]
    norm_num
  have hinvNine :
      (1 / y) ^ (9 / 4 : ℝ) = y ^ (-9 / 4 : ℝ) := by
    rw [show 1 / y = y⁻¹ by simp [one_div], Real.inv_rpow hy.le,
      ← Real.rpow_neg hy.le]
    norm_num
  have hinvFive :
      (1 / y) ^ (5 / 4 : ℝ) = y ^ (-5 / 4 : ℝ) := by
    rw [show 1 / y = y⁻¹ by simp [one_div], Real.inv_rpow hy.le,
      ← Real.rpow_neg hy.le]
    norm_num
  unfold centeredThetaInvariantCurrent
  rw [centeredFullThetaSecond_reciprocal hy,
    centeredFullThetaDeriv_reciprocal hy]
  unfold centeredThetaReciprocalSecond
    centeredThetaReciprocalFirstSimple
  calc
    y ^ (9 / 4 : ℝ) *
          ((3 / 4 : ℝ) * y ^ (-5 / 2 : ℝ) *
              centeredFullTheta (1 / y) +
            3 * y ^ (-7 / 2 : ℝ) *
              centeredFullThetaDeriv (1 / y) +
            y ^ (-9 / 2 : ℝ) *
              centeredFullThetaSecond (1 / y)) +
        (3 / 2 : ℝ) * y ^ (5 / 4 : ℝ) *
          ((-1 / 2 : ℝ) * y ^ (-3 / 2 : ℝ) *
              centeredFullTheta (1 / y) -
            y ^ (-5 / 2 : ℝ) *
              centeredFullThetaDeriv (1 / y)) =
      y ^ (-9 / 4 : ℝ) * centeredFullThetaSecond (1 / y) +
        (3 / 2 : ℝ) * y ^ (-5 / 4 : ℝ) *
          centeredFullThetaDeriv (1 / y) := by
      calc
        _ = (3 / 4 : ℝ) *
                (y ^ (9 / 4 : ℝ) * y ^ (-5 / 2 : ℝ)) *
                centeredFullTheta (1 / y) +
              3 * (y ^ (9 / 4 : ℝ) * y ^ (-7 / 2 : ℝ)) *
                centeredFullThetaDeriv (1 / y) +
              (y ^ (9 / 4 : ℝ) * y ^ (-9 / 2 : ℝ)) *
                centeredFullThetaSecond (1 / y) -
              (3 / 4 : ℝ) *
                (y ^ (5 / 4 : ℝ) * y ^ (-3 / 2 : ℝ)) *
                centeredFullTheta (1 / y) -
              (3 / 2 : ℝ) *
                (y ^ (5 / 4 : ℝ) * y ^ (-5 / 2 : ℝ)) *
                centeredFullThetaDeriv (1 / y) := by ring
        _ = _ := by rw [h95, h97, h99, h53, h55]; ring
    _ = (1 / y) ^ (9 / 4 : ℝ) *
          centeredFullThetaSecond (1 / y) +
        (3 / 2 : ℝ) * (1 / y) ^ (5 / 4 : ℝ) *
          centeredFullThetaDeriv (1 / y) := by
      rw [hinvNine, hinvFive]

/-- The fourth heat moment has precisely the zeta summability exponent needed
at Mellin parameter `(s+4)/2`. -/
theorem summable_fourthMomentMellinWeight
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    Summable (fun index : ℕ =>
      ‖((((index + 1 : ℕ) : ℝ) ^ 4 : ℝ) : ℂ)‖ /
        ((((index + 1 : ℕ) : ℝ) ^ 2) ^
          (((centeredS alpha + 4) / 2 : ℂ).re))) := by
  have hbase :=
    (Real.summable_nat_rpow_inv.mpr hs).comp_injective
      Nat.succ_injective
  apply hbase.congr
  intro index
  let n : ℝ := ((index + 1 : ℕ) : ℝ)
  have hn : 0 < n := by
    dsimp [n]
    positivity
  symm
  rw [norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ n ^ 4)]
  change n ^ 4 / (n ^ 2) ^
      (((centeredS alpha + 4) / 2 : ℂ).re) =
    (n ^ (centeredS alpha).re)⁻¹
  rw [← Real.rpow_natCast n 4,
    ← Real.rpow_natCast n 2]
  calc
    n ^ (4 : ℝ) /
          (n ^ (2 : ℝ)) ^
            (((centeredS alpha + 4) / 2 : ℂ).re) =
        n ^ (4 : ℝ) /
          n ^ ((centeredS alpha).re + 4) := by
            rw [← Real.rpow_mul hn.le]
            congr 2
            norm_num [Complex.div_re]
            ring
    _ = n ^ ((4 : ℝ) - ((centeredS alpha).re + 4)) := by
      exact (Real.rpow_sub hn _ _).symm
    _ = n ^ (-(centeredS alpha).re) := by ring_nf
    _ = (n ^ (centeredS alpha).re)⁻¹ :=
      Real.rpow_neg hn.le _

/-- The second heat moment has the same zeta summability exponent at Mellin
parameter `(s+2)/2`. -/
theorem summable_secondMomentMellinWeight
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    Summable (fun index : ℕ =>
      ‖((((index + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)‖ /
        ((((index + 1 : ℕ) : ℝ) ^ 2) ^
          (((centeredS alpha + 2) / 2 : ℂ).re))) := by
  have hbase :=
    (Real.summable_nat_rpow_inv.mpr hs).comp_injective
      Nat.succ_injective
  apply hbase.congr
  intro index
  let n : ℝ := ((index + 1 : ℕ) : ℝ)
  have hn : 0 < n := by
    dsimp [n]
    positivity
  symm
  rw [norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ n ^ 2)]
  change n ^ 2 / (n ^ 2) ^
      (((centeredS alpha + 2) / 2 : ℂ).re) =
    (n ^ (centeredS alpha).re)⁻¹
  rw [← Real.rpow_natCast n 2]
  calc
    n ^ (2 : ℝ) /
          (n ^ (2 : ℝ)) ^
            (((centeredS alpha + 2) / 2 : ℂ).re) =
        n ^ (2 : ℝ) /
          n ^ ((centeredS alpha).re + 2) := by
            rw [← Real.rpow_mul hn.le]
            congr 2
            norm_num [Complex.div_re]
            ring
    _ = n ^ ((2 : ℝ) - ((centeredS alpha).re + 2)) := by
      exact (Real.rpow_sub hn _ _).symm
    _ = n ^ (-(centeredS alpha).re) := by ring_nf
    _ = (n ^ (centeredS alpha).re)⁻¹ :=
      Real.rpow_neg hn.le _

/-- Mellin summation theorem for the fourth Gaussian moment.  This theorem is
the rigorous infinite sum--integral interchange for the first half of the
centered kernel. -/
theorem hasSum_fourthMomentMellin
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    HasSum
      (fun index : ℕ =>
        (Real.pi : ℂ) ^ (-((centeredS alpha + 4) / 2)) *
          Complex.Gamma ((centeredS alpha + 4) / 2) *
          ((((index + 1 : ℕ) : ℝ) ^ 4 : ℝ) : ℂ) /
          ((((index + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^
            ((centeredS alpha + 4) / 2))
      (mellin
        (fun y : ℝ => (centeredHeatMoment 4 y : ℂ))
        ((centeredS alpha + 4) / 2)) := by
  apply hasSum_mellin_pi_mul
  · intro index
    right
    positivity
  · norm_num [Complex.div_re]
    linarith [hs]
  · intro y hy
    have hreal := hasSum_centeredHeatMoment 4 hy
    have hcomplex := Complex.hasSum_ofReal.mpr hreal
    simpa only [centeredHeatMomentTerm,
      Complex.ofReal_mul] using hcomplex
  · exact summable_fourthMomentMellinWeight hs

/-- Mellin summation theorem for the second Gaussian moment. -/
theorem hasSum_secondMomentMellin
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    HasSum
      (fun index : ℕ =>
        (Real.pi : ℂ) ^ (-((centeredS alpha + 2) / 2)) *
          Complex.Gamma ((centeredS alpha + 2) / 2) *
          ((((index + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) /
          ((((index + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^
            ((centeredS alpha + 2) / 2))
      (mellin
        (fun y : ℝ => (centeredHeatMoment 2 y : ℂ))
        ((centeredS alpha + 2) / 2)) := by
  apply hasSum_mellin_pi_mul
  · intro index
    right
    positivity
  · norm_num [Complex.div_re]
    linarith [hs]
  · intro y hy
    have hreal := hasSum_centeredHeatMoment 2 hy
    have hcomplex := Complex.hasSum_ofReal.mpr hreal
    simpa only [centeredHeatMomentTerm,
      Complex.ofReal_mul] using hcomplex
  · exact summable_secondMomentMellinWeight hs

/-- Absolute convergence of the fourth heat-moment Mellin channel.  This is
the convergence half of `hasSum_fourthMomentMellin`; keeping it as a named
theorem lets all later integral linearity use genuine Bochner integrals. -/
theorem mellinConvergent_fourthMoment
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    MellinConvergent
      (fun y : ℝ => (centeredHeatMoment 4 y : ℂ))
      ((centeredS alpha + 4) / 2) := by
  apply mellinConvergent_of_hasSum_pi_gaussians
    (a := fun index : ℕ =>
      (((index + 1 : ℕ) : ℝ) ^ 4 : ℝ))
    (q := fun index : ℕ =>
      (((index + 1 : ℕ) : ℝ) ^ 2))
    (F := fun y : ℝ => (centeredHeatMoment 4 y : ℂ))
    (s := (centeredS alpha + 4) / 2)
  · intro index
    right
    positivity
  · norm_num [Complex.div_re]
    linarith [hs]
  · intro y hy
    have hreal := hasSum_centeredHeatMoment 4 hy
    have hcomplex := Complex.hasSum_ofReal.mpr hreal
    simpa only [centeredHeatMomentTerm,
      Complex.ofReal_mul] using hcomplex
  · exact summable_fourthMomentMellinWeight hs

/-- Absolute convergence of the second heat-moment Mellin channel. -/
theorem mellinConvergent_secondMoment
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    MellinConvergent
      (fun y : ℝ => (centeredHeatMoment 2 y : ℂ))
      ((centeredS alpha + 2) / 2) := by
  apply mellinConvergent_of_hasSum_pi_gaussians
    (a := fun index : ℕ =>
      (((index + 1 : ℕ) : ℝ) ^ 2 : ℝ))
    (q := fun index : ℕ =>
      (((index + 1 : ℕ) : ℝ) ^ 2))
    (F := fun y : ℝ => (centeredHeatMoment 2 y : ℂ))
    (s := (centeredS alpha + 2) / 2)
  · intro index
    right
    positivity
  · norm_num [Complex.div_re]
    linarith [hs]
  · intro y hy
    have hreal := hasSum_centeredHeatMoment 2 hy
    have hcomplex := Complex.hasSum_ofReal.mpr hreal
    simpa only [centeredHeatMomentTerm,
      Complex.ofReal_mul] using hcomplex
  · exact summable_secondMomentMellinWeight hs

/-- The square-scale Mellin channel before converting back to logarithmic
scale.  It is the exact difference of the fourth and second Gaussian moment
transforms. -/
def centeredSquareScaleMellin (alpha : ℂ) : ℂ :=
  (Real.pi ^ 2 : ℝ) *
      mellin (fun y : ℝ => (centeredHeatMoment 4 y : ℂ))
        ((centeredS alpha + 4) / 2) -
    ((3 / 2 : ℝ) * Real.pi) *
      mellin (fun y : ℝ => (centeredHeatMoment 2 y : ℂ))
        ((centeredS alpha + 2) / 2)

/-- Closed form of the fourth-moment Mellin transform. -/
theorem mellin_fourthMoment_eq
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    mellin (fun y : ℝ => (centeredHeatMoment 4 y : ℂ))
        ((centeredS alpha + 4) / 2) =
      (Real.pi : ℂ) ^ (-((centeredS alpha + 4) / 2)) *
        Complex.Gamma ((centeredS alpha + 4) / 2) *
        riemannZeta (centeredS alpha) := by
  rw [← (hasSum_fourthMomentMellin hs).tsum_eq]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro index
  let z : ℂ := (index : ℂ) + 1
  have hz : z ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    have hpos : 0 < (index : ℝ) + 1 := by positivity
    norm_num [z] at hre
    linarith
  have harg : z.arg = 0 := by
    rw [show z = ((((index : ℝ) + 1 : ℝ) : ℂ)) by
      norm_num [z]]
    exact Complex.arg_ofReal_of_nonneg (by positivity)
  have hlt : -Real.pi < (2 : ℕ) * z.arg := by
    simp [harg, Real.pi_pos]
  have hle : (2 : ℕ) * z.arg ≤ Real.pi := by
    simp [harg, Real.pi_pos.le]
  rw [mul_div_assoc]
  apply congrArg
    (fun z : ℂ =>
      ((Real.pi : ℂ) ^ (-((centeredS alpha + 4) / 2)) *
        Complex.Gamma ((centeredS alpha + 4) / 2)) * z)
  simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_pow]
  rw [show ((((index : ℝ) + 1 : ℝ) : ℂ)) =
      (index : ℂ) + 1 by norm_num]
  change z ^ 4 /
      ((z ^ 2) ^ ((centeredS alpha + 4) / 2)) =
    1 / z ^ (centeredS alpha)
  rw [← Complex.cpow_nat_mul' hlt hle]
  rw [show ((2 : ℕ) : ℂ) * ((centeredS alpha + 4) / 2) =
      centeredS alpha + 4 by ring]
  rw [Complex.cpow_add _ _ hz]
  field_simp [hz]
  exact (Complex.cpow_natCast z 4).symm

/-- Closed form of the second-moment Mellin transform. -/
theorem mellin_secondMoment_eq
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    mellin (fun y : ℝ => (centeredHeatMoment 2 y : ℂ))
        ((centeredS alpha + 2) / 2) =
      (Real.pi : ℂ) ^ (-((centeredS alpha + 2) / 2)) *
        Complex.Gamma ((centeredS alpha + 2) / 2) *
        riemannZeta (centeredS alpha) := by
  rw [← (hasSum_secondMomentMellin hs).tsum_eq]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro index
  let z : ℂ := (index : ℂ) + 1
  have hz : z ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    have hpos : 0 < (index : ℝ) + 1 := by positivity
    norm_num [z] at hre
    linarith
  have harg : z.arg = 0 := by
    rw [show z = ((((index : ℝ) + 1 : ℝ) : ℂ)) by
      norm_num [z]]
    exact Complex.arg_ofReal_of_nonneg (by positivity)
  have hlt : -Real.pi < (2 : ℕ) * z.arg := by
    simp [harg, Real.pi_pos]
  have hle : (2 : ℕ) * z.arg ≤ Real.pi := by
    simp [harg, Real.pi_pos.le]
  rw [mul_div_assoc]
  apply congrArg
    (fun z : ℂ =>
      ((Real.pi : ℂ) ^ (-((centeredS alpha + 2) / 2)) *
        Complex.Gamma ((centeredS alpha + 2) / 2)) * z)
  simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_pow]
  rw [show ((((index : ℝ) + 1 : ℝ) : ℂ)) =
      (index : ℂ) + 1 by norm_num]
  change z ^ 2 /
      ((z ^ 2) ^ ((centeredS alpha + 2) / 2)) =
    1 / z ^ (centeredS alpha)
  rw [← Complex.cpow_nat_mul' hlt hle]
  rw [show ((2 : ℕ) : ℂ) * ((centeredS alpha + 2) / 2) =
      centeredS alpha + 2 by ring]
  rw [Complex.cpow_add _ _ hz]
  field_simp [hz]
  exact (Complex.cpow_natCast z 2).symm

/-- The genuine infinite square-scale channel has the corrected half-Xi value
on the Euler half-plane. -/
theorem centeredSquareScaleMellin_eq_halfPlaneValue
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    centeredSquareScaleMellin alpha =
      centeredThetaHalfPlaneValue alpha := by
  rw [centeredSquareScaleMellin,
    mellin_fourthMoment_eq hs,
    mellin_secondMoment_eq hs]
  let s := centeredS alpha
  have hs2 : s / 2 ≠ 0 := by
    apply div_ne_zero
    · exact ne_zero_of_one_lt_re hs
    · norm_num
  have hs2p1 : s / 2 + 1 ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    norm_num [Complex.div_re] at hre
    linarith [hs]
  rw [show (s + 4) / 2 = s / 2 + 2 by ring,
      show (s + 2) / 2 = s / 2 + 1 by ring]
  rw [show -(s / 2 + 2) = -s / 2 - 2 by ring,
      show -(s / 2 + 1) = -s / 2 - 1 by ring]
  rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  rw [show s / 2 + 2 = (s / 2 + 1) + 1 by ring]
  rw [Complex.Gamma_add_one (s / 2 + 1) hs2p1,
      Complex.Gamma_add_one (s / 2) hs2]
  dsimp [centeredThetaHalfPlaneValue, s]
  norm_num [Complex.cpow_ofNat]
  field_simp [Real.pi_ne_zero]
  ring

/-! ## Coordinate substitutions back to the published log-scale channel -/

/-- Global substitution `t = exp x`, stated in the exact vector-valued form
needed by the bilateral log-scale transform. -/
theorem integral_comp_exp_univ (g : ℝ → ℂ) :
    (∫ x : ℝ, (Real.exp x : ℂ) * g (Real.exp x)) =
      ∫ t : ℝ in Ioi 0, g t := by
  symm
  rw [← Real.range_exp]
  change (∫ t : ℝ in Set.range Real.exp, g t) = _
  rw [← Set.image_univ]
  simpa [abs_of_pos (Real.exp_pos _)] using
    (integral_image_eq_integral_abs_deriv_smul
      (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ))
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x _ y _ hxy => Real.exp_injective hxy)
      g)

/-! ## Identification with the concrete differentiated-theta kernel -/

/-- The summand used in the published differentiated-theta kernel is the
exact linear combination of the fourth and second Gaussian heat moments.
This is a pointwise identity; no Mellin transform or zeta function occurs in
its proof. -/
theorem centeredThetaKernelTerm_eq_heatMomentTerms
    (index : ℕ) (scale : ℝ) :
    centeredThetaKernelTerm index scale =
      2 * Real.pi * centeredHeatMomentTerm 4 index (scale ^ 2) -
        3 * scale⁻¹ ^ 2 *
          centeredHeatMomentTerm 2 index (scale ^ 2) := by
  unfold centeredThetaKernelTerm centeredHeatMomentTerm
  dsimp
  push_cast
  ring

/-- On every nonzero scale, summing the differentiated-theta terms gives the
same fourth-minus-second moment decomposition. -/
theorem tsum_centeredThetaKernelTerm_eq_heatMoments
    {scale : ℝ} (hscale : scale ≠ 0) :
    (∑' index : ℕ, centeredThetaKernelTerm index scale) =
      2 * Real.pi * centeredHeatMoment 4 (scale ^ 2) -
        3 * scale⁻¹ ^ 2 * centeredHeatMoment 2 (scale ^ 2) := by
  have hsquare : 0 < scale ^ 2 := sq_pos_of_ne_zero hscale
  have hfour := summable_centeredHeatMomentTerm 4 hsquare
  have htwo := summable_centeredHeatMomentTerm 2 hsquare
  calc
    (∑' index : ℕ, centeredThetaKernelTerm index scale) =
        ∑' index : ℕ,
          (2 * Real.pi * centeredHeatMomentTerm 4 index (scale ^ 2) -
            3 * scale⁻¹ ^ 2 *
              centeredHeatMomentTerm 2 index (scale ^ 2)) := by
      apply tsum_congr
      intro index
      exact centeredThetaKernelTerm_eq_heatMomentTerms index scale
    _ = 2 * Real.pi *
          (∑' index : ℕ,
            centeredHeatMomentTerm 4 index (scale ^ 2)) -
        3 * scale⁻¹ ^ 2 *
          (∑' index : ℕ,
            centeredHeatMomentTerm 2 index (scale ^ 2)) := by
      rw [(hfour.mul_left _).tsum_sub (htwo.mul_left _),
        tsum_mul_left, tsum_mul_left]
    _ = 2 * Real.pi * centeredHeatMoment 4 (scale ^ 2) -
        3 * scale⁻¹ ^ 2 * centeredHeatMoment 2 (scale ^ 2) := by
      rfl

/-- The concrete real theta kernel is exactly the square-scale heat-moment
current used above. -/
theorem centeredThetaKernel_eq_heatMoments
    {scale : ℝ} (hscale : scale ≠ 0) :
    centeredThetaKernel scale =
      Real.pi * scale ^ (9 / 2 : ℝ) *
        (2 * Real.pi * centeredHeatMoment 4 (scale ^ 2) -
          3 * scale⁻¹ ^ 2 * centeredHeatMoment 2 (scale ^ 2)) := by
  unfold centeredThetaKernel
  rw [tsum_centeredThetaKernelTerm_eq_heatMoments hscale]

/-- A positive square scale converts the square-scale hierarchy exponents
into the logarithmic centered-kernel exponents. -/
theorem sq_rpow
    {scale : ℝ} (hscale : 0 < scale) (a : ℝ) :
    (scale ^ 2) ^ a = scale ^ (2 * a) := by
  calc
    (scale ^ 2) ^ a = (scale ^ (2 : ℝ)) ^ a := by
      congr 1
      exact (Real.rpow_natCast scale 2).symm
    _ = scale ^ ((2 : ℝ) * a) :=
      (Real.rpow_mul hscale.le 2 a).symm

/-- The concrete differentiated-theta kernel is exactly the reciprocal
invariant current evaluated at the square scale. -/
theorem centeredThetaInvariantCurrent_sq_eq_kernel
    {scale : ℝ} (hscale : 0 < scale) :
    centeredThetaInvariantCurrent (scale ^ 2) =
      centeredThetaKernel scale := by
  have hpowNine :
      (scale ^ 2) ^ (9 / 4 : ℝ) =
        scale ^ (9 / 2 : ℝ) := by
    rw [sq_rpow hscale]
    norm_num
  have hpowFive :
      (scale ^ 2) ^ (5 / 4 : ℝ) =
        scale ^ (5 / 2 : ℝ) := by
    rw [sq_rpow hscale]
    norm_num
  have hshift :
      scale ^ (9 / 2 : ℝ) * scale⁻¹ ^ 2 =
        scale ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast scale⁻¹ 2,
      Real.inv_rpow hscale.le,
      ← Real.rpow_neg hscale.le,
      ← Real.rpow_add hscale]
    congr 1
    norm_num
  rw [centeredThetaKernel_eq_heatMoments hscale.ne']
  unfold centeredThetaInvariantCurrent centeredFullThetaSecond
    centeredFullThetaDeriv
  rw [hpowNine, hpowFive]
  calc
    scale ^ (9 / 2 : ℝ) *
          (2 * Real.pi ^ 2 * centeredHeatMoment 4 (scale ^ 2)) +
        (3 / 2 : ℝ) * scale ^ (5 / 2 : ℝ) *
          (-2 * Real.pi * centeredHeatMoment 2 (scale ^ 2)) =
      2 * Real.pi ^ 2 * scale ^ (9 / 2 : ℝ) *
          centeredHeatMoment 4 (scale ^ 2) -
        3 * Real.pi *
          (scale ^ (9 / 2 : ℝ) * scale⁻¹ ^ 2) *
          centeredHeatMoment 2 (scale ^ 2) := by
      rw [hshift]
      ring
    _ = Real.pi * scale ^ (9 / 2 : ℝ) *
        (2 * Real.pi * centeredHeatMoment 4 (scale ^ 2) -
          3 * scale⁻¹ ^ 2 * centeredHeatMoment 2 (scale ^ 2)) := by
      ring

/-- The published differentiated-theta kernel is reciprocal-scale invariant.
This theorem is derived from the primitive Gaussian Poisson law through two
checked differentiations. -/
theorem centeredThetaKernel_reciprocal
    {scale : ℝ} (hscale : 0 < scale) :
    centeredThetaKernel scale = centeredThetaKernel (1 / scale) := by
  have hsquare : 0 < scale ^ 2 := sq_pos_of_pos hscale
  have hinv : 0 < 1 / scale := one_div_pos.mpr hscale
  have hsqinv :
      1 / scale ^ 2 = (1 / scale) ^ 2 := by
    field_simp [hscale.ne']
  calc
    centeredThetaKernel scale =
        centeredThetaInvariantCurrent (scale ^ 2) :=
      (centeredThetaInvariantCurrent_sq_eq_kernel hscale).symm
    _ = centeredThetaInvariantCurrent (1 / scale ^ 2) :=
      centeredThetaInvariantCurrent_reciprocal hsquare
    _ = centeredThetaInvariantCurrent ((1 / scale) ^ 2) := by
      rw [hsqinv]
    _ = centeredThetaKernel (1 / scale) :=
      centeredThetaInvariantCurrent_sq_eq_kernel hinv

/-- In logarithmic scale, reciprocal-scale invariance is ordinary evenness.
This is the exact local-to-global symmetry used to fold the negative scale
tail onto the positive scale tail. -/
theorem centeredThetaLogKernel_neg (x : ℝ) :
    centeredThetaLogKernel (-x) = centeredThetaLogKernel x := by
  unfold centeredThetaLogKernel
  rw [Real.exp_neg]
  simpa only [one_div] using
    (centeredThetaKernel_reciprocal
      (Real.exp_pos x)).symm

/-- Complex powers of positive exponential scales reduce to the ordinary
logarithmic exponential.  This is the elementary identity behind the
change of variables `t = exp x`. -/
theorem ofReal_exp_cpow (x : ℝ) (z : ℂ) :
    ((Real.exp x : ℝ) : ℂ) ^ z =
      Complex.exp ((x : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero x))]
  have hlog :
      Complex.log (((Real.exp x : ℝ) : ℂ)) = (x : ℂ) := by
    rw [← Complex.ofReal_log (Real.exp_pos x).le,
      Real.log_exp]
  rw [hlog]

/-- The bilateral logarithmic transform is the ordinary Mellin transform of
the concrete theta kernel at exponent `i alpha`.  This identity is valid as
an equality of Mathlib's totalized integrals and does not assume RH or an
analytic-continuation law. -/
theorem centeredThetaMellinTransform_eq_mellinKernel
    (alpha : ℂ) :
    centeredThetaMellinTransform alpha =
      mellin (fun scale : ℝ => (centeredThetaKernel scale : ℂ))
        (Complex.I * alpha) := by
  unfold centeredThetaMellinTransform centeredThetaLogKernel mellin
  simp only [smul_eq_mul]
  rw [← integral_comp_exp_univ
    (fun scale : ℝ =>
      (scale : ℂ) ^ (Complex.I * alpha - 1) *
        (centeredThetaKernel scale : ℂ))]
  apply integral_congr_ae
  filter_upwards with x
  rw [ofReal_exp_cpow]
  rw [Complex.ofReal_exp]
  have hexp :
      Complex.exp (x : ℂ) *
          Complex.exp ((x : ℂ) * (Complex.I * alpha - 1)) =
        Complex.exp (Complex.I * alpha * x) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [← mul_assoc, hexp]
  ring

/-- Complex heat-moment presentation of the differentiated theta kernel.
The two powers `9/2` and `5/2` are exactly the Jacobian-shifted fourth and
second moment channels. -/
def centeredKernelHeatCurrent (scale : ℝ) : ℂ :=
  ((2 * Real.pi ^ 2 : ℝ) : ℂ) *
      (scale : ℂ) ^ ((9 / 2 : ℝ) : ℂ) *
      (centeredHeatMoment 4 (scale ^ 2) : ℂ) -
    ((3 * Real.pi : ℝ) : ℂ) *
      (scale : ℂ) ^ ((5 / 2 : ℝ) : ℂ) *
      (centeredHeatMoment 2 (scale ^ 2) : ℂ)

/-- On the positive scale ray the concrete theta kernel and its complex
heat-current presentation coincide pointwise. -/
theorem ofReal_centeredThetaKernel_eq_heatCurrent
    {scale : ℝ} (hscale : 0 < scale) :
    (centeredThetaKernel scale : ℂ) =
      centeredKernelHeatCurrent scale := by
  rw [centeredThetaKernel_eq_heatMoments hscale.ne']
  have hpow :
      scale ^ (9 / 2 : ℝ) * scale⁻¹ ^ 2 =
        scale ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast scale⁻¹ 2,
      Real.inv_rpow hscale.le,
      ← Real.rpow_neg hscale.le,
      ← Real.rpow_add hscale]
    congr 1
    norm_num
  have hpowC :
      (scale : ℂ) ^ ((9 / 2 : ℝ) : ℂ) *
          (scale : ℂ)⁻¹ ^ 2 =
        (scale : ℂ) ^ ((5 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow hscale.le,
      ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, hpow,
      Complex.ofReal_cpow hscale.le]
  push_cast
  rw [Complex.ofReal_cpow hscale.le]
  calc
    (Real.pi : ℂ) *
          (scale : ℂ) ^ ((9 / 2 : ℝ) : ℂ) *
          (2 * (Real.pi : ℂ) *
              (centeredHeatMoment 4 (scale ^ 2) : ℂ) -
            3 * (scale : ℂ)⁻¹ ^ 2 *
              (centeredHeatMoment 2 (scale ^ 2) : ℂ)) =
        2 * (Real.pi : ℂ) ^ 2 *
              (scale : ℂ) ^ ((9 / 2 : ℝ) : ℂ) *
              (centeredHeatMoment 4 (scale ^ 2) : ℂ) -
          3 * (Real.pi : ℂ) *
              ((scale : ℂ) ^ ((9 / 2 : ℝ) : ℂ) *
                (scale : ℂ)⁻¹ ^ 2) *
              (centeredHeatMoment 2 (scale ^ 2) : ℂ) := by ring
    _ = 2 * (Real.pi : ℂ) ^ 2 *
              (scale : ℂ) ^ ((9 / 2 : ℝ) : ℂ) *
              (centeredHeatMoment 4 (scale ^ 2) : ℂ) -
          3 * (Real.pi : ℂ) *
              (scale : ℂ) ^ ((5 / 2 : ℝ) : ℂ) *
              (centeredHeatMoment 2 (scale ^ 2) : ℂ) := by
      rw [hpowC]
    _ = centeredKernelHeatCurrent scale := by
      unfold centeredKernelHeatCurrent
      norm_num

/-- The fourth-moment scale channel is Mellin-convergent at the original
logarithmic spectral exponent. -/
theorem mellinConvergent_fourthScaleChannel
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    MellinConvergent
      (fun scale : ℝ =>
        (scale : ℂ) ^ ((9 / 2 : ℝ) : ℂ) *
          (centeredHeatMoment 4 (scale ^ 2) : ℂ))
      (Complex.I * alpha) := by
  change MellinConvergent
    (fun scale : ℝ =>
      (scale : ℂ) ^ ((9 / 2 : ℝ) : ℂ) •
        (centeredHeatMoment 4 (scale ^ 2) : ℂ))
    (Complex.I * alpha)
  rw [MellinConvergent.cpow_smul]
  have hbase : MellinConvergent
      (fun y : ℝ => (centeredHeatMoment 4 y : ℂ))
      ((Complex.I * alpha + ((9 / 2 : ℝ) : ℂ)) / 2) := by
    convert mellinConvergent_fourthMoment hs using 1
    unfold centeredS
    norm_num
    ring
  have hcomp :=
    (MellinConvergent.comp_rpow
      (f := fun y : ℝ => (centeredHeatMoment 4 y : ℂ))
      (s := Complex.I * alpha + ((9 / 2 : ℝ) : ℂ))
      (a := 2) (by norm_num)).2 hbase
  simpa only [Real.rpow_two] using hcomp

/-- The second-moment scale channel is Mellin-convergent at the original
logarithmic spectral exponent. -/
theorem mellinConvergent_secondScaleChannel
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    MellinConvergent
      (fun scale : ℝ =>
        (scale : ℂ) ^ ((5 / 2 : ℝ) : ℂ) *
          (centeredHeatMoment 2 (scale ^ 2) : ℂ))
      (Complex.I * alpha) := by
  change MellinConvergent
    (fun scale : ℝ =>
      (scale : ℂ) ^ ((5 / 2 : ℝ) : ℂ) •
        (centeredHeatMoment 2 (scale ^ 2) : ℂ))
    (Complex.I * alpha)
  rw [MellinConvergent.cpow_smul]
  have hbase : MellinConvergent
      (fun y : ℝ => (centeredHeatMoment 2 y : ℂ))
      ((Complex.I * alpha + ((5 / 2 : ℝ) : ℂ)) / 2) := by
    convert mellinConvergent_secondMoment hs using 1
    unfold centeredS
    norm_num
    ring
  have hcomp :=
    (MellinConvergent.comp_rpow
      (f := fun y : ℝ => (centeredHeatMoment 2 y : ℂ))
      (s := Complex.I * alpha + ((5 / 2 : ℝ) : ℂ))
      (a := 2) (by norm_num)).2 hbase
  simpa only [Real.rpow_two] using hcomp

/-- The complete heat-current presentation is integrable in the Euler
half-plane. -/
theorem mellinConvergent_centeredKernelHeatCurrent
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    MellinConvergent centeredKernelHeatCurrent
      (Complex.I * alpha) := by
  have hfour :=
    (mellinConvergent_fourthScaleChannel hs).const_smul
      (((2 * Real.pi ^ 2 : ℝ) : ℂ))
  have htwo :=
    (mellinConvergent_secondScaleChannel hs).const_smul
      (((3 * Real.pi : ℝ) : ℂ))
  exact (hfour.sub htwo).congr_fun
    (fun scale _ => by
      simp only [Pi.sub_apply, smul_eq_mul]
      unfold centeredKernelHeatCurrent
      ring)
    measurableSet_Ioi

/-- Every real Mellin weight strictly to the right of the centered boundary
is integrable for the concrete differentiated-theta kernel.  The spectral
parameter used here is only a bookkeeping device for the already-proved
Gaussian moment estimate. -/
theorem mellinConvergent_centeredThetaKernel_real
    {q : ℝ} (hq : (1 / 2 : ℝ) < q) :
    MellinConvergent
      (fun scale : ℝ => (centeredThetaKernel scale : ℂ))
      (q : ℂ) := by
  let alpha : ℂ := -Complex.I * (q : ℂ)
  have hs : 1 < (centeredS alpha).re := by
    dsimp [alpha, centeredS]
    norm_num
    linarith
  have hheat :=
    mellinConvergent_centeredKernelHeatCurrent
      (alpha := alpha) hs
  have hexponent : Complex.I * alpha = (q : ℂ) := by
    calc
      Complex.I * alpha =
          -(Complex.I * Complex.I) * (q : ℂ) := by
        dsimp [alpha]
        ring
      _ = (q : ℂ) := by
        rw [Complex.I_mul_I]
        ring
  rw [hexponent] at hheat
  refine IntegrableOn.congr_fun hheat ?_ measurableSet_Ioi
  intro scale hscale
  simp only [smul_eq_mul]
  rw [ofReal_centeredThetaKernel_eq_heatCurrent hscale]

/-- After `scale = exp x`, every positive exponential weight is integrable
on the positive logarithmic half-line.  This is the quantitative tail bound
needed for both arbitrary complex parameters and differentiation under the
bilateral integral. -/
theorem integrableOn_exp_mul_centeredThetaLogKernel_Ioi
    {q : ℝ} (hq : (1 / 2 : ℝ) < q) :
    IntegrableOn
      (fun x : ℝ =>
        Complex.exp ((q : ℂ) * x) *
          (centeredThetaLogKernel x : ℂ))
      (Ioi 0) := by
  let g : ℝ → ℂ := fun scale =>
    (scale : ℂ) ^ ((q : ℂ) - 1) *
      (centeredThetaKernel scale : ℂ)
  have hmellin : IntegrableOn g (Ioi 0) := by
    simpa only [MellinConvergent, smul_eq_mul, g] using
      (mellinConvergent_centeredThetaKernel_real hq)
  have hlarge : IntegrableOn g (Ioi 1) :=
    hmellin.mono_set (Ioi_subset_Ioi (by norm_num))
  have hlog :
      IntegrableOn
        (fun x : ℝ => Real.exp x • g (Real.exp x))
        (Ioi 0) := by
    exact
      (integrableOn_comp_exp_Ioi g 0).2
        (by simpa using hlarge)
  refine IntegrableOn.congr_fun hlog ?_ measurableSet_Ioi
  intro x hx
  dsimp [g]
  change
    ((Real.exp x : ℝ) : ℂ) *
          (((Real.exp x : ℝ) : ℂ) ^ ((q : ℂ) - 1) *
            (centeredThetaKernel (Real.exp x) : ℂ)) =
      Complex.exp ((q : ℂ) * x) *
        (centeredThetaKernel (Real.exp x) : ℂ)
  rw [ofReal_exp_cpow]
  rw [Complex.ofReal_exp]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  ring

/-- The centered Mellin density is integrable on the positive logarithmic
half-line for every complex spectral parameter.  The proof factors it
through a strictly stronger real exponential weight. -/
theorem integrableOn_centeredThetaMellinDensity_Ioi
    (alpha : ℂ) :
    IntegrableOn
      (fun x : ℝ =>
        (centeredThetaLogKernel x : ℂ) *
          Complex.exp (Complex.I * alpha * x))
      (Ioi 0) := by
  let q : ℝ := |alpha.im| + 1
  have hq : (1 / 2 : ℝ) < q := by
    dsimp [q]
    linarith [abs_nonneg alpha.im]
  let reference : ℝ → ℂ := fun x =>
    Complex.exp ((q : ℂ) * x) *
      (centeredThetaLogKernel x : ℂ)
  let factor : ℝ → ℂ := fun x =>
    Complex.exp ((Complex.I * alpha - (q : ℂ)) * x)
  have href : IntegrableOn reference (Ioi 0) := by
    simpa only [reference] using
      (integrableOn_exp_mul_centeredThetaLogKernel_Ioi hq)
  have hfactorMeas :
      AEStronglyMeasurable factor
        (volume.restrict (Ioi 0)) := by
    apply Continuous.aestronglyMeasurable
    dsimp [factor]
    fun_prop
  have hfactorBound :
      ∀ᵐ x ∂(volume.restrict (Ioi 0)), ‖factor x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp [factor]
    rw [Complex.norm_exp, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hre :
        (((Complex.I * alpha - (q : ℂ)) * (x : ℂ)).re) =
          (-alpha.im - q) * x := by
      norm_num [Complex.mul_re]
    rw [hre]
    apply mul_nonpos_of_nonpos_of_nonneg
    · change -alpha.im - (|alpha.im| + 1) ≤ 0
      linarith [neg_le_abs alpha.im]
    · exact le_of_lt hx
  have hproduct :
      IntegrableOn
        (fun x => factor x * reference x)
        (Ioi 0) :=
    href.bdd_mul hfactorMeas hfactorBound
  refine IntegrableOn.congr_fun hproduct ?_ measurableSet_Ioi
  intro x hx
  dsimp [factor, reference]
  calc
    Complex.exp ((Complex.I * alpha - (q : ℂ)) * x) *
          (Complex.exp ((q : ℂ) * x) *
            (centeredThetaLogKernel x : ℂ)) =
        (Complex.exp ((Complex.I * alpha - (q : ℂ)) * x) *
          Complex.exp ((q : ℂ) * x)) *
            (centeredThetaLogKernel x : ℂ) := by ring
    _ = Complex.exp
          (((Complex.I * alpha - (q : ℂ)) * x) +
            ((q : ℂ) * x)) *
          (centeredThetaLogKernel x : ℂ) := by
        rw [Complex.exp_add]
    _ = (centeredThetaLogKernel x : ℂ) *
          Complex.exp (Complex.I * alpha * x) := by
        rw [show
          (Complex.I * alpha - (q : ℂ)) * (x : ℂ) +
              (q : ℂ) * x =
            Complex.I * alpha * x by ring]
        ring

/-- Reciprocal Hat scale symmetry transports positive-tail integrability to
the negative logarithmic half-line. -/
theorem integrableOn_centeredThetaMellinDensity_Iic
    (alpha : ℂ) :
    IntegrableOn
      (fun x : ℝ =>
        (centeredThetaLogKernel x : ℂ) *
          Complex.exp (Complex.I * alpha * x))
      (Iic 0) := by
  let density : ℂ → ℝ → ℂ := fun z x =>
    (centeredThetaLogKernel x : ℂ) *
      Complex.exp (Complex.I * z * x)
  have hpositive : IntegrableOn (density (-alpha)) (Ioi 0) := by
    simpa only [density] using
      (integrableOn_centeredThetaMellinDensity_Ioi (-alpha))
  have hreflected :
      IntegrableOn (fun x : ℝ => density alpha (-x)) (Ioi 0) := by
    refine IntegrableOn.congr_fun hpositive ?_ measurableSet_Ioi
    intro x hx
    dsimp [density]
    rw [centeredThetaLogKernel_neg]
    congr 2
    push_cast
    ring
  have hiio : IntegrableOn (density alpha) (Iio 0) := by
    rw [←
      (Measure.measurePreserving_neg (volume : Measure ℝ))
        |>.integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding]
    simpa only [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
      using hreflected
  have hiic : IntegrableOn (density alpha) (Iic 0) :=
    (integrableOn_Iic_iff_integrableOn_Iio).2 hiio
  simpa only [density] using hiic

/-- The concrete bilateral centered-theta density is a genuine Bochner
integrand for every complex spectral parameter. -/
theorem integrable_centeredThetaMellinDensity
    (alpha : ℂ) :
    Integrable
      (fun x : ℝ =>
        (centeredThetaLogKernel x : ℂ) *
          Complex.exp (Complex.I * alpha * x)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    integrableOn_union]
  exact ⟨
    integrableOn_centeredThetaMellinDensity_Iic alpha,
    integrableOn_centeredThetaMellinDensity_Ioi alpha⟩

/-- Consequently the published bilateral transform is never Mathlib's
default value for a nonintegrable integral. -/
theorem centeredThetaMellinTransform_integrable
    (alpha : ℂ) :
    Integrable
      (fun x : ℝ =>
        (centeredThetaLogKernel x : ℂ) *
          Complex.exp (Complex.I * alpha * x)) :=
  integrable_centeredThetaMellinDensity alpha

/-! ## Entire dependence on the centered spectral parameter -/

/-- The concrete bilateral density, named for the differentiation proof. -/
def centeredThetaMellinDensity
    (alpha : ℂ) (x : ℝ) : ℂ :=
  (centeredThetaLogKernel x : ℂ) *
    Complex.exp (Complex.I * alpha * x)

/-- Its exact derivative with respect to the complex spectral parameter. -/
def centeredThetaMellinDensityDeriv
    (alpha : ℂ) (x : ℝ) : ℂ :=
  (Complex.I * (x : ℂ)) *
    centeredThetaMellinDensity alpha x

/-- Pointwise complex differentiation of the bilateral density. -/
theorem hasDerivAt_centeredThetaMellinDensity
    (alpha : ℂ) (x : ℝ) :
    HasDerivAt
      (fun z => centeredThetaMellinDensity z x)
      (centeredThetaMellinDensityDeriv alpha x)
      alpha := by
  have hinner :
      HasDerivAt
        (fun z : ℂ => Complex.I * z * (x : ℂ))
        (Complex.I * (x : ℂ)) alpha := by
    simpa using
      (((hasDerivAt_id alpha).const_mul Complex.I).mul_const
        (x : ℂ))
  have hexp :=
    (Complex.hasDerivAt_exp
      (Complex.I * alpha * (x : ℂ))).comp alpha hinner
  have hproduct :=
    hexp.const_mul (centeredThetaLogKernel x : ℂ)
  change HasDerivAt
    (fun z : ℂ =>
      (centeredThetaLogKernel x : ℂ) *
        Complex.exp (Complex.I * z * (x : ℂ)))
    ((Complex.I * (x : ℂ)) *
      ((centeredThetaLogKernel x : ℂ) *
        Complex.exp (Complex.I * alpha * (x : ℂ))))
    alpha
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
    hproduct

/-- Exact norm of one bilateral density. -/
theorem norm_centeredThetaMellinDensity
    (alpha : ℂ) (x : ℝ) :
    ‖centeredThetaMellinDensity alpha x‖ =
      |centeredThetaLogKernel x| *
        Real.exp (-alpha.im * x) := by
  unfold centeredThetaMellinDensity
  rw [norm_mul, norm_real, Complex.norm_exp]
  congr 2
  norm_num [Complex.mul_re]

/-- Exact norm of the parameter derivative. -/
theorem norm_centeredThetaMellinDensityDeriv
    (alpha : ℂ) (x : ℝ) :
    ‖centeredThetaMellinDensityDeriv alpha x‖ =
      |centeredThetaLogKernel x| *
        Real.exp (-alpha.im * x) * |x| := by
  unfold centeredThetaMellinDensityDeriv
  rw [norm_mul, norm_mul, Complex.norm_I,
    one_mul, norm_real,
    norm_centeredThetaMellinDensity]
  simp only [Real.norm_eq_abs]
  ring

/-- A deliberately generous exponential rate controlling a unit complex
parameter ball. -/
def centeredThetaLocalMajorExponent (center : ℂ) : ℝ :=
  |center.im| + 2

/-- Sum of the two pure-imaginary endpoint densities.  This is integrable
and dominates all first parameter derivatives in the unit ball. -/
def centeredThetaLocalDerivativeMajorant
    (center : ℂ) (x : ℝ) : ℝ :=
  ‖centeredThetaMellinDensity
      (-Complex.I *
        (centeredThetaLocalMajorExponent center : ℂ)) x‖ +
    ‖centeredThetaMellinDensity
      (Complex.I *
        (centeredThetaLocalMajorExponent center : ℂ)) x‖

/-- The explicit two-tail majorant is globally integrable. -/
theorem integrable_centeredThetaLocalDerivativeMajorant
    (center : ℂ) :
    Integrable (centeredThetaLocalDerivativeMajorant center) := by
  have hminus : Integrable
      (centeredThetaMellinDensity
        (-Complex.I *
          (centeredThetaLocalMajorExponent center : ℂ))) := by
    change Integrable
      (fun x : ℝ =>
        (centeredThetaLogKernel x : ℂ) *
          Complex.exp
            (Complex.I *
              (-Complex.I *
                (centeredThetaLocalMajorExponent center : ℂ)) * x))
    exact integrable_centeredThetaMellinDensity
      (-Complex.I *
        (centeredThetaLocalMajorExponent center : ℂ))
  have hplus : Integrable
      (centeredThetaMellinDensity
        (Complex.I *
          (centeredThetaLocalMajorExponent center : ℂ))) := by
    change Integrable
      (fun x : ℝ =>
        (centeredThetaLogKernel x : ℂ) *
          Complex.exp
            (Complex.I *
              (Complex.I *
                (centeredThetaLocalMajorExponent center : ℂ)) * x))
    exact integrable_centeredThetaMellinDensity
      (Complex.I *
        (centeredThetaLocalMajorExponent center : ℂ))
  exact hminus.norm.add hplus.norm

/-- Imaginary parts are uniformly controlled on a unit complex ball. -/
theorem imaginaryPart_bounds_of_mem_unitBall
    {center alpha : ℂ}
    (halpha : alpha ∈ Metric.ball center 1) :
    alpha.im ≤ |center.im| + 1 ∧
      -alpha.im ≤ |center.im| + 1 := by
  have hdist : ‖alpha - center‖ < 1 := by
    simpa [dist_eq_norm] using halpha
  have him : |alpha.im - center.im| < 1 :=
    lt_of_le_of_lt
      (by
        simpa only [Complex.sub_im] using
          (Complex.abs_im_le_norm (alpha - center)))
      hdist
  constructor
  · calc
      alpha.im ≤ center.im + |alpha.im - center.im| := by
        linarith [le_abs_self (alpha.im - center.im)]
      _ ≤ center.im + 1 := le_of_lt (by linarith)
      _ ≤ |center.im| + 1 := by
        linarith [le_abs_self center.im]
  · calc
      -alpha.im ≤ -center.im + |alpha.im - center.im| := by
        linarith [neg_le_abs (alpha.im - center.im)]
      _ ≤ -center.im + 1 := le_of_lt (by linarith)
      _ ≤ |center.im| + 1 := by
        linarith [neg_le_abs center.im]

/-- The negative imaginary endpoint supplies the growing positive-scale
weight. -/
theorem norm_centeredThetaMellinDensity_neg_I
    (q x : ℝ) :
    ‖centeredThetaMellinDensity
        (-Complex.I * (q : ℂ)) x‖ =
      |centeredThetaLogKernel x| * Real.exp (q * x) := by
  rw [norm_centeredThetaMellinDensity]
  congr 2
  norm_num [Complex.mul_im]

/-- The positive imaginary endpoint supplies the growing negative-scale
weight. -/
theorem norm_centeredThetaMellinDensity_I
    (q x : ℝ) :
    ‖centeredThetaMellinDensity
        (Complex.I * (q : ℂ)) x‖ =
      |centeredThetaLogKernel x| * Real.exp (-q * x) := by
  rw [norm_centeredThetaMellinDensity]
  congr 2
  norm_num [Complex.mul_im]

/-- Uniform derivative domination on a unit complex parameter ball. -/
theorem norm_centeredThetaMellinDensityDeriv_le
    {center alpha : ℂ} {x : ℝ}
    (halpha : alpha ∈ Metric.ball center 1) :
    ‖centeredThetaMellinDensityDeriv alpha x‖ ≤
      centeredThetaLocalDerivativeMajorant center x := by
  let q : ℝ := centeredThetaLocalMajorExponent center
  have himUpper :=
    (imaginaryPart_bounds_of_mem_unitBall halpha).1
  have himLower :=
    (imaginaryPart_bounds_of_mem_unitBall halpha).2
  have hqUpper : 1 - alpha.im ≤ q := by
    dsimp [q, centeredThetaLocalMajorExponent]
    linarith
  have hqLower : -q ≤ -1 - alpha.im := by
    dsimp [q, centeredThetaLocalMajorExponent]
    linarith
  rw [norm_centeredThetaMellinDensityDeriv]
  unfold centeredThetaLocalDerivativeMajorant
  change
    |centeredThetaLogKernel x| * Real.exp (-alpha.im * x) * |x| ≤
      ‖centeredThetaMellinDensity (-Complex.I * (q : ℂ)) x‖ +
        ‖centeredThetaMellinDensity (Complex.I * (q : ℂ)) x‖
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx,
      norm_centeredThetaMellinDensity_neg_I,
      norm_centeredThetaMellinDensity_I]
    calc
      |centeredThetaLogKernel x| * Real.exp (-alpha.im * x) * x ≤
          |centeredThetaLogKernel x| *
            (Real.exp (-alpha.im * x) * Real.exp x) := by
        have hxexp : x ≤ Real.exp x := by
          linarith [Real.add_one_le_exp x]
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hxexp (Real.exp_pos _).le)
            (abs_nonneg (centeredThetaLogKernel x)))
      _ = |centeredThetaLogKernel x| *
          Real.exp ((1 - alpha.im) * x) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ ≤ |centeredThetaLogKernel x| * Real.exp (q * x) := by
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right hqUpper hx))
          (abs_nonneg _)
      _ ≤ |centeredThetaLogKernel x| * Real.exp (q * x) +
          |centeredThetaLogKernel x| * Real.exp (-q * x) :=
        le_add_of_nonneg_right
          (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  · have hxle : x ≤ 0 := le_of_not_ge hx
    rw [abs_of_nonpos hxle,
      norm_centeredThetaMellinDensity_neg_I,
      norm_centeredThetaMellinDensity_I]
    calc
      |centeredThetaLogKernel x| * Real.exp (-alpha.im * x) * (-x) ≤
          |centeredThetaLogKernel x| *
            (Real.exp (-alpha.im * x) * Real.exp (-x)) := by
        have hxexp : -x ≤ Real.exp (-x) := by
          linarith [Real.add_one_le_exp (-x)]
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hxexp (Real.exp_pos _).le)
            (abs_nonneg (centeredThetaLogKernel x)))
      _ = |centeredThetaLogKernel x| *
          Real.exp ((-1 - alpha.im) * x) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ ≤ |centeredThetaLogKernel x| * Real.exp (-q * x) := by
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_right hqLower hxle))
          (abs_nonneg _)
      _ ≤ |centeredThetaLogKernel x| * Real.exp (q * x) +
          |centeredThetaLogKernel x| * Real.exp (-q * x) :=
        le_add_of_nonneg_left
          (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

/-- The derivative density is strongly measurable. -/
theorem centeredThetaMellinDensityDeriv_aestronglyMeasurable
    (alpha : ℂ) :
    AEStronglyMeasurable
      (centeredThetaMellinDensityDeriv alpha) := by
  have hdensity : AEStronglyMeasurable
      (centeredThetaMellinDensity alpha) := by
    change AEStronglyMeasurable
      (fun x : ℝ =>
        (centeredThetaLogKernel x : ℂ) *
          Complex.exp (Complex.I * alpha * x))
    exact
      (integrable_centeredThetaMellinDensity alpha).aestronglyMeasurable
  have hlinear : AEStronglyMeasurable
      (fun x : ℝ => Complex.I * (x : ℂ)) := by
    apply Continuous.aestronglyMeasurable
    fun_prop
  change AEStronglyMeasurable
    (fun x : ℝ =>
      (Complex.I * (x : ℂ)) *
        centeredThetaMellinDensity alpha x)
  exact hlinear.mul hdensity

/-- Differentiation under the genuine bilateral Bochner integral. -/
theorem hasDerivAt_centeredThetaMellinTransform
    (center : ℂ) :
    HasDerivAt centeredThetaMellinTransform
      (∫ x : ℝ,
        centeredThetaMellinDensityDeriv center x)
      center := by
  have hFint : ∀ z : ℂ,
      Integrable (centeredThetaMellinDensity z) := by
    intro z
    change Integrable
      (fun x : ℝ =>
        (centeredThetaLogKernel x : ℂ) *
          Complex.exp (Complex.I * z * x))
    exact integrable_centeredThetaMellinDensity z
  have hresult :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℂ) (E := ℂ) (μ := volume)
      (F := fun z x => centeredThetaMellinDensity z x)
      (F' := fun z x => centeredThetaMellinDensityDeriv z x)
      (bound := centeredThetaLocalDerivativeMajorant center)
      (s := Metric.ball center 1)
      (Metric.ball_mem_nhds center zero_lt_one)
      (Filter.Eventually.of_forall fun z =>
        (hFint z).aestronglyMeasurable)
      (hFint center)
      (centeredThetaMellinDensityDeriv_aestronglyMeasurable center)
      (Filter.Eventually.of_forall fun x z hz =>
        norm_centeredThetaMellinDensityDeriv_le hz)
      (integrable_centeredThetaLocalDerivativeMajorant center)
      (Filter.Eventually.of_forall fun x z hz =>
        hasDerivAt_centeredThetaMellinDensity z x)
  unfold centeredThetaMellinTransform
  simpa only [centeredThetaMellinDensity] using hresult.2

/-- The concrete bilateral transform is entire as a function of the centered
complex parameter. -/
theorem differentiable_centeredThetaMellinTransform :
    Differentiable ℂ centeredThetaMellinTransform :=
  fun center =>
    (hasDerivAt_centeredThetaMellinTransform center).differentiableAt

/-- The explicit Xi-normalized transform is entire as well. -/
theorem differentiable_normalizedCenteredThetaMellinTransform :
    Differentiable ℂ normalizedCenteredThetaMellinTransform := by
  unfold normalizedCenteredThetaMellinTransform
  exact (differentiable_const (c := (2 : ℂ))).mul
    differentiable_centeredThetaMellinTransform

/-- Mellin evaluation of the fourth scale channel is the square-scale
fourth heat moment with its exact factor `1/2`. -/
theorem mellin_fourthScaleChannel_eq
    (alpha : ℂ) :
    mellin
        (fun scale : ℝ =>
          (scale : ℂ) ^ ((9 / 2 : ℝ) : ℂ) *
            (centeredHeatMoment 4 (scale ^ 2) : ℂ))
        (Complex.I * alpha) =
      (1 / 2 : ℂ) *
        mellin (fun y : ℝ => (centeredHeatMoment 4 y : ℂ))
          ((centeredS alpha + 4) / 2) := by
  change mellin
      (fun scale : ℝ =>
        (scale : ℂ) ^ ((9 / 2 : ℝ) : ℂ) •
          (centeredHeatMoment 4 (scale ^ 2) : ℂ))
      (Complex.I * alpha) = _
  rw [mellin_cpow_smul]
  have hcomp :=
    mellin_comp_rpow
      (fun y : ℝ => (centeredHeatMoment 4 y : ℂ))
      (Complex.I * alpha + ((9 / 2 : ℝ) : ℂ)) (2 : ℝ)
  calc
    mellin
        (fun scale : ℝ =>
          (centeredHeatMoment 4 (scale ^ 2) : ℂ))
        (Complex.I * alpha + ((9 / 2 : ℝ) : ℂ)) =
      (1 / 2 : ℂ) *
        mellin (fun y : ℝ => (centeredHeatMoment 4 y : ℂ))
          ((Complex.I * alpha + ((9 / 2 : ℝ) : ℂ)) / 2) := by
      norm_num [Real.rpow_two, smul_eq_mul] at hcomp ⊢
      exact hcomp
    _ = (1 / 2 : ℂ) *
        mellin (fun y : ℝ => (centeredHeatMoment 4 y : ℂ))
          ((centeredS alpha + 4) / 2) := by
      unfold centeredS
      congr 2
      norm_num
      ring

/-- Mellin evaluation of the second scale channel. -/
theorem mellin_secondScaleChannel_eq
    (alpha : ℂ) :
    mellin
        (fun scale : ℝ =>
          (scale : ℂ) ^ ((5 / 2 : ℝ) : ℂ) *
            (centeredHeatMoment 2 (scale ^ 2) : ℂ))
        (Complex.I * alpha) =
      (1 / 2 : ℂ) *
        mellin (fun y : ℝ => (centeredHeatMoment 2 y : ℂ))
          ((centeredS alpha + 2) / 2) := by
  change mellin
      (fun scale : ℝ =>
        (scale : ℂ) ^ ((5 / 2 : ℝ) : ℂ) •
          (centeredHeatMoment 2 (scale ^ 2) : ℂ))
      (Complex.I * alpha) = _
  rw [mellin_cpow_smul]
  have hcomp :=
    mellin_comp_rpow
      (fun y : ℝ => (centeredHeatMoment 2 y : ℂ))
      (Complex.I * alpha + ((5 / 2 : ℝ) : ℂ)) (2 : ℝ)
  calc
    mellin
        (fun scale : ℝ =>
          (centeredHeatMoment 2 (scale ^ 2) : ℂ))
        (Complex.I * alpha + ((5 / 2 : ℝ) : ℂ)) =
      (1 / 2 : ℂ) *
        mellin (fun y : ℝ => (centeredHeatMoment 2 y : ℂ))
          ((Complex.I * alpha + ((5 / 2 : ℝ) : ℂ)) / 2) := by
      norm_num [Real.rpow_two, smul_eq_mul] at hcomp ⊢
      exact hcomp
    _ = (1 / 2 : ℂ) *
        mellin (fun y : ℝ => (centeredHeatMoment 2 y : ℂ))
          ((centeredS alpha + 2) / 2) := by
      unfold centeredS
      congr 2
      norm_num
      ring

/-- The Mellin transform of the concrete heat-current presentation is the
square-scale channel already evaluated above. -/
theorem mellin_centeredKernelHeatCurrent_eq_squareScale
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    mellin centeredKernelHeatCurrent (Complex.I * alpha) =
      centeredSquareScaleMellin alpha := by
  let f4 : ℝ → ℂ := fun scale =>
    (scale : ℂ) ^ ((9 / 2 : ℝ) : ℂ) *
      (centeredHeatMoment 4 (scale ^ 2) : ℂ)
  let f2 : ℝ → ℂ := fun scale =>
    (scale : ℂ) ^ ((5 / 2 : ℝ) : ℂ) *
      (centeredHeatMoment 2 (scale ^ 2) : ℂ)
  let c4 : ℂ := ((2 * Real.pi ^ 2 : ℝ) : ℂ)
  let c2 : ℂ := ((3 * Real.pi : ℝ) : ℂ)
  have hfour : MellinConvergent f4 (Complex.I * alpha) := by
    exact mellinConvergent_fourthScaleChannel hs
  have htwo : MellinConvergent f2 (Complex.I * alpha) := by
    exact mellinConvergent_secondScaleChannel hs
  have hsplit :
      mellin centeredKernelHeatCurrent (Complex.I * alpha) =
        mellin (fun scale => c4 * f4 scale) (Complex.I * alpha) -
          mellin (fun scale => c2 * f2 scale) (Complex.I * alpha) := by
    unfold mellin
    have hfourC : MellinConvergent
        (fun t : ℝ => c4 * f4 t) (Complex.I * alpha) := by
      simpa only [smul_eq_mul] using hfour.const_smul c4
    have htwoC : MellinConvergent
        (fun t : ℝ => c2 * f2 t) (Complex.I * alpha) := by
      simpa only [smul_eq_mul] using htwo.const_smul c2
    rw [← MeasureTheory.integral_sub
      hfourC htwoC]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro scale _
    simp only [Pi.sub_apply, smul_eq_mul]
    dsimp [f4, f2, c4, c2, centeredKernelHeatCurrent]
    ring
  rw [hsplit]
  have hc4 :
      mellin (fun scale => c4 * f4 scale) (Complex.I * alpha) =
        c4 * mellin f4 (Complex.I * alpha) := by
    simpa only [smul_eq_mul] using
      (mellin_const_smul f4 (Complex.I * alpha) c4)
  have hc2 :
      mellin (fun scale => c2 * f2 scale) (Complex.I * alpha) =
        c2 * mellin f2 (Complex.I * alpha) := by
    simpa only [smul_eq_mul] using
      (mellin_const_smul f2 (Complex.I * alpha) c2)
  rw [hc4, hc2]
  dsimp [f4, f2, c4, c2, centeredSquareScaleMellin]
  rw [mellin_fourthScaleChannel_eq,
    mellin_secondScaleChannel_eq]
  norm_num
  ring

/-- The actual published bilateral theta transform—not merely its formal
coefficient series—equals the square-scale Mellin channel on `Re(s) > 1`. -/
theorem centeredThetaMellinTransform_eq_squareScale
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    centeredThetaMellinTransform alpha =
      centeredSquareScaleMellin alpha := by
  rw [centeredThetaMellinTransform_eq_mellinKernel]
  have hkernel :
      mellin (fun scale : ℝ => (centeredThetaKernel scale : ℂ))
          (Complex.I * alpha) =
        mellin centeredKernelHeatCurrent (Complex.I * alpha) := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro scale hscale
    simp only [smul_eq_mul]
    change
      (scale : ℂ) ^ (Complex.I * alpha - 1) *
          (centeredThetaKernel scale : ℂ) =
        (scale : ℂ) ^ (Complex.I * alpha - 1) *
          centeredKernelHeatCurrent scale
    rw [ofReal_centeredThetaKernel_eq_heatCurrent hscale]
  rw [hkernel, mellin_centeredKernelHeatCurrent_eq_squareScale hs]

/-- The normalized concrete bilateral transform equals the completed Xi
function throughout the ordinary Euler half-plane. -/
theorem normalizedCenteredThetaMellinTransform_eq_centeredXiEEP_of_one_lt_re
    {alpha : ℂ}
    (hs : 1 < (centeredS alpha).re) :
    EEPRH.HatHull.AnalyticEEP.NativeHedenmalmThetaGaugeCandidate.normalizedCenteredThetaMellinTransform alpha =
      centeredXiEEP alpha := by
  unfold EEPRH.HatHull.AnalyticEEP.NativeHedenmalmThetaGaugeCandidate.normalizedCenteredThetaMellinTransform
    centeredXiEEP
  rw [centeredThetaMellinTransform_eq_squareScale hs,
    centeredSquareScaleMellin_eq_halfPlaneValue hs]
  rw [← tsum_centeredModeMellinValue hs]
  exact two_mul_tsum_centeredModeMellinValue_eq_eepXi hs

/-- The centered completed Xi function is entire in its centered parameter. -/
theorem differentiable_centeredXiEEP :
    Differentiable ℂ centeredXiEEP := by
  have hinner : Differentiable ℂ
      (fun alpha : ℂ =>
        (1 / 2 : ℂ) + Complex.I * alpha) := by
    fun_prop
  unfold centeredXiEEP
  exact EEPRH.Hat.differentiable_eepXi.fun_comp hinner

/-- Global centered theta--Xi transform identity.  The proof combines:

* primitive Gaussian Poisson reciprocity;
* two checked differentiations producing the reciprocal kernel;
* genuine bilateral convergence at every complex parameter;
* differentiation under the integral;
* exact Euler-half-plane evaluation; and
* analytic uniqueness on the connected complex plane.

No zero-location, passivity, admission, or Riemann-hypothesis premise occurs
in this derivation. -/
theorem normalizedCenteredThetaMellinTransform_eq_centeredXiEEP :
    normalizedCenteredThetaMellinTransform = centeredXiEEP := by
  let center : ℂ := -Complex.I * (2 : ℂ)
  have hcenter : 1 < (centeredS center).re := by
    dsimp [center, centeredS]
    norm_num [Complex.mul_re]
  have hcontinuous : Continuous
      (fun alpha : ℂ => (centeredS alpha).re) := by
    unfold centeredS
    fun_prop
  have hhalf :
      {alpha : ℂ | 1 < (centeredS alpha).re} ∈ nhds center :=
    (isOpen_lt continuous_const hcontinuous).mem_nhds hcenter
  have heventually :
      normalizedCenteredThetaMellinTransform =ᶠ[nhds center]
        centeredXiEEP := by
    filter_upwards [hhalf] with alpha halpha
    exact
      normalizedCenteredThetaMellinTransform_eq_centeredXiEEP_of_one_lt_re
        halpha
  have htheta :=
    differentiable_normalizedCenteredThetaMellinTransform
  have hxi := differentiable_centeredXiEEP
  rw [← analyticOnNhd_univ_iff_differentiable] at htheta hxi
  exact htheta.eq_of_eventuallyEq hxi heventually

/-- Pointwise form of the global transform identity. -/
theorem normalizedCenteredThetaMellinTransform_eq_centeredXiEEP_apply
    (alpha : ℂ) :
    normalizedCenteredThetaMellinTransform alpha =
      centeredXiEEP alpha :=
  congrFun
    normalizedCenteredThetaMellinTransform_eq_centeredXiEEP
    alpha

end

end NativeCenteredThetaXiNormalization
end AnalyticEEP
end HatHull
end EEPRH
