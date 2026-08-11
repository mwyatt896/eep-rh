import EEPRH.AnalyticEEP.NativePoissonThetaBridge

/-!
# Nonperiodic native infinite Poisson renormalization

The finite cyclic Fourier model cannot be embedded into the injective
integral Hat marker orbit by identifying cyclic wraparound with hierarchy
shift.  This module replaces that ruled-out construction with a genuinely
nonperiodic positive-time family directly on the marked `ℤ` orbit.

For a real logarithmic center `c`, the coefficient at hierarchy scale `n` is

`exp (-(n - c)²)`.

These coefficients are positive and absolutely summable on `ℤ`.  Their
Hilbert-valued series therefore converges.  The resulting family has:

* strong Hilbert-space continuity in `c`;
* exact hierarchy-shift covariance `c ↦ c - 1`;
* exact scale reflection `c ↦ -c`; and
* a central self-dual kernel.

Writing `c = log_η(t)`, where `η` is the positive Hat inflation root, turns
these into a continuous positive-time family:

* `t ↦ t / η` is native inflation/scale shift; and
* `t ↦ 1 / t` is exact scale reflection.

No finite periodic wrap, complex carrier, Gamma, zeta, Xi, RH statement, or
infinite theta functional equation is imported or assumed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeInfinitePoissonRenormalization

open scoped BigOperators Classical lp
open Filter
open NativeFiniteFourierScaleKernel
open NativePoissonThetaBridge

noncomputable section

/-! ## Gaussian localization on the injective integral hierarchy orbit -/

/-- Positive Gaussian weight centered at a real hierarchy scale. -/
def infiniteGaussianWeight
    (center : ℝ)
    (scale : ℤ) :
    ℝ :=
  Real.exp
    (-(((scale : ℝ) - center) ^ 2))

/-- A broader Gaussian used as a local uniform convergence majorant. -/
def broadGaussianWeight
    (center : ℝ)
    (scale : ℤ) :
    ℝ :=
  Real.exp
    (-(((scale : ℝ) - center) ^ 2 / 2))

theorem infiniteGaussianWeight_pos
    (center : ℝ)
    (scale : ℤ) :
    0 < infiniteGaussianWeight center scale :=
  Real.exp_pos _

theorem infiniteGaussianWeight_nonneg
    (center : ℝ)
    (scale : ℤ) :
    0 ≤ infiniteGaussianWeight center scale :=
  (infiniteGaussianWeight_pos center scale).le

/--
The positive half of every translated Gaussian is summable.

The proof is elementary: beyond an explicit Archimedean cutoff the Gaussian
is bounded by `exp (-n)`, hence by a convergent geometric series.
-/
theorem summable_nat_infiniteGaussianWeight
    (center : ℝ) :
    Summable
      (fun scale : ℕ =>
        Real.exp
          (-(((scale : ℝ) - center) ^ 2))) := by
  have hratio :
      ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),
      Real.exp_lt_one_iff]
    norm_num
  have hgeometric :
      Summable
        (fun scale : ℕ =>
          Real.exp (-1) ^ scale) :=
    summable_geometric_of_norm_lt_one hratio
  apply hgeometric.of_norm_bounded_eventually_nat
  obtain ⟨cutoff, hcutoff⟩ :=
    exists_nat_ge (2 * |center| + 4)
  filter_upwards
      [eventually_atTop.2
        ⟨cutoff, fun scale hscale => hscale⟩]
      with scale hscale
  have hlarge :
      2 * |center| + 4 ≤ (scale : ℝ) :=
    hcutoff.trans
      (by exact_mod_cast hscale)
  have hcenter :
      center ≤ |center| :=
    le_abs_self center
  have hhalf_nonneg :
      0 ≤ (scale : ℝ) / 2 := by
    positivity
  have hhalf :
      (scale : ℝ) / 2 ≤
        (scale : ℝ) - center := by
    linarith
  have hfour :
      4 ≤ (scale : ℝ) := by
    linarith [abs_nonneg center]
  have hsquare :
      (scale : ℝ) ≤
        ((scale : ℝ) - center) ^ 2 := by
    have hhalfSquare :
        (scale : ℝ) ≤
          ((scale : ℝ) / 2) ^ 2 := by
      nlinarith
    have hdiff_nonneg :
        0 ≤ (scale : ℝ) - center :=
      hhalf_nonneg.trans hhalf
    have hsquare_mono :=
      (sq_le_sq₀ hhalf_nonneg
        hdiff_nonneg).2 hhalf
    exact hhalfSquare.trans hsquare_mono
  rw [Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),
    ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- The translated Gaussian is summable on the full integral scale orbit. -/
theorem summable_infiniteGaussianWeight
    (center : ℝ) :
    Summable
      (infiniteGaussianWeight center) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa [infiniteGaussianWeight] using
      summable_nat_infiniteGaussianWeight center
  · refine
      (summable_nat_infiniteGaussianWeight
        (-center)).congr ?_
    intro scale
    simp only [infiniteGaussianWeight,
      Int.cast_neg, Int.cast_natCast]
    congr 1
    ring

/-- The broader local-majorant Gaussian is summable on the positive half. -/
theorem summable_nat_broadGaussianWeight
    (center : ℝ) :
    Summable
      (fun scale : ℕ =>
        Real.exp
          (-(((scale : ℝ) - center) ^ 2 / 2))) := by
  have hratio :
      ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),
      Real.exp_lt_one_iff]
    norm_num
  have hgeometric :
      Summable
        (fun scale : ℕ =>
          Real.exp (-1) ^ scale) :=
    summable_geometric_of_norm_lt_one hratio
  apply hgeometric.of_norm_bounded_eventually_nat
  obtain ⟨cutoff, hcutoff⟩ :=
    exists_nat_ge (2 * |center| + 8)
  filter_upwards
      [eventually_atTop.2
        ⟨cutoff, fun scale hscale => hscale⟩]
      with scale hscale
  have hlarge :
      2 * |center| + 8 ≤ (scale : ℝ) :=
    hcutoff.trans
      (by exact_mod_cast hscale)
  have hcenter :
      center ≤ |center| :=
    le_abs_self center
  have hhalf_nonneg :
      0 ≤ (scale : ℝ) / 2 := by
    positivity
  have hhalf :
      (scale : ℝ) / 2 ≤
        (scale : ℝ) - center := by
    linarith
  have height :
      8 ≤ (scale : ℝ) := by
    linarith [abs_nonneg center]
  have hsquare :
      (scale : ℝ) ≤
        ((scale : ℝ) - center) ^ 2 / 2 := by
    have hhalfSquare :
        (scale : ℝ) * 2 ≤
          ((scale : ℝ) / 2) ^ 2 := by
      nlinarith
    have hdiff_nonneg :
        0 ≤ (scale : ℝ) - center :=
      hhalf_nonneg.trans hhalf
    have hsquare_mono :=
      (sq_le_sq₀ hhalf_nonneg
        hdiff_nonneg).2 hhalf
    nlinarith
  rw [Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),
    ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- The broader Gaussian is summable on the full integral scale orbit. -/
theorem summable_broadGaussianWeight
    (center : ℝ) :
    Summable
      (broadGaussianWeight center) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa [broadGaussianWeight] using
      summable_nat_broadGaussianWeight center
  · refine
      (summable_nat_broadGaussianWeight
        (-center)).congr ?_
    intro scale
    simp only [broadGaussianWeight,
      Int.cast_neg, Int.cast_natCast]
    congr 1
    ring

/-! ## The convergent nonperiodic Hilbert family -/

/-- One Gaussian-weighted marked hierarchy basis vector. -/
def infinitePoissonTerm
    (center : ℝ)
    (scale : ℤ) :
    TwoSidedScaleHilbert :=
  infiniteGaussianWeight center scale •
    markedScaleBasis scale

/-- The Hilbert-valued Gaussian orbit series is absolutely summable. -/
theorem summable_infinitePoissonTerm
    (center : ℝ) :
    Summable (infinitePoissonTerm center) := by
  apply Summable.of_norm
  have hbound :=
    (summable_infiniteGaussianWeight center).mul_right
      ‖selfDualKernelCoefficient‖
  simpa [infinitePoissonTerm,
    infiniteGaussianWeight, norm_smul,
    norm_markedScaleBasis, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] using hbound

/--
The infinite native Poisson kernel centered at a real hierarchy scale.

This is a genuine vector in the existing two-sided Hat Hilbert space.
-/
def infinitePoissonAtCenter
    (center : ℝ) :
    TwoSidedScaleHilbert :=
  ∑' scale : ℤ,
    infinitePoissonTerm center scale

/-- The real-center Hilbert family is strongly continuous. -/
theorem continuous_infinitePoissonAtCenter :
    Continuous infinitePoissonAtCenter := by
  rw [continuous_iff_continuousAt]
  intro center
  unfold infinitePoissonAtCenter
  have hcontinuous :
      ContinuousOn
        (fun movingCenter : ℝ =>
          ∑' scale : ℤ,
            infinitePoissonTerm
              movingCenter scale)
        (Set.Icc (center - 1) (center + 1)) := by
    apply continuousOn_tsum
    · intro scale
      exact
        (by
          unfold infinitePoissonTerm
            infiniteGaussianWeight
          fun_prop :
          Continuous
            (fun movingCenter : ℝ =>
              infinitePoissonTerm
                movingCenter scale)).continuousOn
    · exact
        (summable_broadGaussianWeight center).mul_left
          (Real.exp 1) |>.mul_right
            ‖selfDualKernelCoefficient‖
    · intro scale movingCenter hmoving
      simp only [infinitePoissonTerm,
        infiniteGaussianWeight,
        broadGaussianWeight]
      rw [norm_smul, norm_markedScaleBasis,
        Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hdistance :
          |movingCenter - center| ≤ 1 := by
        rw [abs_le]
        constructor <;>
          linarith [hmoving.1, hmoving.2]
      have hdistanceSquare :
          (movingCenter - center) ^ 2 ≤
            (1 : ℝ) ^ 2 :=
        (sq_le_sq).2
          (by simpa using hdistance)
      have hquadratic :
          (((scale : ℝ) - center) ^ 2 / 2 - 1) ≤
            ((scale : ℝ) - movingCenter) ^ 2 := by
        nlinarith
          [sq_nonneg
            (((scale : ℝ) - center) -
              2 * (movingCenter - center))]
      have hexp :
          Real.exp
              (-(((scale : ℝ) -
                movingCenter) ^ 2)) ≤
            Real.exp 1 *
              Real.exp
                (-(((scale : ℝ) -
                  center) ^ 2 / 2)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      exact
        mul_le_mul_of_nonneg_right
          hexp (norm_nonneg _)
  apply hcontinuous.continuousAt
  apply Filter.mem_of_superset
    (Metric.ball_mem_nhds center
      (by norm_num : (0 : ℝ) < 1))
  intro movingCenter hmoving
  rw [Metric.mem_ball, Real.dist_eq] at hmoving
  constructor <;>
    linarith
      [le_abs_self (movingCenter - center),
       neg_abs_le (movingCenter - center)]

/-! ## Exact shift and reflection at real center -/

/-- Translating both the marker and center preserves the Gaussian weight. -/
theorem infiniteGaussianWeight_shift
    (center : ℝ)
    (scale : ℤ) :
    infiniteGaussianWeight center (scale + 1) =
      infiniteGaussianWeight (center - 1) scale := by
  unfold infiniteGaussianWeight
  congr 2
  push_cast
  ring

/-- Native inflation translates the real center by one scale exactly. -/
theorem scaleShift_infinitePoissonAtCenter
    (center : ℝ) :
    scaleShiftCLM
        (infinitePoissonAtCenter center) =
      infinitePoissonAtCenter (center - 1) := by
  rw [infinitePoissonAtCenter]
  rw [scaleShiftCLM.map_tsum
    (summable_infinitePoissonTerm center)]
  calc
    (∑' scale : ℤ,
        scaleShiftCLM
          (infinitePoissonTerm center scale)) =
      ∑' scale : ℤ,
        scaleShiftCLM
          (infinitePoissonTerm
            center (scale + 1)) := by
      symm
      exact
        (Equiv.addRight (1 : ℤ)).tsum_eq
          (fun scale : ℤ =>
            scaleShiftCLM
              (infinitePoissonTerm
                center scale))
    _ =
      ∑' scale : ℤ,
        infinitePoissonTerm
          (center - 1) scale := by
      apply tsum_congr
      intro scale
      unfold infinitePoissonTerm
      rw [map_smul, scaleShiftCLM_apply,
        unitaryScaleShift_markedScaleBasis]
      rw [show scale + 1 - 1 = scale by ring,
        infiniteGaussianWeight_shift]
    _ =
      infinitePoissonAtCenter
        (center - 1) :=
      rfl

/-- Reverse the orientation of the Gaussian marker orbit. -/
def reflectedInfinitePoissonAtCenter
    (center : ℝ) :
    TwoSidedScaleHilbert :=
  ∑' scale : ℤ,
    infiniteGaussianWeight center scale •
      markedScaleBasis (-scale)

/-- The reflected Gaussian marker series is absolutely summable. -/
theorem summable_reflectedInfinitePoissonTerm
    (center : ℝ) :
    Summable
      (fun scale : ℤ =>
        infiniteGaussianWeight center scale •
          markedScaleBasis (-scale)) := by
  apply Summable.of_norm
  have hbound :=
    (summable_infiniteGaussianWeight center).mul_right
      ‖selfDualKernelCoefficient‖
  simpa [infiniteGaussianWeight,
    norm_smul, norm_markedScaleBasis,
    Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] using hbound

/-- Exact scale reflection reverses the real hierarchy center. -/
theorem reflectedInfinitePoissonAtCenter_eq
    (center : ℝ) :
    reflectedInfinitePoissonAtCenter center =
      infinitePoissonAtCenter (-center) := by
  unfold reflectedInfinitePoissonAtCenter
    infinitePoissonAtCenter
  rw [←
    (Equiv.neg ℤ).tsum_eq
      (infinitePoissonTerm (-center))]
  apply tsum_congr
  intro scale
  change
    infiniteGaussianWeight center scale •
        markedScaleBasis (-scale) =
      infiniteGaussianWeight (-center) (-scale) •
        markedScaleBasis (-scale)
  congr 1
  unfold infiniteGaussianWeight
  congr 2
  push_cast
  ring

/-- The real-center-zero infinite kernel is exactly self-dual. -/
theorem infinitePoissonAtCenter_zero_reflection :
    reflectedInfinitePoissonAtCenter 0 =
      infinitePoissonAtCenter 0 := by
  simpa using
    reflectedInfinitePoissonAtCenter_eq 0

/-! ## Positive-time logarithmic renormalization -/

/-- Positive real time as an intrinsic domain. -/
abbrev PositiveTime :=
  {time : ℝ // 0 < time}

/-- Native logarithmic scale coordinate, using the Hat inflation root. -/
def logarithmicScaleCenter
    (time : PositiveTime) :
    ℝ :=
  Real.log time.1 / Real.log etaReal

/-- The positive Hat inflation root is strictly larger than one. -/
theorem one_lt_etaReal :
    (1 : ℝ) < etaReal := by
  rw [etaReal]
  have hsqrt :
      0 < Real.sqrt 5 := by
    positivity
  linarith

/-- Reciprocal positive time. -/
def reciprocalTime
    (time : PositiveTime) :
    PositiveTime :=
  ⟨time.1⁻¹, inv_pos.mpr time.2⟩

/-- One native Hat deflation in positive-time coordinates. -/
def deflatedTime
    (time : PositiveTime) :
    PositiveTime :=
  ⟨time.1 / etaReal,
    div_pos time.2 etaReal_pos⟩

/-- The logarithmic center is continuous on positive time. -/
theorem continuous_logarithmicScaleCenter :
    Continuous logarithmicScaleCenter := by
  unfold logarithmicScaleCenter
  fun_prop

/-- Reciprocal time reverses the logarithmic hierarchy center. -/
theorem logarithmicScaleCenter_reciprocal
    (time : PositiveTime) :
    logarithmicScaleCenter
        (reciprocalTime time) =
      -logarithmicScaleCenter time := by
  unfold logarithmicScaleCenter reciprocalTime
  rw [Real.log_inv]
  ring

/-- Native deflation translates logarithmic center by `-1`. -/
theorem logarithmicScaleCenter_deflated
    (time : PositiveTime) :
    logarithmicScaleCenter (deflatedTime time) =
      logarithmicScaleCenter time - 1 := by
  have htime_ne :
      time.1 ≠ 0 :=
    ne_of_gt time.2
  have heta_ne :
      etaReal ≠ 0 :=
    ne_of_gt etaReal_pos
  have hlog_eta_ne :
      Real.log etaReal ≠ 0 :=
    ne_of_gt
      (Real.log_pos one_lt_etaReal)
  unfold logarithmicScaleCenter deflatedTime
  rw [Real.log_div htime_ne heta_ne]
  field_simp

/-- The genuinely nonperiodic positive-time infinite native kernel. -/
def nativeInfinitePoissonKernel
    (time : PositiveTime) :
    TwoSidedScaleHilbert :=
  infinitePoissonAtCenter
    (logarithmicScaleCenter time)

/-- The positive-time infinite family is strongly Hilbert-space continuous. -/
theorem continuous_nativeInfinitePoissonKernel :
    Continuous nativeInfinitePoissonKernel :=
  continuous_infinitePoissonAtCenter.comp
    continuous_logarithmicScaleCenter

/-- Native hierarchy shift is exactly division by the Hat inflation root. -/
theorem scaleShift_nativeInfinitePoissonKernel
    (time : PositiveTime) :
    scaleShiftCLM
        (nativeInfinitePoissonKernel time) =
      nativeInfinitePoissonKernel
        (deflatedTime time) := by
  unfold nativeInfinitePoissonKernel
  rw [scaleShift_infinitePoissonAtCenter,
    logarithmicScaleCenter_deflated]

/-- Exact reciprocal-time scale reflection on the infinite family. -/
theorem reflectedNativeInfinitePoissonKernel_eq
    (time : PositiveTime) :
    reflectedInfinitePoissonAtCenter
        (logarithmicScaleCenter time) =
      nativeInfinitePoissonKernel
        (reciprocalTime time) := by
  unfold nativeInfinitePoissonKernel
  rw [reflectedInfinitePoissonAtCenter_eq,
    logarithmicScaleCenter_reciprocal]

/-- The positive-time unit. -/
def unitTime : PositiveTime :=
  ⟨1, by norm_num⟩

@[simp]
theorem logarithmicScaleCenter_unit :
    logarithmicScaleCenter unitTime = 0 := by
  simp [logarithmicScaleCenter, unitTime]

/-- The time-one kernel is the central real-center kernel. -/
theorem nativeInfinitePoissonKernel_unit :
    nativeInfinitePoissonKernel unitTime =
      infinitePoissonAtCenter 0 := by
  simp [nativeInfinitePoissonKernel]

/-- Central self-duality of the positive-time infinite family. -/
theorem nativeInfinitePoissonKernel_unit_reflection :
    reflectedInfinitePoissonAtCenter 0 =
      nativeInfinitePoissonKernel unitTime := by
  rw [nativeInfinitePoissonKernel_unit]
  exact infinitePoissonAtCenter_zero_reflection

/-! ## Exact connection to—and separation from—the finite Fourier family -/

/--
At their common positive-time center `1`, the finite and infinite
constructions are both exactly self-dual.

The equality recorded here is the finite component; the preceding theorem is
the independent infinite component.
-/
theorem finite_center_is_nativeScaleKernel
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    finitePoissonThetaKernel hcycle 1 =
      nativeScaleKernel hcycle :=
  finitePoissonThetaKernel_one hcycle

/--
There is no direct full-period cyclic-wrap connection to the injective
infinite marker orbit.

Thus the two families agree structurally—positive time, central self-duality,
and reciprocal reflection—but they are not identified by a periodic
embedding.  Any stronger finite-to-infinite theorem must construct
nonperiodic refinement/renormalization maps and prove convergence through
them.
-/
theorem no_direct_finite_wrap_to_infinite_orbit
    {cycle : ℕ}
    (hcycle : 0 < cycle) :
    (TwoSidedHierarchy.shift^[cycle])
          (markedScaleHierarchy 0) ≠
      markedScaleHierarchy 0 :=
  markedScaleHierarchy_no_positive_period
    0 hcycle

/-!
## Exact boundary

The nonperiodic infinite positive-time family, absolute convergence, strong
continuity, shift covariance, reciprocal reflection, and central
self-duality are all proved.

The finite Fourier and infinite hierarchy families now share the same
reciprocal-time and central-self-duality pattern, but no Fourier operator on
the full infinite hierarchy Hilbert space has been constructed.  Nor is
there yet a nonperiodic sequence of finite refinement maps whose finite
normalized Fourier transforms converge strongly to such an operator.  The
direct periodic identification is ruled out by theorem, not left ambiguous.
-/

end

end NativeInfinitePoissonRenormalization
end AnalyticEEP
end HatHull
end EEPRH
