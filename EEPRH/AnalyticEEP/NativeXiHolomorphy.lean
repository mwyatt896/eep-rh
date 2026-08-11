import EEPRH.AnalyticEEP.NativePhaseRCLike
import EEPRH.AnalyticEEP.NativeCompletedXiEEP
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Native holomorphy of the completed EEP theta channel

This file puts the paired large-time Mellin channel in the Euclidean native
phase field constructed in `NativePhaseHolomorphy`.  Its parameter is a
single native scalar `s`, rather than two unrelated real coordinates.

For fixed scale `a > 1`, the density is a sum of two native exponentials,

`θ₀(πa) exp((s/2 - 1) log a)`

and

`θ₀(πa) exp(((1-s)/2 - 1) log a)`.

Thus the integrand is entire in `s`.  We also give an explicit integrable
majorant on every unit parameter ball and use differentiation under the
Bochner integral to prove that the paired integral is holomorphic over the
native Euclidean phase field.  The resulting pole-free completed function is
therefore holomorphic as well.

Finally, the Euclidean values are transported exactly to the pre-existing
`PhaseScalar` definitions `pairedMellinIntegral` and `nativeXiEEP`.

No value is defined in Mathlib's complex-number type, and no classical zeta,
Gamma, Xi, zero, or Riemann-hypothesis API is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiHolomorphy

open scoped Topology QuadraticAlgebra
open Filter MeasureTheory Set
open NativeSpectralEulerHalfPlane
open NativeRenormalizedEulerThetaBridge
open NativeSplitMellinContinuation
open NativeCompletedXiEEP
open NativePhaseHolomorphy
open NativePhaseRationalReservoir

noncomputable section

/-! ## The intrinsic Euclidean-phase density -/

/-- The nonconstant arithmetic theta factor at normalized scale `a`. -/
def euclideanThetaFactor (scale : ℝ) : EuclideanPhase :=
  euclideanOfReal
    (renormalizedArithmeticTheta (Real.pi * scale))

/--
The direct normalized Mellin density, now expressed as an entire function of
one native phase parameter.
-/
def euclideanNormalizedThetaDensity
    (s : EuclideanPhase)
    (scale : ℝ) :
    EuclideanPhase :=
  euclideanThetaFactor scale *
    nativeEuclideanExp
      ((s / 2 - 1) *
        euclideanOfReal (Real.log scale))

/--
The direct plus critically reflected large-time density.
-/
def euclideanPairedLargeTimeDensity
    (s : EuclideanPhase)
    (scale : ℝ) :
    EuclideanPhase :=
  euclideanNormalizedThetaDensity s scale +
    euclideanNormalizedThetaDensity (1 - s) scale

/-- Each direct density is entire in the native phase parameter. -/
theorem analyticAt_euclideanNormalizedThetaDensity
    (scale : ℝ)
    (s : EuclideanPhase) :
    AnalyticAt EuclideanPhase
      (fun z =>
        euclideanNormalizedThetaDensity z scale) s := by
  unfold euclideanNormalizedThetaDensity
  apply AnalyticAt.mul
  · exact analyticAt_const
  · apply (analyticAt_nativeEuclideanExp _).comp
    fun_prop

/-- The paired density is entire in the native phase parameter. -/
theorem analyticAt_euclideanPairedLargeTimeDensity
    (scale : ℝ)
    (s : EuclideanPhase) :
    AnalyticAt EuclideanPhase
      (fun z =>
        euclideanPairedLargeTimeDensity z scale) s := by
  unfold euclideanPairedLargeTimeDensity
  exact
    (analyticAt_euclideanNormalizedThetaDensity scale s).add
      ((analyticAt_euclideanNormalizedThetaDensity scale (1 - s)).comp
        (by fun_prop))

/-- Every fixed-scale paired density is native holomorphic everywhere. -/
theorem differentiable_euclideanPairedLargeTimeDensity
    (scale : ℝ) :
    Differentiable EuclideanPhase
      (fun s =>
        euclideanPairedLargeTimeDensity s scale) :=
  fun s =>
    (analyticAt_euclideanPairedLargeTimeDensity scale s).differentiableAt

/-! ## Exact derivative and norm formulas -/

/-- Division by the real scalar two is coordinatewise. -/
@[simp]
theorem euclidean_div_two
    (s : EuclideanPhase) :
    s / 2 =
      euclideanMk
        (euclideanRe s / 2)
        (euclideanIm s / 2) := by
  rw [eq_euclideanMk_coordinates s]
  apply euclideanToPhase.injective
  change
    phaseMk (euclideanRe s) (euclideanIm s) / 2 =
      phaseMk
        (euclideanRe s / 2)
        (euclideanIm s / 2)
  rw [show (2 : PhaseScalar) = phaseMk 2 0 by
    simpa using (map_natCast realToPhaseHom 2).symm]
  rw [phaseScalar_div_eq, nativePhaseInverse_mk,
    phaseMk_mul]
  congr 1 <;> ring

/-- The native exponential has the exact Euclidean norm `exp(re s)`. -/
theorem norm_nativeEuclideanExp
    (s : EuclideanPhase) :
    ‖nativeEuclideanExp s‖ =
      Real.exp (euclideanRe s) := by
  rw [eq_euclideanMk_coordinates s,
    nativeEuclideanExp_coordinates,
    euclideanNorm_eq]
  simp only [euclideanRe_mk, euclideanIm_mk]
  rw [show
      (Real.exp (euclideanRe s) *
            Real.cos (euclideanIm s)) ^ 2 +
          (Real.exp (euclideanRe s) *
            Real.sin (euclideanIm s)) ^ 2 =
        (Real.exp (euclideanRe s)) ^ 2 *
          (Real.cos (euclideanIm s) ^ 2 +
            Real.sin (euclideanIm s) ^ 2) by
    ring]
  rw [Real.cos_sq_add_sin_sq, mul_one,
    Real.sqrt_sq_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- A coordinate is bounded by the Euclidean native norm. -/
theorem abs_euclideanRe_le_norm
    (s : EuclideanPhase) :
    |euclideanRe s| ≤ ‖s‖ := by
  rw [euclideanNorm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (euclideanIm s)]

@[simp]
theorem euclideanMk_sub
    (a b c d : ℝ) :
    euclideanMk a b - euclideanMk c d =
      euclideanMk (a - c) (b - d) := by
  rw [sub_eq_add_neg, euclideanMk_neg,
    euclideanMk_add]
  congr 1 <;> ring

/-- Norm of the real native insertion. -/
theorem norm_euclideanOfReal
    (value : ℝ) :
    ‖euclideanOfReal value‖ = |value| := by
  unfold euclideanOfReal
  rw [euclideanNorm_eq]
  change Real.sqrt (value ^ 2 + 0 ^ 2) = |value|
  simpa using (Real.sqrt_sq_eq_abs value)

/-- The direct density has an exact positive-real norm on positive scales. -/
theorem norm_euclideanNormalizedThetaDensity
    {scale : ℝ}
    (hscale : 0 < scale)
    (s : EuclideanPhase) :
    ‖euclideanNormalizedThetaDensity s scale‖ =
      renormalizedArithmeticTheta (Real.pi * scale) *
        scale ^ (euclideanRe s / 2 - 1) := by
  rw [eq_euclideanMk_coordinates s]
  unfold euclideanNormalizedThetaDensity
    euclideanThetaFactor
  rw [norm_mul, norm_euclideanOfReal,
    euclidean_div_two, ← euclideanMk_one,
    euclideanMk_sub]
  unfold euclideanOfReal
  rw [euclideanMk_mul, norm_nativeEuclideanExp]
  simp only [euclideanRe_mk, euclideanIm_mk,
    zero_mul, mul_zero, sub_zero, add_zero]
  rw [abs_of_pos
      (renormalizedArithmeticTheta_pos
        (mul_pos Real.pi_pos hscale))]
  rw [Real.rpow_def_of_pos hscale]
  congr 1
  ring

/-- Derivative of the direct normalized density with respect to native `s`. -/
def euclideanNormalizedThetaDensityDeriv
    (s : EuclideanPhase)
    (scale : ℝ) :
    EuclideanPhase :=
  euclideanOfReal (Real.log scale / 2) *
    euclideanNormalizedThetaDensity s scale

/-- Exact native derivative of the direct density. -/
theorem hasDerivAt_euclideanNormalizedThetaDensity
    (scale : ℝ)
    (s : EuclideanPhase) :
    HasDerivAt
      (fun z =>
        euclideanNormalizedThetaDensity z scale)
      (euclideanNormalizedThetaDensityDeriv s scale)
      s := by
  have hcoefficient :
      (1 / (2 : EuclideanPhase)) *
          euclideanOfReal (Real.log scale) =
        euclideanOfReal (Real.log scale / 2) := by
    rw [euclidean_div_two]
    simp only [euclideanRe_one, euclideanIm_one,
      zero_div, euclideanOfReal, euclideanMk_mul]
    congr 1 <;> ring
  have hinner :
      HasDerivAt
        (fun z : EuclideanPhase =>
          (z / 2 - 1) *
            euclideanOfReal (Real.log scale))
        (euclideanOfReal (Real.log scale / 2))
        s := by
    simpa only [id_eq, hcoefficient] using
      (((hasDerivAt_id s).div_const (2 : EuclideanPhase))
        |>.sub_const 1
        |>.mul_const
          (euclideanOfReal (Real.log scale)))
  have hexp :
      HasDerivAt
        (fun z : EuclideanPhase =>
          nativeEuclideanExp
            ((z / 2 - 1) *
              euclideanOfReal (Real.log scale)))
        (nativeEuclideanExp
            ((s / 2 - 1) *
              euclideanOfReal (Real.log scale)) *
          euclideanOfReal (Real.log scale / 2))
        s :=
    (hasDerivAt_exp
      (𝕂 := EuclideanPhase)
      (x :=
        (s / 2 - 1) *
          euclideanOfReal (Real.log scale))).comp
      s hinner
  have htotal :=
    hexp.const_mul (euclideanThetaFactor scale)
  have hderiv :
      euclideanThetaFactor scale *
          (nativeEuclideanExp
              ((s / 2 - 1) *
                euclideanOfReal (Real.log scale)) *
            euclideanOfReal (Real.log scale / 2)) =
        euclideanNormalizedThetaDensityDeriv
          s scale := by
    unfold euclideanNormalizedThetaDensityDeriv
      euclideanNormalizedThetaDensity
    ring
  exact htotal.congr_deriv hderiv

/-- Derivative of the paired density. -/
def euclideanPairedLargeTimeDensityDeriv
    (s : EuclideanPhase)
    (scale : ℝ) :
    EuclideanPhase :=
  euclideanNormalizedThetaDensityDeriv s scale -
    euclideanNormalizedThetaDensityDeriv (1 - s) scale

/-- Exact native derivative of the paired density. -/
theorem hasDerivAt_euclideanPairedLargeTimeDensity
    (scale : ℝ)
    (s : EuclideanPhase) :
    HasDerivAt
      (fun z =>
        euclideanPairedLargeTimeDensity z scale)
      (euclideanPairedLargeTimeDensityDeriv s scale)
      s := by
  unfold euclideanPairedLargeTimeDensity
    euclideanPairedLargeTimeDensityDeriv
  have hdirect :=
    hasDerivAt_euclideanNormalizedThetaDensity scale s
  have hreflected :=
    (hasDerivAt_euclideanNormalizedThetaDensity
      scale (1 - s)).comp s
      ((hasDerivAt_const s (1 : EuclideanPhase)).sub
        (hasDerivAt_id s))
  have hsum := hdirect.add hreflected
  have hderiv :
      euclideanNormalizedThetaDensityDeriv s scale +
          euclideanNormalizedThetaDensityDeriv
              (1 - s) scale * (0 - 1) =
        euclideanNormalizedThetaDensityDeriv s scale -
          euclideanNormalizedThetaDensityDeriv
            (1 - s) scale := by
    ring
  change
    @HasDerivAt EuclideanPhase _
      EuclideanPhase
      euclideanPhaseNormedAddCommGroup.toAddCommGroup
      NativePhaseRCLike.euclideanPhaseNormedSpaceSelf.toModule
      _ _
      ((fun z =>
        euclideanNormalizedThetaDensity z scale) +
        (fun z =>
          euclideanNormalizedThetaDensity (1 - z) scale))
      (euclideanNormalizedThetaDensityDeriv s scale -
        euclideanNormalizedThetaDensityDeriv
          (1 - s) scale)
      s
  simpa only [Function.comp_def] using
    hsum.congr_deriv hderiv

/-! ## Local integrable domination -/

@[simp]
theorem euclideanRe_neg
    (s : EuclideanPhase) :
    euclideanRe (-s) = -euclideanRe s := by
  rw [eq_euclideanMk_coordinates s,
    euclideanMk_neg]
  rfl

@[simp]
theorem euclideanRe_sub
    (left right : EuclideanPhase) :
    euclideanRe (left - right) =
      euclideanRe left - euclideanRe right := by
  rw [sub_eq_add_neg, euclideanRe_add,
    euclideanRe_neg]
  ring

/-- A deliberately generous exponent controlling a unit parameter ball. -/
def localMajorExponent
    (center : EuclideanPhase) :
    ℝ :=
  |euclideanRe center| + 4

/-- Real parameter whose normalized Mellin exponent is the major exponent. -/
def localMajorSigma
    (center : EuclideanPhase) :
    ℝ :=
  2 * (localMajorExponent center + 1)

theorem localMajorSigma_exponent
    (center : EuclideanPhase) :
    localMajorSigma center / 2 - 1 =
      localMajorExponent center := by
  unfold localMajorSigma
  ring

/--
Explicit real-valued majorant for all parameter derivatives in the native
unit ball around `center`.
-/
def localDerivativeMajorant
    (center : EuclideanPhase)
    (scale : ℝ) :
    ℝ :=
  2 *
    ‖normalizedThetaMellinDensity
      (localMajorSigma center) 0 scale‖

/-- The majorant is integrable after the self-dual point. -/
theorem localDerivativeMajorant_integrableOn
    (center : EuclideanPhase) :
    IntegrableOn
      (localDerivativeMajorant center)
      (Ioi 1) := by
  exact
    (normalizedThetaMellinDensity_integrableOn_large
      (localMajorSigma center) 0).norm.const_mul 2

/-- The real-parameter major density has its expected exact norm. -/
theorem norm_normalizedThetaMellinDensity_real
    {scale : ℝ}
    (hscale : 0 < scale)
    (σ : ℝ) :
    ‖normalizedThetaMellinDensity σ 0 scale‖ =
      renormalizedArithmeticTheta (Real.pi * scale) *
        scale ^ (σ / 2 - 1) := by
  unfold normalizedThetaMellinDensity
    NativeSpectralThetaMellinBridge.nativePhaseRotation
  simp only [zero_div, zero_mul, Real.cos_zero,
    Real.sin_zero, realToPhaseHom_apply]
  rw [phaseMk_mul]
  simp only [mul_one, mul_zero, sub_zero,
    zero_add]
  rw [phaseNorm_eq]
  simp only [phaseRe_mk, phaseIm_mk,
    abs_zero, add_zero]
  rw [abs_of_pos
      (mul_pos
        (Real.rpow_pos_of_pos hscale _)
        (renormalizedArithmeticTheta_pos
          (mul_pos Real.pi_pos hscale)))]
  ring

/-- Parameter real parts are uniformly bounded on the native unit ball. -/
theorem realPart_bounds_of_mem_unitBall
    {center s : EuclideanPhase}
    (hs : s ∈ Metric.ball center 1) :
    euclideanRe s ≤
        |euclideanRe center| + 1 ∧
      -euclideanRe s ≤
        |euclideanRe center| + 1 := by
  have hdist : ‖s - center‖ < 1 := by
    simpa [dist_eq_norm] using hs
  have hcoord :
      |euclideanRe s - euclideanRe center| < 1 :=
    lt_of_le_of_lt
      (by
        simpa [euclideanRe_sub] using
          (abs_euclideanRe_le_norm (s - center)))
      hdist
  constructor
  · calc
      euclideanRe s ≤
          euclideanRe center +
            |euclideanRe s -
              euclideanRe center| := by
        linarith [le_abs_self
          (euclideanRe s - euclideanRe center)]
      _ ≤ euclideanRe center + 1 := by
        exact le_of_lt (by linarith)
      _ ≤ |euclideanRe center| + 1 :=
        by
          simpa [add_comm] using
            (add_le_add_right
              (le_abs_self (euclideanRe center)) 1)
  · calc
      -euclideanRe s ≤
          -euclideanRe center +
            |euclideanRe s -
              euclideanRe center| := by
        linarith [neg_le_abs
          (euclideanRe s - euclideanRe center)]
      _ ≤ -euclideanRe center + 1 := by
        exact le_of_lt (by linarith)
      _ ≤ |euclideanRe center| + 1 :=
        by
          simpa [add_comm] using
            (add_le_add_right
              (neg_le_abs (euclideanRe center)) 1)

/-- One direct derivative is bounded by one half of the local majorant. -/
theorem norm_euclideanNormalizedThetaDensityDeriv_le
    {center s : EuclideanPhase}
    {scale : ℝ}
    (hs : s ∈ Metric.ball center 1)
    (hscale : 1 < scale) :
    ‖euclideanNormalizedThetaDensityDeriv s scale‖ ≤
      ‖normalizedThetaMellinDensity
        (localMajorSigma center) 0 scale‖ := by
  have hscalePos : 0 < scale :=
    lt_trans (by norm_num) hscale
  have hthetaPos :
      0 <
        renormalizedArithmeticTheta
          (Real.pi * scale) :=
    renormalizedArithmeticTheta_pos
      (mul_pos Real.pi_pos hscalePos)
  have hlogNonneg : 0 ≤ Real.log scale :=
    Real.log_nonneg (le_of_lt hscale)
  have hlogBound :
      Real.log scale / 2 ≤ scale := by
    have :=
      Real.log_le_sub_one_of_pos hscalePos
    linarith
  have hre :=
    (realPart_bounds_of_mem_unitBall hs).1
  have hexponent :
      euclideanRe s / 2 - 1 ≤
        localMajorExponent center - 1 := by
    unfold localMajorExponent
    linarith [abs_nonneg (euclideanRe center)]
  have hpower :
      scale ^ (euclideanRe s / 2 - 1) ≤
        scale ^ (localMajorExponent center - 1) :=
    Real.rpow_le_rpow_of_exponent_le
      (le_of_lt hscale) hexponent
  unfold euclideanNormalizedThetaDensityDeriv
  rw [norm_mul, norm_euclideanOfReal,
    abs_of_nonneg (div_nonneg hlogNonneg (by norm_num)),
    norm_euclideanNormalizedThetaDensity hscalePos,
    norm_normalizedThetaMellinDensity_real
      hscalePos,
    localMajorSigma_exponent]
  calc
    Real.log scale / 2 *
          (renormalizedArithmeticTheta
              (Real.pi * scale) *
            scale ^ (euclideanRe s / 2 - 1)) ≤
        scale *
          (renormalizedArithmeticTheta
              (Real.pi * scale) *
            scale ^ (localMajorExponent center - 1)) := by
      gcongr
    _ =
        renormalizedArithmeticTheta
            (Real.pi * scale) *
          scale ^ (localMajorExponent center) := by
      rw [show
          localMajorExponent center =
            1 + (localMajorExponent center - 1) by
        ring,
        Real.rpow_add hscalePos]
      simp
      ring

/-- The reflected derivative obeys the same majorant. -/
theorem norm_reflectedEuclideanNormalizedThetaDensityDeriv_le
    {center s : EuclideanPhase}
    {scale : ℝ}
    (hs : s ∈ Metric.ball center 1)
    (hscale : 1 < scale) :
    ‖euclideanNormalizedThetaDensityDeriv
        (1 - s) scale‖ ≤
      ‖normalizedThetaMellinDensity
        (localMajorSigma center) 0 scale‖ := by
  have hscalePos : 0 < scale :=
    lt_trans (by norm_num) hscale
  have hthetaPos :
      0 <
        renormalizedArithmeticTheta
          (Real.pi * scale) :=
    renormalizedArithmeticTheta_pos
      (mul_pos Real.pi_pos hscalePos)
  have hlogNonneg : 0 ≤ Real.log scale :=
    Real.log_nonneg (le_of_lt hscale)
  have hlogBound :
      Real.log scale / 2 ≤ scale := by
    have :=
      Real.log_le_sub_one_of_pos hscalePos
    linarith
  have hre :=
    (realPart_bounds_of_mem_unitBall hs).2
  have hreflectedRe :
      euclideanRe (1 - s) =
        1 - euclideanRe s := by
    rw [euclideanRe_sub, euclideanRe_one]
  have hexponent :
      euclideanRe (1 - s) / 2 - 1 ≤
        localMajorExponent center - 1 := by
    rw [hreflectedRe]
    unfold localMajorExponent
    linarith [abs_nonneg (euclideanRe center)]
  have hpower :
      scale ^
          (euclideanRe (1 - s) / 2 - 1) ≤
        scale ^ (localMajorExponent center - 1) :=
    Real.rpow_le_rpow_of_exponent_le
      (le_of_lt hscale) hexponent
  unfold euclideanNormalizedThetaDensityDeriv
  rw [norm_mul, norm_euclideanOfReal,
    abs_of_nonneg (div_nonneg hlogNonneg (by norm_num)),
    norm_euclideanNormalizedThetaDensity hscalePos,
    norm_normalizedThetaMellinDensity_real
      hscalePos,
    localMajorSigma_exponent]
  calc
    Real.log scale / 2 *
          (renormalizedArithmeticTheta
              (Real.pi * scale) *
            scale ^
              (euclideanRe (1 - s) / 2 - 1)) ≤
        scale *
          (renormalizedArithmeticTheta
              (Real.pi * scale) *
            scale ^ (localMajorExponent center - 1)) := by
      gcongr
    _ =
        renormalizedArithmeticTheta
            (Real.pi * scale) *
          scale ^ (localMajorExponent center) := by
      rw [show
          localMajorExponent center =
            1 + (localMajorExponent center - 1) by
        ring,
        Real.rpow_add hscalePos]
      simp
      ring

/-- Uniform derivative domination on the native unit parameter ball. -/
theorem norm_euclideanPairedLargeTimeDensityDeriv_le
    {center s : EuclideanPhase}
    {scale : ℝ}
    (hs : s ∈ Metric.ball center 1)
    (hscale : 1 < scale) :
    ‖euclideanPairedLargeTimeDensityDeriv s scale‖ ≤
      localDerivativeMajorant center scale := by
  unfold euclideanPairedLargeTimeDensityDeriv
    localDerivativeMajorant
  calc
    ‖euclideanNormalizedThetaDensityDeriv s scale -
        euclideanNormalizedThetaDensityDeriv
          (1 - s) scale‖ ≤
      ‖euclideanNormalizedThetaDensityDeriv s scale‖ +
        ‖euclideanNormalizedThetaDensityDeriv
          (1 - s) scale‖ :=
      norm_sub_le _ _
    _ ≤
      ‖normalizedThetaMellinDensity
          (localMajorSigma center) 0 scale‖ +
        ‖normalizedThetaMellinDensity
          (localMajorSigma center) 0 scale‖ := by
      gcongr
      · exact
          norm_euclideanNormalizedThetaDensityDeriv_le
            hs hscale
      · exact
          norm_reflectedEuclideanNormalizedThetaDensityDeriv_le
            hs hscale
    _ = 2 *
        ‖normalizedThetaMellinDensity
          (localMajorSigma center) 0 scale‖ := by
      ring

/-! ## Exact transport to the existing convergence carrier -/

theorem euclideanToPhase_normalizedThetaDensity
    {scale : ℝ}
    (hscale : 0 < scale)
    (σ τ : ℝ) :
    euclideanToPhase
        (euclideanNormalizedThetaDensity
          (euclideanMk σ τ) scale) =
      normalizedThetaMellinDensity σ τ scale := by
  unfold euclideanNormalizedThetaDensity
    euclideanThetaFactor normalizedThetaMellinDensity
  change
    euclideanToPhase
          (euclideanOfReal
            (renormalizedArithmeticTheta
              (Real.pi * scale))) *
        euclideanToPhase
          (nativeEuclideanExp
            ((euclideanMk σ τ / 2 - 1) *
              euclideanOfReal (Real.log scale))) =
      _
  rw [euclideanToPhase_exp]
  have hexponent :
      euclideanToPhase
          ((euclideanMk σ τ / 2 - 1) *
            euclideanOfReal (Real.log scale)) =
        phaseMk
          ((σ / 2 - 1) * Real.log scale)
          ((τ / 2) * Real.log scale) := by
    rw [euclidean_div_two, ← euclideanMk_one,
      euclideanMk_sub]
    unfold euclideanOfReal
    rw [euclideanMk_mul]
    simp only [euclideanToPhase_mk, euclideanRe_mk,
      euclideanIm_mk, zero_mul, mul_zero,
      sub_zero, add_zero]
    congr 1 <;> ring
  rw [hexponent, phaseExp_coordinates]
  rw [show
      (σ / 2 - 1) * Real.log scale =
        Real.log scale * (σ / 2 - 1) by ring]
  rw [← Real.rpow_def_of_pos hscale]
  rw [show
      euclideanToPhase
          (euclideanOfReal
            (renormalizedArithmeticTheta
              (Real.pi * scale))) =
        phaseMk
          (renormalizedArithmeticTheta
            (Real.pi * scale)) 0 by
      rfl]
  rw [phaseMk_mul]
  simp only [zero_mul, sub_zero, add_zero]
  change
    phaseMk
        (renormalizedArithmeticTheta
            (Real.pi * scale) *
          (scale ^ (σ / 2 - 1) *
            Real.cos (τ / 2 * Real.log scale)))
        (renormalizedArithmeticTheta
            (Real.pi * scale) *
          (scale ^ (σ / 2 - 1) *
            Real.sin (τ / 2 * Real.log scale))) =
      _
  unfold
    NativeSpectralThetaMellinBridge.nativePhaseRotation
  simp only [realToPhaseHom_apply, phaseMk_mul]
  congr 1 <;> ring

theorem euclideanToPhase_pairedLargeTimeDensity
    {scale : ℝ}
    (hscale : 0 < scale)
    (σ τ : ℝ) :
    euclideanToPhase
        (euclideanPairedLargeTimeDensity
          (euclideanMk σ τ) scale) =
      pairedLargeTimeDensity σ τ scale := by
  unfold euclideanPairedLargeTimeDensity
    pairedLargeTimeDensity
  change
    euclideanToPhase
          (euclideanNormalizedThetaDensity
            (euclideanMk σ τ) scale) +
        euclideanToPhase
          (euclideanNormalizedThetaDensity
            (1 - euclideanMk σ τ) scale) =
      _
  rw [
    euclideanToPhase_normalizedThetaDensity hscale]
  have hreflect :
      1 - euclideanMk σ τ =
        euclideanMk (reflectedSigma σ) (-τ) := by
    rw [← euclideanMk_one, euclideanMk_sub]
    simpa [reflectedSigma]
  rw [hreflect,
    euclideanToPhase_normalizedThetaDensity hscale]

/-! ## The Euclidean paired integral and exact value transport -/

/-- The paired Mellin integral valued in the native Euclidean phase field. -/
def euclideanPairedMellinIntegral
    (s : EuclideanPhase) :
    EuclideanPhase :=
  ∫ scale : ℝ in Ioi 1,
    euclideanPairedLargeTimeDensity s scale

/-- Each direct Euclidean density is integrable after the self-dual point. -/
theorem euclideanNormalizedThetaDensity_integrableOn
    (s : EuclideanPhase) :
    IntegrableOn
      (euclideanNormalizedThetaDensity s)
      (Ioi 1) := by
  rw [eq_euclideanMk_coordinates s]
  have hphase :
      IntegrableOn
        (normalizedThetaMellinDensity
          (euclideanRe s) (euclideanIm s))
        (Ioi 1) :=
    normalizedThetaMellinDensity_integrableOn_large
      (euclideanRe s) (euclideanIm s)
  have hmapped :=
    phaseToEuclideanCLM.integrable_comp hphase
  refine IntegrableOn.congr_fun hmapped ?_ measurableSet_Ioi
  intro scale hscale
  change
    phaseToEuclideanCLM
        (normalizedThetaMellinDensity
          (euclideanRe s) (euclideanIm s) scale) =
      euclideanNormalizedThetaDensity
        (euclideanMk (euclideanRe s) (euclideanIm s))
        scale
  apply euclideanToPhase.injective
  exact
    (euclideanToPhase_normalizedThetaDensity
      (lt_trans (by norm_num) hscale)
      (euclideanRe s) (euclideanIm s)).symm

/-- The Euclidean paired integrand is Bochner integrable for every `s`. -/
theorem euclideanPairedLargeTimeDensity_integrableOn
    (s : EuclideanPhase) :
    IntegrableOn
      (euclideanPairedLargeTimeDensity s)
      (Ioi 1) := by
  rw [eq_euclideanMk_coordinates s]
  have hphase :
      IntegrableOn
        (pairedLargeTimeDensity
          (euclideanRe s) (euclideanIm s))
        (Ioi 1) :=
    pairedLargeTimeDensity_integrableOn
      (euclideanRe s) (euclideanIm s)
  have hmapped :=
    phaseToEuclideanCLM.integrable_comp hphase
  refine IntegrableOn.congr_fun hmapped ?_ measurableSet_Ioi
  intro scale hscale
  change
    phaseToEuclideanCLM
        (pairedLargeTimeDensity
          (euclideanRe s) (euclideanIm s) scale) =
      euclideanPairedLargeTimeDensity
        (euclideanMk (euclideanRe s) (euclideanIm s))
        scale
  apply euclideanToPhase.injective
  change
    pairedLargeTimeDensity
        (euclideanRe s) (euclideanIm s) scale =
      euclideanToPhase
        (euclideanPairedLargeTimeDensity
          (euclideanMk (euclideanRe s) (euclideanIm s))
          scale)
  exact
    (euclideanToPhase_pairedLargeTimeDensity
      (lt_trans (by norm_num) hscale)
      (euclideanRe s) (euclideanIm s)).symm

/--
The Euclidean paired integral is exactly the old `PhaseScalar` integral
under the native coordinate homeomorphism.
-/
theorem euclideanToPhase_pairedMellinIntegral
    (σ τ : ℝ) :
    euclideanToPhase
        (euclideanPairedMellinIntegral
          (euclideanMk σ τ)) =
      pairedMellinIntegral σ τ := by
  unfold euclideanPairedMellinIntegral
    pairedMellinIntegral
  have hint :=
    euclideanPairedLargeTimeDensity_integrableOn
      (euclideanMk σ τ)
  change
    euclideanToPhaseCLM
        (∫ scale : ℝ in Ioi 1,
          euclideanPairedLargeTimeDensity
            (euclideanMk σ τ) scale) =
      _
  rw [← euclideanToPhaseCLM.integral_comp_comm hint]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro scale hscale
  exact
    euclideanToPhase_pairedLargeTimeDensity
      (lt_trans (by norm_num) hscale) σ τ

/-! ## Native holomorphy of the paired integral -/

/-- The paired derivative density is strongly measurable on the large-time
channel. -/
theorem euclideanPairedLargeTimeDensityDeriv_aestronglyMeasurable
    (s : EuclideanPhase) :
    AEStronglyMeasurable
      (euclideanPairedLargeTimeDensityDeriv s)
      (volume.restrict (Ioi 1)) := by
  have hlogReal :
      AEStronglyMeasurable
        (fun scale : ℝ =>
          Real.log scale / 2)
        (volume.restrict (Ioi 1)) :=
    (Real.measurable_log.div_const 2).aestronglyMeasurable
  have hlogPhase :
      AEStronglyMeasurable
        (fun scale : ℝ =>
          euclideanOfReal (Real.log scale / 2))
        (volume.restrict (Ioi 1)) := by
    change
      AEStronglyMeasurable
        (fun scale : ℝ =>
          euclideanRealCLM
            (Real.log scale / 2))
        (volume.restrict (Ioi 1))
    exact
      euclideanRealCLM.continuous
        |>.comp_aestronglyMeasurable hlogReal
  have hleft :
      AEStronglyMeasurable
        (euclideanNormalizedThetaDensityDeriv s)
        (volume.restrict (Ioi 1)) := by
    unfold euclideanNormalizedThetaDensityDeriv
    exact
      hlogPhase.mul
        ((euclideanNormalizedThetaDensity_integrableOn s)
          |>.aestronglyMeasurable)
  have hright :
      AEStronglyMeasurable
        (euclideanNormalizedThetaDensityDeriv
          (1 - s))
        (volume.restrict (Ioi 1)) := by
    unfold euclideanNormalizedThetaDensityDeriv
    exact
      hlogPhase.mul
        ((euclideanNormalizedThetaDensity_integrableOn
          (1 - s))
          |>.aestronglyMeasurable)
  unfold euclideanPairedLargeTimeDensityDeriv
  exact hleft.sub hright

/--
Differentiation under the native Bochner integral.  The derivative is the
integral of the exact paired derivative density.
-/
theorem hasDerivAt_euclideanPairedMellinIntegral
    (center : EuclideanPhase) :
    HasDerivAt euclideanPairedMellinIntegral
      (∫ scale : ℝ in Ioi 1,
        euclideanPairedLargeTimeDensityDeriv
          center scale)
      center := by
  have hresult :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := EuclideanPhase)
      (E := EuclideanPhase)
      (μ := volume.restrict (Ioi (1 : ℝ)))
      (F := fun s scale =>
        euclideanPairedLargeTimeDensity s scale)
      (F' := fun s scale =>
        euclideanPairedLargeTimeDensityDeriv s scale)
      (bound := localDerivativeMajorant center)
      (s := Metric.ball center 1)
      (Metric.ball_mem_nhds center zero_lt_one)
      (Filter.Eventually.of_forall fun s =>
        (euclideanPairedLargeTimeDensity_integrableOn s)
          |>.aestronglyMeasurable)
      (euclideanPairedLargeTimeDensity_integrableOn center)
      (euclideanPairedLargeTimeDensityDeriv_aestronglyMeasurable
        center)
      (by
        filter_upwards
          [ae_restrict_mem measurableSet_Ioi]
          with scale hscale
        intro s hs
        exact
          norm_euclideanPairedLargeTimeDensityDeriv_le
            hs hscale)
      (localDerivativeMajorant_integrableOn center)
      (Filter.Eventually.of_forall fun scale s _ =>
        hasDerivAt_euclideanPairedLargeTimeDensity
          scale s)
  exact hresult.2

/--
The paired Mellin integral is holomorphic over the native Euclidean phase
field, in the standard sense of native-field differentiability.
-/
theorem differentiable_euclideanPairedMellinIntegral :
    Differentiable EuclideanPhase
      euclideanPairedMellinIntegral :=
  fun center =>
    (hasDerivAt_euclideanPairedMellinIntegral center)
      |>.differentiableAt

/-! ## The pole-free native Xi and transport -/

def euclideanHalf : EuclideanPhase :=
  euclideanOfReal (1 / 2)

def euclideanQuarter : EuclideanPhase :=
  euclideanOfReal (1 / 4)

/--
The pole-free completed function formed entirely in the native Euclidean
phase field.
-/
def euclideanXiEEP
    (s : EuclideanPhase) :
    EuclideanPhase :=
  euclideanHalf +
    euclideanQuarter *
      (s * (s - 1)) *
      euclideanPairedMellinIntegral s

/-- The pole-free native Xi is holomorphic everywhere. -/
theorem differentiable_euclideanXiEEP :
    Differentiable EuclideanPhase euclideanXiEEP := by
  intro s
  unfold euclideanXiEEP
  exact
    (differentiableAt_const
      (c := euclideanHalf)).add
      (((differentiableAt_const
          (c := euclideanQuarter)).mul
        ((differentiableAt_id.mul
          (differentiableAt_id.sub_const 1))))
        |>.mul
          (differentiable_euclideanPairedMellinIntegral s))

/-- Exact transport of the pole-free native function to the existing
two-coordinate `nativeXiEEP`. -/
theorem euclideanToPhase_xiEEP
    (σ τ : ℝ) :
    euclideanToPhase
        (euclideanXiEEP (euclideanMk σ τ)) =
      nativeXiEEP σ τ := by
  unfold euclideanXiEEP nativeXiEEP
    euclideanHalf euclideanQuarter
    nativeHalf nativeQuarter
  change
    euclideanToPhase (euclideanOfReal (1 / 2)) +
        euclideanToPhase (euclideanOfReal (1 / 4)) *
          (euclideanToPhase (euclideanMk σ τ) *
            euclideanToPhase (euclideanMk σ τ - 1)) *
          euclideanToPhase
            (euclideanPairedMellinIntegral
              (euclideanMk σ τ)) =
      _
  rw [
    euclideanToPhase_pairedMellinIntegral]
  change
    realToPhaseHom (1 / 2) +
        realToPhaseHom (1 / 4) *
          (phaseMk σ τ *
            euclideanPhaseRingEquiv
              (euclideanMk σ τ - 1)) *
          pairedMellinIntegral σ τ =
      _
  rw [map_sub, map_one]
  rfl

/-!
Mathlib currently proves “differentiable implies analytic” through a Cauchy
integral theorem specialized to its built-in complex type.  The theorem above
is the full native holomorphy statement.  The following proposition isolates
the Euclidean-EEP Cauchy theorem needed to repackage it as `AnalyticAt`
without transporting values to `ℂ`.  It is deliberately specific to
`EuclideanPhase`: an arbitrary-`RCLike` version would be false because
`RCLike` also includes `ℝ`.
-/

/-- Native Cauchy analyticity for the Euclidean phase field. -/
def NativeEuclideanCauchyAnalyticity : Prop :=
  ∀ f : EuclideanPhase → EuclideanPhase,
    Differentiable EuclideanPhase f →
      ∀ s, AnalyticAt EuclideanPhase f s

/-- Under the native Cauchy theorem, the paired integral is analytic. -/
theorem analyticAt_euclideanPairedMellinIntegral
    (hCauchy : NativeEuclideanCauchyAnalyticity)
    (s : EuclideanPhase) :
    AnalyticAt EuclideanPhase
      euclideanPairedMellinIntegral s :=
  hCauchy euclideanPairedMellinIntegral
    differentiable_euclideanPairedMellinIntegral s

/-- Under the same native Cauchy theorem, pole-free Xi is analytic. -/
theorem analyticAt_euclideanXiEEP
    (hCauchy : NativeEuclideanCauchyAnalyticity)
    (s : EuclideanPhase) :
    AnalyticAt EuclideanPhase euclideanXiEEP s :=
  hCauchy euclideanXiEEP
    differentiable_euclideanXiEEP s

end

end NativeXiHolomorphy
end AnalyticEEP
end HatHull
end EEPRH
