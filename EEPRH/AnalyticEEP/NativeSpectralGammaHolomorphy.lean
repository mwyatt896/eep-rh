import EEPRH.AnalyticEEP.NativePhaseRCLike
import EEPRH.AnalyticEEP.NativeSpectralGammaEEP
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Native half-plane regularity of the spectral Gamma integral

This file moves the already constructed spectral Gamma heat integral to the
Euclidean native phase field.  The values and parameters remain in the
two-coordinate algebra `x + yι`, with `ι² = -1`; no value is defined in
Mathlib's complex type and no classical Gamma, zeta, or Xi API is used.

The Euclidean wrapper is needed only because its norm is multiplicative.
The coordinate identity back to the original `ℓ¹` convergence carrier is an
explicit native ring homeomorphism.

We prove:

* the intrinsic Euclidean heat kernel is entire in its native phase
  parameter at every positive hierarchy time;
* its norm is exactly the positive-real native Gamma density;
* it is Bochner integrable on `Re(s) > 0`;
* every such parameter has an explicit ball with one integrable majorant;
* the resulting native Gamma integral is continuous on the positive
  half-plane; and
* transport to `PhaseScalar` is exactly the previously constructed
  `nativeSpectralGamma σ τ`;
* the derivative is passed through the integral using explicit local
  domination; and
* the resulting native Gamma integral is holomorphic throughout
  `Re(s) > 0`.

Mathlib's scalar-generic differentiation theorem is applied through the
`RCLike EuclideanPhase` interface proved directly from the native
coordinates in `NativePhaseRCLike`.  `EuclideanPhase` remains a distinct
native quadratic field, not an alias for `ℂ`; no classical complex Gamma,
zeta, or Xi function enters the construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeSpectralGammaHolomorphy

open Real Set Filter MeasureTheory Metric
open scoped Topology QuadraticAlgebra
open NativePhaseHolomorphy
open NativePhaseRCLike
open NativeSpectralGammaEEP
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The Euclidean native Gamma heat kernel -/

/--
The native spectral Gamma heat kernel, now with its parameter and value in
the Euclidean EEP phase field.

For positive `time`, this is

`exp((s - 1) log time) exp(-time)`.
-/
def nativeEuclideanSpectralGammaIntegrand
    (s : EuclideanPhase)
    (time : ℝ) :
    EuclideanPhase :=
  nativeEuclideanExp
      ((s - 1) *
        euclideanOfReal (Real.log time)) *
    euclideanOfReal (heatDamping time)

/-- Exact native coordinates of the Euclidean Gamma kernel. -/
theorem nativeEuclideanSpectralGammaIntegrand_coordinates
    {time : ℝ}
    (htime : 0 < time)
    (s : EuclideanPhase) :
    nativeEuclideanSpectralGammaIntegrand s time =
      let amplitude :=
        nativeRealGammaIntegrand
          (euclideanRe s) time
      let angle :=
        euclideanIm s * Real.log time
      euclideanMk
        (amplitude * Real.cos angle)
        (amplitude * Real.sin angle) := by
  rw [eq_euclideanMk_coordinates s]
  unfold nativeEuclideanSpectralGammaIntegrand
  unfold euclideanOfReal
  rw [show
      (euclideanMk (euclideanRe s) (euclideanIm s) - 1) *
          euclideanMk (Real.log time) 0 =
        euclideanMk
          ((euclideanRe s - 1) * Real.log time)
          (euclideanIm s * Real.log time) by
    rw [← euclideanMk_one, sub_eq_add_neg,
      euclideanMk_neg, euclideanMk_add,
      euclideanMk_mul]
    congr 1 <;> ring]
  rw [nativeEuclideanExp_coordinates,
    euclideanMk_mul]
  have hrpow :
      Real.exp
          ((euclideanRe s - 1) *
            Real.log time) =
        time ^ (euclideanRe s - 1) := by
    rw [Real.rpow_def_of_pos htime]
    congr 1
    ring
  simp only [nativeRealGammaIntegrand]
  unfold heatDamping
  rw [hrpow]
  simp only [euclideanRe_mk, euclideanIm_mk]
  congr 1 <;> ring

/-- The Euclidean kernel transports exactly to the earlier `PhaseScalar`
kernel. -/
theorem euclideanToPhase_nativeEuclideanSpectralGammaIntegrand
    {time : ℝ}
    (htime : 0 < time)
    (s : EuclideanPhase) :
    euclideanToPhase
        (nativeEuclideanSpectralGammaIntegrand s time) =
      nativeSpectralGammaIntegrand
        (euclideanRe s) (euclideanIm s) time := by
  rw [nativeEuclideanSpectralGammaIntegrand_coordinates
      htime]
  rfl

/-- Inverse transport of the earlier convergence-carrier kernel. -/
theorem phaseToEuclidean_nativeSpectralGammaIntegrand
    {time : ℝ}
    (htime : 0 < time)
    (s : EuclideanPhase) :
    phaseToEuclideanCLM
        (nativeSpectralGammaIntegrand
          (euclideanRe s) (euclideanIm s) time) =
      nativeEuclideanSpectralGammaIntegrand s time := by
  apply euclideanToPhase.injective
  rw [euclideanToPhase_nativeEuclideanSpectralGammaIntegrand
    htime]
  rfl

/--
The kernel norm is exactly the positive-real native Gamma density.  In
particular, the phase coordinate contributes no growth.
-/
theorem norm_nativeEuclideanSpectralGammaIntegrand
    {time : ℝ}
    (htime : 0 < time)
    (s : EuclideanPhase) :
    ‖nativeEuclideanSpectralGammaIntegrand s time‖ =
      nativeRealGammaIntegrand
        (euclideanRe s) time := by
  rw [nativeEuclideanSpectralGammaIntegrand_coordinates
      htime]
  rw [euclideanNorm_eq]
  simp only [euclideanRe_mk, euclideanIm_mk]
  have hamplitude :
      0 ≤
        nativeRealGammaIntegrand
          (euclideanRe s) time := by
    unfold nativeRealGammaIntegrand heatDamping
    exact mul_nonneg
      (Real.rpow_nonneg htime.le _)
      (Real.exp_nonneg _)
  rw [show
      (nativeRealGammaIntegrand
            (euclideanRe s) time *
          Real.cos
            (euclideanIm s * Real.log time)) ^ 2 +
        (nativeRealGammaIntegrand
            (euclideanRe s) time *
          Real.sin
            (euclideanIm s * Real.log time)) ^ 2 =
      nativeRealGammaIntegrand
          (euclideanRe s) time ^ 2 by
    calc
      (nativeRealGammaIntegrand
              (euclideanRe s) time *
            Real.cos
              (euclideanIm s * Real.log time)) ^ 2 +
          (nativeRealGammaIntegrand
              (euclideanRe s) time *
            Real.sin
              (euclideanIm s * Real.log time)) ^ 2 =
        nativeRealGammaIntegrand
              (euclideanRe s) time ^ 2 *
            (Real.sin
                (euclideanIm s * Real.log time) ^ 2 +
              Real.cos
                (euclideanIm s * Real.log time) ^ 2) := by
          ring
      _ =
        nativeRealGammaIntegrand
            (euclideanRe s) time ^ 2 := by
          rw [Real.sin_sq_add_cos_sq]
          ring]
  exact Real.sqrt_sq hamplitude

/-! ## Pointwise native holomorphy -/

/--
At every fixed positive hierarchy time the Gamma kernel is holomorphic over
the native Euclidean phase field.
-/
theorem analyticAt_nativeEuclideanSpectralGammaIntegrand
    {time : ℝ}
    (htime : 0 < time)
    (s : EuclideanPhase) :
    AnalyticAt EuclideanPhase
      (fun parameter =>
        nativeEuclideanSpectralGammaIntegrand
          parameter time)
      s := by
  unfold nativeEuclideanSpectralGammaIntegrand
  exact
    (analyticAt_nativeEuclideanExp _).comp
        (by fun_prop)
      |>.mul analyticAt_const

/--
The native derivative of the pointwise heat kernel is multiplication by
the intrinsic logarithmic scale.
-/
theorem hasDerivAt_nativeEuclideanSpectralGammaIntegrand
    {time : ℝ}
    (htime : 0 < time)
    (s : EuclideanPhase) :
    HasDerivAt
      (fun parameter =>
        nativeEuclideanSpectralGammaIntegrand
          parameter time)
      (euclideanOfReal (Real.log time) *
        nativeEuclideanSpectralGammaIntegrand s time)
      s := by
  let logScale : EuclideanPhase :=
    euclideanOfReal (Real.log time)
  let damping : EuclideanPhase :=
    euclideanOfReal (heatDamping time)
  have hinner :
      HasDerivAt
        (fun parameter : EuclideanPhase =>
          (parameter - 1) * logScale)
        logScale s := by
    simpa using
      ((hasDerivAt_id' s).sub_const 1).mul_const
        logScale
  have hexp :
      HasDerivAt
        (fun parameter : EuclideanPhase =>
          nativeEuclideanExp
            ((parameter - 1) * logScale))
        (nativeEuclideanExp
            ((s - 1) * logScale) * logScale)
        s := by
    exact
      (hasDerivAt_exp
        (x := (s - 1) * logScale)).comp s hinner
  have hfull :=
    hexp.mul_const damping
  unfold nativeEuclideanSpectralGammaIntegrand
  change
    HasDerivAt
      (fun parameter : EuclideanPhase =>
        nativeEuclideanExp
            ((parameter - 1) * logScale) *
          damping)
      (logScale *
        (nativeEuclideanExp
            ((s - 1) * logScale) *
          damping))
      s
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    hfull

/-! ## Integrability and exact transport -/

/-- The Euclidean Gamma heat ray is continuous in positive hierarchy time. -/
theorem continuousOn_nativeEuclideanSpectralGammaIntegrand_time
    (s : EuclideanPhase) :
    ContinuousOn
      (nativeEuclideanSpectralGammaIntegrand s)
      (Ioi 0) := by
  have htransport :
      ContinuousOn
        (fun time =>
          phaseToEuclideanCLM
            (nativeSpectralGammaIntegrand
              (euclideanRe s) (euclideanIm s) time))
        (Ioi 0) :=
    phaseToEuclideanCLM.continuous.comp_continuousOn'
      (continuousOn_nativeSpectralGammaIntegrand
        (euclideanRe s) (euclideanIm s))
  exact htransport.congr
    (fun time htime =>
      phaseToEuclidean_nativeSpectralGammaIntegrand
        htime s |>.symm)

/-- The Euclidean native spectral Gamma ray is integrable on `Re(s) > 0`. -/
theorem nativeEuclideanSpectralGammaIntegrable
    {s : EuclideanPhase}
    (hs : 0 < euclideanRe s) :
    IntegrableOn
      (nativeEuclideanSpectralGammaIntegrand s)
      (Ioi 0) := by
  have hmajorant :=
    nativeRealGammaIntegrable hs
  apply hmajorant.mono'
  · exact
      (continuousOn_nativeEuclideanSpectralGammaIntegrand_time
        s).aestronglyMeasurable measurableSet_Ioi
  · exact
      ae_restrict_of_forall_mem measurableSet_Ioi
        (fun time htime => by
          rw [norm_nativeEuclideanSpectralGammaIntegrand
            htime])

/-- The Euclidean native spectral Gamma factor. -/
def nativeEuclideanSpectralGamma
    (s : EuclideanPhase) :
    EuclideanPhase :=
  ∫ time : ℝ in Ioi 0,
    nativeEuclideanSpectralGammaIntegrand s time

/--
Transport of the Euclidean native Gamma integral is exactly the earlier
phase-carrier integral.
-/
theorem euclideanToPhase_nativeEuclideanSpectralGamma
    {s : EuclideanPhase}
    (hs : 0 < euclideanRe s) :
    euclideanToPhase
        (nativeEuclideanSpectralGamma s) =
      nativeSpectralGamma
        (euclideanRe s) (euclideanIm s) := by
  unfold nativeEuclideanSpectralGamma
  unfold nativeSpectralGamma
  change
    euclideanToPhaseCLM
        (∫ time : ℝ in Ioi 0,
          nativeEuclideanSpectralGammaIntegrand s time) =
      ∫ time : ℝ in Ioi 0,
        nativeSpectralGammaIntegrand
          (euclideanRe s) (euclideanIm s) time
  rw [← euclideanToPhaseCLM.integral_comp_comm
    (nativeEuclideanSpectralGammaIntegrable hs)]
  apply integral_congr_ae
  exact
    ae_restrict_of_forall_mem measurableSet_Ioi
      (fun time htime =>
        euclideanToPhase_nativeEuclideanSpectralGammaIntegrand
          htime s)

/-! ## Explicit local integrable domination -/

/--
The symmetric real-part radius used around a positive-half-plane point.
-/
def nativeGammaLocalRadius
    (s : EuclideanPhase) :
    ℝ :=
  euclideanRe s / 2

/--
One integrable positive-real majorant for the entire native ball around
`s`.  The first summand controls hierarchy time below one; the second
controls hierarchy time above one.
-/
def nativeGammaLocalMajorant
    (s : EuclideanPhase)
    (time : ℝ) :
    ℝ :=
  nativeRealGammaIntegrand
      (euclideanRe s / 2) time +
    nativeRealGammaIntegrand
      (3 * euclideanRe s / 2) time

/-- The local radius is positive in the positive half-plane. -/
theorem nativeGammaLocalRadius_pos
    {s : EuclideanPhase}
    (hs : 0 < euclideanRe s) :
    0 < nativeGammaLocalRadius s := by
  unfold nativeGammaLocalRadius
  linarith

/-- The local majorant is integrable on the positive hierarchy ray. -/
theorem nativeGammaLocalMajorant_integrable
    {s : EuclideanPhase}
    (hs : 0 < euclideanRe s) :
    IntegrableOn
      (nativeGammaLocalMajorant s)
      (Ioi 0) := by
  unfold nativeGammaLocalMajorant
  exact
    (nativeRealGammaIntegrable
      (show 0 < euclideanRe s / 2 by linarith)).add
    (nativeRealGammaIntegrable
      (show 0 < 3 * euclideanRe s / 2 by linarith))

/--
An integrable majorant for the native parameter derivative on the smaller
quarter-radius ball.
-/
def nativeGammaDerivativeLocalMajorant
    (s : EuclideanPhase)
    (time : ℝ) :
    ℝ :=
  (4 / euclideanRe s) *
      nativeRealGammaIntegrand
        (euclideanRe s / 2) time +
    nativeRealGammaIntegrand
      (3 * euclideanRe s / 2 + 1) time

/-- The derivative majorant is integrable on positive hierarchy time. -/
theorem nativeGammaDerivativeLocalMajorant_integrable
    {s : EuclideanPhase}
    (hs : 0 < euclideanRe s) :
    IntegrableOn
      (nativeGammaDerivativeLocalMajorant s)
      (Ioi 0) := by
  unfold nativeGammaDerivativeLocalMajorant
  exact
    (nativeRealGammaIntegrable
        (show 0 < euclideanRe s / 2 by linarith))
      |>.const_mul (4 / euclideanRe s)
      |>.add
        (nativeRealGammaIntegrable
          (show
            0 <
              3 * euclideanRe s / 2 + 1 by
            linarith))

/-- A native phase coordinate cannot move faster than the Euclidean norm. -/
theorem abs_euclideanRe_sub_le_norm
    (left right : EuclideanPhase) :
    |euclideanRe left - euclideanRe right| ≤
      ‖left - right‖ := by
  rw [eq_euclideanMk_coordinates left,
    eq_euclideanMk_coordinates right]
  simp only [sub_eq_add_neg, euclideanMk_neg,
    euclideanMk_add, euclideanNorm_eq,
    euclideanRe_mk, euclideanIm_mk]
  rw [← Real.sqrt_sq_eq_abs
      (euclideanRe left + -euclideanRe right)]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg
    (euclideanIm left - euclideanIm right)]

/-- Exact norm of the pointwise native parameter derivative. -/
theorem norm_nativeEuclideanSpectralGammaDerivative
    {time : ℝ}
    (htime : 0 < time)
    (s : EuclideanPhase) :
    ‖euclideanOfReal (Real.log time) *
        nativeEuclideanSpectralGammaIntegrand s time‖ =
      |Real.log time| *
        nativeRealGammaIntegrand
          (euclideanRe s) time := by
  rw [norm_mul,
    norm_nativeEuclideanSpectralGammaIntegrand
      htime]
  unfold euclideanOfReal
  rw [euclideanNorm_eq]
  simp only [euclideanRe_mk, euclideanIm_mk]
  rw [show Real.log time ^ 2 + 0 ^ 2 =
      Real.log time ^ 2 by ring]
  rw [Real.sqrt_sq_eq_abs]

/--
The explicit positive-real majorant controls every Gamma heat kernel in the
native ball around a positive-half-plane point.
-/
theorem norm_nativeEuclideanSpectralGammaIntegrand_le_localMajorant
    {center parameter : EuclideanPhase}
    {time : ℝ}
    (hcenter : 0 < euclideanRe center)
    (hparameter :
      parameter ∈
        ball center (nativeGammaLocalRadius center))
    (htime : 0 < time) :
    ‖nativeEuclideanSpectralGammaIntegrand
        parameter time‖ ≤
      nativeGammaLocalMajorant center time := by
  rw [norm_nativeEuclideanSpectralGammaIntegrand
    htime]
  have hdist :
      ‖parameter - center‖ <
        euclideanRe center / 2 := by
    simpa [nativeGammaLocalRadius,
      mem_ball, dist_eq_norm] using hparameter
  have hreAbs :
      |euclideanRe parameter -
          euclideanRe center| <
        euclideanRe center / 2 :=
    lt_of_le_of_lt
      (abs_euclideanRe_sub_le_norm
        parameter center)
      hdist
  have hreLower :
      euclideanRe center / 2 <
        euclideanRe parameter := by
    have :=
      (neg_lt_of_abs_lt hreAbs)
    linarith
  have hreUpper :
      euclideanRe parameter <
        3 * euclideanRe center / 2 := by
    have :=
      (lt_of_abs_lt hreAbs)
    linarith
  have hnonnegLower :
      0 ≤
        nativeRealGammaIntegrand
          (euclideanRe center / 2) time := by
    unfold nativeRealGammaIntegrand heatDamping
    positivity
  have hnonnegUpper :
      0 ≤
        nativeRealGammaIntegrand
          (3 * euclideanRe center / 2) time := by
    unfold nativeRealGammaIntegrand heatDamping
    positivity
  unfold nativeGammaLocalMajorant
  rcases le_total time 1 with hsmall | hlarge
  · apply le_add_of_le_of_nonneg _ hnonnegUpper
    unfold nativeRealGammaIntegrand
    exact
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge
          htime hsmall
          (by linarith))
        (Real.exp_nonneg _)
  · apply le_add_of_nonneg_of_le hnonnegLower
    unfold nativeRealGammaIntegrand
    exact
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le
          hlarge
          (by linarith))
        (Real.exp_nonneg _)

/--
The explicit derivative majorant controls the native logarithmic derivative
on the quarter-radius ball.
-/
theorem norm_nativeEuclideanSpectralGammaDerivative_le_localMajorant
    {center parameter : EuclideanPhase}
    {time : ℝ}
    (hcenter : 0 < euclideanRe center)
    (hparameter :
      parameter ∈
        ball center (euclideanRe center / 4))
    (htime : 0 < time) :
    ‖euclideanOfReal (Real.log time) *
        nativeEuclideanSpectralGammaIntegrand
          parameter time‖ ≤
      nativeGammaDerivativeLocalMajorant
        center time := by
  rw [norm_nativeEuclideanSpectralGammaDerivative
    htime]
  have hdist :
      ‖parameter - center‖ <
        euclideanRe center / 4 := by
    simpa [mem_ball, dist_eq_norm] using hparameter
  have hreAbs :
      |euclideanRe parameter -
          euclideanRe center| <
        euclideanRe center / 4 :=
    lt_of_le_of_lt
      (abs_euclideanRe_sub_le_norm
        parameter center)
      hdist
  have hreLower :
      3 * euclideanRe center / 4 <
        euclideanRe parameter := by
    linarith [neg_lt_of_abs_lt hreAbs]
  have hreUpper :
      euclideanRe parameter <
        5 * euclideanRe center / 4 := by
    linarith [lt_of_abs_lt hreAbs]
  have hnonnegSmall :
      0 ≤
        (4 / euclideanRe center) *
          nativeRealGammaIntegrand
            (euclideanRe center / 2) time := by
    apply mul_nonneg
    · positivity
    · unfold nativeRealGammaIntegrand heatDamping
      positivity
  have hnonnegLarge :
      0 ≤
        nativeRealGammaIntegrand
          (3 * euclideanRe center / 2 + 1)
          time := by
    unfold nativeRealGammaIntegrand heatDamping
    positivity
  unfold nativeGammaDerivativeLocalMajorant
  rcases le_total time 1 with hsmall | hlarge
  · apply le_add_of_le_of_nonneg _ hnonnegLarge
    unfold nativeRealGammaIntegrand
    have hquarter :
        0 < euclideanRe center / 4 := by
      linarith
    have hlog :=
      Real.abs_log_mul_self_rpow_lt
        time (euclideanRe center / 4)
        htime hsmall hquarter
    rw [abs_mul,
      abs_of_nonneg
        (Real.rpow_nonneg htime.le _)] at hlog
    have hlog' :
        |Real.log time| *
            time ^ (euclideanRe center / 4) ≤
          4 / euclideanRe center := by
      calc
        |Real.log time| *
              time ^ (euclideanRe center / 4) ≤
            1 / (euclideanRe center / 4) :=
          hlog.le
        _ = 4 / euclideanRe center := by
          field_simp
    have hpower :
        time ^
            (euclideanRe parameter -
              euclideanRe center / 4 - 1) ≤
          time ^
            (euclideanRe center / 2 - 1) := by
      exact
        Real.rpow_le_rpow_of_exponent_ge
          htime hsmall (by linarith)
    rw [show
        euclideanRe parameter - 1 =
          euclideanRe center / 4 +
            (euclideanRe parameter -
              euclideanRe center / 4 - 1) by
      ring]
    rw [Real.rpow_add htime]
    have hproduct :
        (|Real.log time| *
            time ^ (euclideanRe center / 4)) *
            time ^
              (euclideanRe parameter -
                euclideanRe center / 4 - 1) ≤
          (4 / euclideanRe center) *
            time ^
              (euclideanRe center / 2 - 1) := by
      exact
        mul_le_mul hlog' hpower
          (Real.rpow_nonneg htime.le _)
          (by positivity)
    calc
      _ =
          (|Real.log time| *
              time ^ (euclideanRe center / 4)) *
            time ^
                (euclideanRe parameter -
                  euclideanRe center / 4 - 1) *
            heatDamping time := by ring
      _ ≤
          (4 / euclideanRe center) *
            time ^
                (euclideanRe center / 2 - 1) *
            heatDamping time := by
        exact
          mul_le_mul_of_nonneg_right
            hproduct
            (Real.exp_nonneg _)
      _ =
          (4 / euclideanRe center) *
            (time ^
                (euclideanRe center / 2 - 1) *
              heatDamping time) := by ring
  · apply le_add_of_nonneg_of_le hnonnegSmall
    unfold nativeRealGammaIntegrand
    have hlogNonneg :
        0 ≤ Real.log time :=
      Real.log_nonneg hlarge
    rw [abs_of_nonneg hlogNonneg]
    have hlogLe :
        Real.log time ≤ time := by
      have :=
        Real.log_le_sub_one_of_pos htime
      linarith
    have hpower :
        time ^ euclideanRe parameter ≤
          time ^ (3 * euclideanRe center / 2) :=
      Real.rpow_le_rpow_of_exponent_le
        hlarge (by linarith)
    have htailNonneg :
        0 ≤
          time ^ (euclideanRe parameter - 1) *
            heatDamping time := by
      exact
        mul_nonneg
          (Real.rpow_nonneg htime.le _)
          (Real.exp_nonneg _)
    have hmul :
        time *
            time ^ (euclideanRe parameter - 1) =
          time ^ euclideanRe parameter := by
      calc
        time *
              time ^ (euclideanRe parameter - 1) =
            time ^ (1 : ℝ) *
              time ^ (euclideanRe parameter - 1) := by
          rw [Real.rpow_one]
        _ =
            time ^
              ((1 : ℝ) +
                (euclideanRe parameter - 1)) := by
          rw [Real.rpow_add htime]
        _ = time ^ euclideanRe parameter := by
          ring_nf
    calc
      Real.log time *
            (time ^ (euclideanRe parameter - 1) *
              heatDamping time) ≤
          time *
            (time ^ (euclideanRe parameter - 1) *
              heatDamping time) := by
        exact
          mul_le_mul_of_nonneg_right
            hlogLe htailNonneg
      _ =
          time ^ (euclideanRe parameter) *
            heatDamping time := by
        rw [← mul_assoc, hmul]
      _ ≤
          time ^ (3 * euclideanRe center / 2) *
            heatDamping time := by
        exact
          mul_le_mul_of_nonneg_right
            hpower
            (Real.exp_nonneg _)
      _ =
          time ^
              (3 * euclideanRe center / 2 + 1 - 1) *
            heatDamping time := by
        congr 2 <;> ring

/-! ## Continuity of the native Gamma integral -/

/-- The pointwise kernel is continuous in its native phase parameter. -/
theorem continuousAt_nativeEuclideanSpectralGammaIntegrand
    {time : ℝ}
    (htime : 0 < time)
    (s : EuclideanPhase) :
    ContinuousAt
      (fun parameter =>
        nativeEuclideanSpectralGammaIntegrand
          parameter time)
      s :=
  (analyticAt_nativeEuclideanSpectralGammaIntegrand
    htime s).continuousAt

/-- The logarithmic native derivative ray is continuous in positive time. -/
theorem continuousOn_nativeEuclideanSpectralGammaDerivative_time
    (s : EuclideanPhase) :
    ContinuousOn
      (fun time =>
        euclideanOfReal (Real.log time) *
          nativeEuclideanSpectralGammaIntegrand s time)
      (Ioi 0) := by
  have hlog :
      ContinuousOn
        (fun time : ℝ =>
          euclideanOfReal (Real.log time))
        (Ioi 0) := by
    exact
      euclideanRealCLM.continuous.comp_continuousOn'
        (continuousOn_id.log
          (fun time htime => htime.ne'))
  exact hlog.mul
    (continuousOn_nativeEuclideanSpectralGammaIntegrand_time
      s)

/--
The Euclidean native Gamma integral is continuous at every point in the
positive half-plane.
-/
theorem continuousAt_nativeEuclideanSpectralGamma
    {s : EuclideanPhase}
    (hs : 0 < euclideanRe s) :
    ContinuousAt nativeEuclideanSpectralGamma s := by
  unfold nativeEuclideanSpectralGamma
  apply continuousAt_of_dominated
    (μ := volume.restrict (Ioi 0))
    (bound := nativeGammaLocalMajorant s)
  · filter_upwards
      [ball_mem_nhds s
        (nativeGammaLocalRadius_pos hs)]
      with parameter hparameter
    exact
      (nativeEuclideanSpectralGammaIntegrable
        (show 0 < euclideanRe parameter by
          have hdist :
              ‖parameter - s‖ <
                euclideanRe s / 2 := by
            simpa [nativeGammaLocalRadius,
              mem_ball, dist_eq_norm] using hparameter
          have hreAbs :
              |euclideanRe parameter -
                  euclideanRe s| <
                euclideanRe s / 2 :=
            lt_of_le_of_lt
              (abs_euclideanRe_sub_le_norm
                parameter s)
              hdist
          linarith [neg_lt_of_abs_lt hreAbs]))
        |>.aestronglyMeasurable
  · filter_upwards
      [ball_mem_nhds s
        (nativeGammaLocalRadius_pos hs)]
      with parameter hparameter
    exact
      ae_restrict_of_forall_mem measurableSet_Ioi
        (fun time htime =>
          norm_nativeEuclideanSpectralGammaIntegrand_le_localMajorant
            hs hparameter htime)
  · exact nativeGammaLocalMajorant_integrable hs
  · exact
      ae_restrict_of_forall_mem measurableSet_Ioi
        (fun time htime =>
          continuousAt_nativeEuclideanSpectralGammaIntegrand
            htime s)

/--
Differentiation under the native Gamma integral.  The derivative is the
Bochner integral of the intrinsic logarithmic scale current.
-/
theorem hasDerivAt_nativeEuclideanSpectralGamma
    {s : EuclideanPhase}
    (hs : 0 < euclideanRe s) :
    HasDerivAt nativeEuclideanSpectralGamma
      (∫ time : ℝ in Ioi 0,
        euclideanOfReal (Real.log time) *
          nativeEuclideanSpectralGammaIntegrand s time)
      s := by
  let radius := euclideanRe s / 4
  have hradius : 0 < radius := by
    dsimp [radius]
    linarith
  have hpositive :
      ∀ parameter ∈ ball s radius,
        0 < euclideanRe parameter := by
    intro parameter hparameter
    have hdist :
        ‖parameter - s‖ <
          euclideanRe s / 4 := by
      simpa [radius, mem_ball, dist_eq_norm] using
        hparameter
    have hreAbs :
        |euclideanRe parameter -
            euclideanRe s| <
          euclideanRe s / 4 :=
      lt_of_le_of_lt
        (abs_euclideanRe_sub_le_norm
          parameter s)
        hdist
    linarith [neg_lt_of_abs_lt hreAbs]
  have hFmeas :
      ∀ᶠ parameter in 𝓝 s,
        AEStronglyMeasurable
          (nativeEuclideanSpectralGammaIntegrand
            parameter)
          (volume.restrict (Ioi 0)) := by
    filter_upwards [ball_mem_nhds s hradius]
      with parameter hparameter
    exact
      (nativeEuclideanSpectralGammaIntegrable
        (hpositive parameter hparameter))
        |>.aestronglyMeasurable
  have hFprimeMeas :
      AEStronglyMeasurable
        (fun time =>
          euclideanOfReal (Real.log time) *
            nativeEuclideanSpectralGammaIntegrand
              s time)
        (volume.restrict (Ioi 0)) :=
    (continuousOn_nativeEuclideanSpectralGammaDerivative_time
      s).aestronglyMeasurable measurableSet_Ioi
  have hbound :
      ∀ᵐ time : ℝ
          ∂volume.restrict (Ioi 0),
        ∀ parameter ∈ ball s radius,
          ‖euclideanOfReal (Real.log time) *
              nativeEuclideanSpectralGammaIntegrand
                parameter time‖ ≤
            nativeGammaDerivativeLocalMajorant
              s time :=
    ae_restrict_of_forall_mem measurableSet_Ioi
      (fun time htime parameter hparameter =>
        norm_nativeEuclideanSpectralGammaDerivative_le_localMajorant
          hs
          (by simpa [radius] using hparameter)
          htime)
  have hdiff :
      ∀ᵐ time : ℝ
          ∂volume.restrict (Ioi 0),
        ∀ parameter ∈ ball s radius,
          HasDerivAt
            (fun value =>
              nativeEuclideanSpectralGammaIntegrand
                value time)
            (euclideanOfReal (Real.log time) *
              nativeEuclideanSpectralGammaIntegrand
                parameter time)
            parameter :=
    ae_restrict_of_forall_mem measurableSet_Ioi
      (fun time htime parameter _ =>
        hasDerivAt_nativeEuclideanSpectralGammaIntegrand
          htime parameter)
  have hmain :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := EuclideanPhase)
      (μ := volume.restrict (Ioi 0))
      (F := fun parameter time =>
        nativeEuclideanSpectralGammaIntegrand
          parameter time)
      (F' := fun parameter time =>
        euclideanOfReal (Real.log time) *
          nativeEuclideanSpectralGammaIntegrand
            parameter time)
      (x₀ := s)
      (s := ball s radius)
      (bound := nativeGammaDerivativeLocalMajorant s)
      (ball_mem_nhds s hradius)
      hFmeas
      (nativeEuclideanSpectralGammaIntegrable hs)
      hFprimeMeas
      hbound
      (nativeGammaDerivativeLocalMajorant_integrable hs)
      hdiff
  change
    HasDerivAt
      (fun parameter =>
        ∫ time : ℝ in Ioi 0,
          nativeEuclideanSpectralGammaIntegrand
            parameter time)
      (∫ time : ℝ in Ioi 0,
        euclideanOfReal (Real.log time) *
          nativeEuclideanSpectralGammaIntegrand s time)
      s
  exact hmain.2

/-- Native Gamma is holomorphic at every point of `Re(s) > 0`. -/
theorem differentiableAt_nativeEuclideanSpectralGamma
    {s : EuclideanPhase}
    (hs : 0 < euclideanRe s) :
    DifferentiableAt EuclideanPhase
      nativeEuclideanSpectralGamma s :=
  (hasDerivAt_nativeEuclideanSpectralGamma hs)
    |>.differentiableAt

/-- Native Gamma is holomorphic throughout its positive half-plane. -/
theorem differentiableOn_nativeEuclideanSpectralGamma :
    DifferentiableOn EuclideanPhase
      nativeEuclideanSpectralGamma
      {s : EuclideanPhase | 0 < euclideanRe s} := by
  intro s hs
  exact
    (differentiableAt_nativeEuclideanSpectralGamma hs)
      |>.differentiableWithinAt

/-- The native Gamma integral is continuous throughout `Re(s) > 0`. -/
theorem continuousOn_nativeEuclideanSpectralGamma :
    ContinuousOn nativeEuclideanSpectralGamma
      {s : EuclideanPhase | 0 < euclideanRe s} := by
  intro s hs
  exact
    (continuousAt_nativeEuclideanSpectralGamma hs)
      |>.continuousWithinAt

/-!
The positive-half-plane Gamma integral is therefore holomorphic over the
native EEP phase field itself.  `RCLike` is used only as a structural
interface proved from the native coordinates in `NativePhaseRCLike`; no
external complex value or coordinate projection occurs.
-/

end

end NativeSpectralGammaHolomorphy
end AnalyticEEP
end HatHull
end EEPRH
