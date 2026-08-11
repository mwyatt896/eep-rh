import EEPRH.AnalyticEEP.NativeRenormalizedEulerThetaBridge
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Exact reciprocal law for the native arithmetic theta

`NativeRenormalizedEulerThetaBridge` constructs the constant-mode-subtracted
arithmetic heat observable

`Θ₀(t) = 2 ∑ n ≥ 1, exp (-t n²)`.

The present file restores the neutral channel and proves the exact reciprocal
Poisson law for

`Θ(t) = 1 + Θ₀(t)`.

With the unscaled heat time used by the native EEP construction, the correct
reciprocal time is `π² / t`, not `1 / t`, and the exact reservoir multiplier is

`1 / (t / π)^(1/2)`.

Equivalently, after the native normalization `t = π a`, the law becomes

`Θ(π a) = a^(-1/2) Θ(π / a)`.

Subtracting the neutral channel gives the exact remainder balance

`Θ₀(t) = (a^(-1/2) - 1) + a^(-1/2) Θ₀(π² / t)`,

where `a = t / π`.  The first summand is the complementary reservoir term
created by removing the constant channel.  Thus the renormalized remainder is
not itself self-dual; the full arithmetic theta is.

The equality is lifted into the native EEP scalar/Fold carrier and into the
completed legal Hat hierarchy.  The direction is preserved: proven real
Gaussian Poisson analysis supplies an equality, and the already constructed
faithful EEP maps realize that equality.  No zeta, Xi, Riemann-hypothesis, or
classical Gamma object is imported or used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeArithmeticThetaReciprocity

open scoped BigOperators Topology QuadraticAlgebra
open Filter
open NativeRenormalizedEulerThetaBridge
open NativeAnalyticEuler
open NativeSpectralEulerHalfPlane
open NativeEulerLegalHierarchyState

noncomputable section

/-! ## The full arithmetic theta and its integral-orbit realization -/

/-- The neutral channel together with the renormalized arithmetic remainder. -/
def fullArithmeticTheta (time : ℝ) : ℝ :=
  1 + renormalizedArithmeticTheta time

/-- The full arithmetic theta is strictly positive at positive heat time. -/
theorem fullArithmeticTheta_pos
    {time : ℝ}
    (htime : 0 < time) :
    0 < fullArithmeticTheta time := by
  unfold fullArithmeticTheta
  linarith [renormalizedArithmeticTheta_pos htime]

/-- Removing all nonconstant heat modes leaves the neutral channel at infinity. -/
theorem fullArithmeticTheta_tendsto_one :
    Tendsto fullArithmeticTheta atTop (𝓝 1) := by
  unfold fullArithmeticTheta
  simpa using
    (tendsto_const_nhds.add
      renormalizedArithmeticTheta_tendsto_zero :
      Tendsto
        (fun time : ℝ =>
          1 + renormalizedArithmeticTheta time)
        atTop
        (𝓝 (1 + 0)))

/-- The full Gaussian arithmetic orbit indexed by all integral modes. -/
def arithmeticGaussianOnInt (time : ℝ) (mode : ℤ) : ℝ :=
  Real.exp (-time * (mode : ℝ) ^ 2)

/-- The integral Gaussian arithmetic orbit is even. -/
theorem arithmeticGaussianOnInt_even
    (time : ℝ) :
    Function.Even (arithmeticGaussianOnInt time) := by
  intro mode
  simp [arithmeticGaussianOnInt]

/-- The full integral Gaussian arithmetic orbit is summable at positive time. -/
theorem summable_arithmeticGaussianOnInt
    {time : ℝ}
    (htime : 0 < time) :
    Summable (arithmeticGaussianOnInt time) := by
  apply Summable.of_add_one_of_neg_add_one
  · refine (summable_arithmeticThetaMode htime).congr ?_
    intro mode
    unfold arithmeticGaussianOnInt arithmeticThetaMode
      arithmeticModeRate heatDamping
    congr 1
    push_cast
    ring
  · refine (summable_arithmeticThetaMode htime).congr ?_
    intro mode
    unfold arithmeticGaussianOnInt arithmeticThetaMode
      arithmeticModeRate heatDamping
    congr 1
    push_cast
    ring

/--
Restoring the neutral channel identifies the native arithmetic theta with the
full integral Gaussian orbit.
-/
theorem fullArithmeticTheta_eq_tsum_int
    {time : ℝ}
    (htime : 0 < time) :
    fullArithmeticTheta time =
      ∑' mode : ℤ, arithmeticGaussianOnInt time mode := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat
    (arithmeticGaussianOnInt_even time)
    (summable_arithmeticGaussianOnInt htime)]
  have hpositive :
      (∑' mode : ℕ+,
        arithmeticGaussianOnInt time (mode : ℤ)) =
      ∑' mode : ℕ, arithmeticThetaMode time mode := by
    rw [tsum_pnat_eq_tsum_succ
      (f := fun mode : ℕ =>
        arithmeticGaussianOnInt time mode)]
    apply tsum_congr
    intro mode
    unfold arithmeticGaussianOnInt arithmeticThetaMode
      arithmeticModeRate heatDamping
    congr 1
    push_cast
    ring
  rw [hpositive]
  simp only [arithmeticGaussianOnInt, Int.cast_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero]
  unfold fullArithmeticTheta renormalizedArithmeticTheta
  ring

/-! ## Exact reciprocal Poisson law -/

/-- The reciprocal heat time appropriate to the unscaled exponent `-t n²`. -/
def reciprocalArithmeticTime (time : ℝ) : ℝ :=
  Real.pi ^ 2 / time

/-- The reciprocal reservoir multiplier in the unscaled heat coordinate. -/
def arithmeticReciprocalMultiplier (time : ℝ) : ℝ :=
  1 / (time / Real.pi) ^ (1 / 2 : ℝ)

/-- Positive time is sent to positive reciprocal time. -/
theorem reciprocalArithmeticTime_pos
    {time : ℝ}
    (htime : 0 < time) :
    0 < reciprocalArithmeticTime time := by
  unfold reciprocalArithmeticTime
  positivity

/-- Reciprocal heat time is an involution on the positive ray. -/
theorem reciprocalArithmeticTime_involutive
    {time : ℝ}
    (htime : 0 < time) :
    reciprocalArithmeticTime
        (reciprocalArithmeticTime time) =
      time := by
  unfold reciprocalArithmeticTime
  field_simp [Real.pi_ne_zero, ne_of_gt htime]

/-- The reciprocal reservoir multiplier is strictly positive. -/
theorem arithmeticReciprocalMultiplier_pos
    {time : ℝ}
    (htime : 0 < time) :
    0 < arithmeticReciprocalMultiplier time := by
  unfold arithmeticReciprocalMultiplier
  positivity

/--
Exact reciprocal Poisson law for the full arithmetic theta in native heat
time.
-/
theorem fullArithmeticTheta_reciprocal
    {time : ℝ}
    (htime : 0 < time) :
    fullArithmeticTheta time =
      arithmeticReciprocalMultiplier time *
        fullArithmeticTheta (reciprocalArithmeticTime time) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hratio : 0 < time / Real.pi := div_pos htime hpi
  rw [fullArithmeticTheta_eq_tsum_int htime,
    fullArithmeticTheta_eq_tsum_int
      (reciprocalArithmeticTime_pos htime)]
  have hpoisson :=
    Real.tsum_exp_neg_mul_int_sq hratio
  unfold arithmeticReciprocalMultiplier
  calc
    (∑' mode : ℤ,
        arithmeticGaussianOnInt time mode) =
      ∑' mode : ℤ,
        Real.exp
          (-Real.pi * (time / Real.pi) *
            (mode : ℝ) ^ 2) := by
      apply tsum_congr
      intro mode
      unfold arithmeticGaussianOnInt
      congr 1
      field_simp [Real.pi_ne_zero]
    _ =
      1 / (time / Real.pi) ^ (1 / 2 : ℝ) *
        ∑' mode : ℤ,
          Real.exp
            (-Real.pi / (time / Real.pi) *
              (mode : ℝ) ^ 2) := hpoisson
    _ =
      1 / (time / Real.pi) ^ (1 / 2 : ℝ) *
        ∑' mode : ℤ,
          arithmeticGaussianOnInt
            (reciprocalArithmeticTime time) mode := by
      congr 1
      apply tsum_congr
      intro mode
      unfold arithmeticGaussianOnInt reciprocalArithmeticTime
      congr 1
      field_simp [Real.pi_ne_zero, ne_of_gt htime]

/--
Normalized reciprocal form.  Writing native heat time as `π a` gives the
standard self-dual clock `a ↦ a⁻¹`.
-/
theorem fullArithmeticTheta_pi_mul_reciprocal
    {scale : ℝ}
    (hscale : 0 < scale) :
    fullArithmeticTheta (Real.pi * scale) =
      (1 / scale ^ (1 / 2 : ℝ)) *
        fullArithmeticTheta (Real.pi / scale) := by
  have htime : 0 < Real.pi * scale :=
    mul_pos Real.pi_pos hscale
  have hmultiplier :
      arithmeticReciprocalMultiplier
          (Real.pi * scale) =
        1 / scale ^ (1 / 2 : ℝ) := by
    unfold arithmeticReciprocalMultiplier
    congr 2
    field_simp [Real.pi_ne_zero]
  have htimeReciprocal :
      reciprocalArithmeticTime
          (Real.pi * scale) =
        Real.pi / scale := by
    unfold reciprocalArithmeticTime
    field_simp [Real.pi_ne_zero, ne_of_gt hscale]
  rw [fullArithmeticTheta_reciprocal htime,
    hmultiplier, htimeReciprocal]

/-- At the native self-dual time `π`, the reciprocal multiplier is one. -/
@[simp]
theorem arithmeticReciprocalMultiplier_pi :
    arithmeticReciprocalMultiplier Real.pi = 1 := by
  simp [arithmeticReciprocalMultiplier, Real.pi_ne_zero]

/-- The native self-dual heat time is fixed by reciprocal time. -/
@[simp]
theorem reciprocalArithmeticTime_pi :
    reciprocalArithmeticTime Real.pi = Real.pi := by
  unfold reciprocalArithmeticTime
  field_simp [Real.pi_ne_zero]

/-! ## The neutral-channel reservoir balance -/

/--
Exact reciprocal balance for the constant-mode-subtracted remainder.

The additive term `multiplier - 1` is the neutral reservoir contribution that
is lost when the constant channel is removed.
-/
theorem renormalizedArithmeticTheta_reciprocal_with_reservoir
    {time : ℝ}
    (htime : 0 < time) :
    renormalizedArithmeticTheta time =
      (arithmeticReciprocalMultiplier time - 1) +
        arithmeticReciprocalMultiplier time *
          renormalizedArithmeticTheta
            (reciprocalArithmeticTime time) := by
  have hfull := fullArithmeticTheta_reciprocal htime
  unfold fullArithmeticTheta at hfull
  linarith

/-- Normalized reciprocal balance for the renormalized arithmetic remainder. -/
theorem renormalizedArithmeticTheta_pi_mul_reciprocal_with_reservoir
    {scale : ℝ}
    (hscale : 0 < scale) :
    renormalizedArithmeticTheta (Real.pi * scale) =
      (1 / scale ^ (1 / 2 : ℝ) - 1) +
        (1 / scale ^ (1 / 2 : ℝ)) *
          renormalizedArithmeticTheta (Real.pi / scale) := by
  have htime : 0 < Real.pi * scale :=
    mul_pos Real.pi_pos hscale
  have hmultiplier :
      arithmeticReciprocalMultiplier
          (Real.pi * scale) =
        1 / scale ^ (1 / 2 : ℝ) := by
    unfold arithmeticReciprocalMultiplier
    congr 2
    field_simp [Real.pi_ne_zero]
  have htimeReciprocal :
      reciprocalArithmeticTime
          (Real.pi * scale) =
        Real.pi / scale := by
    unfold reciprocalArithmeticTime
    field_simp [Real.pi_ne_zero, ne_of_gt hscale]
  rw [renormalizedArithmeticTheta_reciprocal_with_reservoir htime,
    hmultiplier, htimeReciprocal]

/-- At the self-dual time, the complementary reservoir term vanishes. -/
theorem selfDual_reservoir_vanishes :
    arithmeticReciprocalMultiplier Real.pi - 1 = 0 := by
  simp

/-! ## Faithful native EEP and legal-Hat realization -/

/-- The full arithmetic theta on the scalar line of the native EEP. -/
def fullArithmeticThetaCell (time : ℝ) : AnalyticCarrier :=
  analyticScalar (fullArithmeticTheta time)

/--
The reciprocal law is an equality inside the native EEP carrier; the
multiplier acts by the existing EEP Fold.
-/
theorem fullArithmeticThetaCell_reciprocal
    {time : ℝ}
    (htime : 0 < time) :
    fullArithmeticThetaCell time =
      analyticFold
        (analyticScalar
          (arithmeticReciprocalMultiplier time))
        (fullArithmeticThetaCell
          (reciprocalArithmeticTime time)) := by
  unfold fullArithmeticThetaCell
  rw [← analyticScalar_mul]
  congr 1
  exact fullArithmeticTheta_reciprocal htime

/-- The full arithmetic theta in the faithful two-coordinate phase carrier. -/
def fullArithmeticThetaPhase (time : ℝ) : PhaseScalar :=
  phaseMk (fullArithmeticTheta time) 0

/-- The full arithmetic theta as a completed legal Hat hierarchy. -/
def fullArithmeticThetaLegalHierarchy
    (time : ℝ) :
    CompletedLegalPhaseHierarchy :=
  phaseLegalHierarchy (fullArithmeticThetaPhase time)

/-- Every finite hierarchy level is obtained by legal PF refinement. -/
theorem fullArithmeticThetaLegalHierarchy_refine
    (time : ℝ)
    {source target : ℕ}
    (h : source ≤ target) :
    finitePhaseRefine h
        ((fullArithmeticThetaLegalHierarchy time).finite source) =
      (fullArithmeticThetaLegalHierarchy time).finite target :=
  (fullArithmeticThetaLegalHierarchy time).refine h

/-- Root evaluation recovers the full arithmetic theta phase exactly. -/
theorem evaluateRoot_fullArithmeticThetaLegalHierarchy
    (time : ℝ) :
    evaluateRootPhase
        ((fullArithmeticThetaLegalHierarchy time).finite 0) =
      fullArithmeticThetaPhase time := by
  simp [fullArithmeticThetaLegalHierarchy,
    fullArithmeticThetaPhase]

/--
The reciprocal identity holds as an equality of completed legal Hat
hierarchies, with the multiplier and reciprocal value first combined in the
native scalar coordinate.
-/
theorem fullArithmeticThetaLegalHierarchy_reciprocal
    {time : ℝ}
    (htime : 0 < time) :
    fullArithmeticThetaLegalHierarchy time =
      phaseLegalHierarchy
        (phaseMk
          (arithmeticReciprocalMultiplier time *
            fullArithmeticTheta
              (reciprocalArithmeticTime time))
          0) := by
  unfold fullArithmeticThetaLegalHierarchy
    fullArithmeticThetaPhase
  rw [fullArithmeticTheta_reciprocal htime]

end

end NativeArithmeticThetaReciprocity
end AnalyticEEP
end HatHull
end EEPRH
