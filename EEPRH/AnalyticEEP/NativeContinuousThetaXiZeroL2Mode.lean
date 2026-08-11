import EEPRH.AnalyticEEP.NativeCenteredThetaXiNormalization
import EEPRH.AnalyticEEP.NativeCenteredThetaModeDifferential
import EEPRH.AnalyticEEP.NativeContinuousThetaGraphDomain
import EEPRH.AnalyticEEP.NativeContinuousThetaBilateralSourcePort
import EEPRH.AnalyticEEP.NativeEulerCAPThetaTailGluing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Two-sided decay of the closed Xi-zero theta mode

At a centered Xi zero, the lower and upper theta completions agree.  This
allows the common mode to use the lower primitive at negative logarithmic
scale and the upper primitive at positive logarithmic scale.  The already
proved exponentially weighted integrability of the centered theta kernel
then gives a genuine exponential envelope at both ends.

This file is deliberately prior to any spectral-admission statement.  Its
purpose is to decide the carrier category of the explicit closed mode rather
than assuming that it belongs to an ordinary Hilbert graph or to a rigged
dual.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaXiZeroL2Mode

open Complex Filter MeasureTheory Set
open NativeBilateralThetaCAPSeam
open NativeCenteredThetaXiNormalization
open NativeCenteredThetaModeDifferential
open NativeContinuousThetaBilateralSourcePort
open NativeContinuousThetaGraphDomain
open NativeEulerCAPThetaTailGluing
open NativeHedenmalmThetaGaugeCandidate

noncomputable section

/-- A strictly positive exponential rate stronger than the imaginary part
of the spectral parameter in both directions. -/
def closedThetaTailRate (alpha : ℂ) : ℝ :=
  |alpha.im| + 1

theorem closedThetaTailRate_pos (alpha : ℂ) :
    0 < closedThetaTailRate alpha := by
  unfold closedThetaTailRate
  linarith [abs_nonneg alpha.im]

theorem half_lt_closedThetaTailRate (alpha : ℂ) :
    (1 / 2 : ℝ) < closedThetaTailRate alpha := by
  unfold closedThetaTailRate
  linarith [abs_nonneg alpha.im]

/-- The positive-tail reference density.  Its norm is
`|K(x)| exp(q x)`, where `q = |Im alpha| + 1`. -/
def positiveThetaTailReference (alpha : ℂ) (x : ℝ) : ℂ :=
  centeredThetaMellinDensity
    (-Complex.I * (closedThetaTailRate alpha : ℂ)) x

/-- The negative-tail reference density.  Its norm is
`|K(x)| exp(-q x)`. -/
def negativeThetaTailReference (alpha : ℂ) (x : ℝ) : ℂ :=
  centeredThetaMellinDensity
    (Complex.I * (closedThetaTailRate alpha : ℂ)) x

theorem positiveThetaTailReference_integrable (alpha : ℂ) :
    Integrable (positiveThetaTailReference alpha) := by
  unfold positiveThetaTailReference
  exact integrable_centeredThetaMellinDensity _

theorem negativeThetaTailReference_integrable (alpha : ℂ) :
    Integrable (negativeThetaTailReference alpha) := by
  unfold negativeThetaTailReference
  exact integrable_centeredThetaMellinDensity _

/-- Finite mass of the positive-tail reference density. -/
def positiveThetaTailMass (alpha : ℂ) : ℝ :=
  ∫ x : ℝ in Ioi 0, ‖positiveThetaTailReference alpha x‖

/-- Finite mass of the negative-tail reference density. -/
def negativeThetaTailMass (alpha : ℂ) : ℝ :=
  ∫ x : ℝ in Iic 0, ‖negativeThetaTailReference alpha x‖

theorem positiveThetaTailMass_nonneg (alpha : ℂ) :
    0 ≤ positiveThetaTailMass alpha := by
  unfold positiveThetaTailMass
  exact integral_nonneg fun _ => norm_nonneg _

theorem negativeThetaTailMass_nonneg (alpha : ℂ) :
    0 ≤ negativeThetaTailMass alpha := by
  unfold negativeThetaTailMass
  exact integral_nonneg fun _ => norm_nonneg _

/-- On the positive half-line, the original Mellin density is the positive
reference density times an exponentially decreasing scalar. -/
theorem norm_centeredThetaMellinDensity_eq_positiveReference
    (alpha : ℂ) (x : ℝ) :
    ‖centeredThetaMellinDensity alpha x‖ =
      Real.exp (-(alpha.im + closedThetaTailRate alpha) * x) *
        ‖positiveThetaTailReference alpha x‖ := by
  rw [norm_centeredThetaMellinDensity]
  unfold positiveThetaTailReference
  rw [norm_centeredThetaMellinDensity]
  have him :
      (-Complex.I * (closedThetaTailRate alpha : ℂ)).im =
        -closedThetaTailRate alpha := by
    norm_num
  rw [him]
  have hcancel :
      Real.exp (-closedThetaTailRate alpha * x) *
          Real.exp (closedThetaTailRate alpha * x) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  rw [show -(alpha.im + closedThetaTailRate alpha) * x =
      -alpha.im * x + (-closedThetaTailRate alpha * x) by ring]
  rw [show - -closedThetaTailRate alpha * x =
      closedThetaTailRate alpha * x by ring]
  rw [Real.exp_add]
  calc
    |centeredThetaLogKernel x| * Real.exp (-alpha.im * x) =
        Real.exp (-alpha.im * x) * |centeredThetaLogKernel x| := by ring
    _ = Real.exp (-alpha.im * x) *
        (|centeredThetaLogKernel x| * 1) := by ring
    _ = Real.exp (-alpha.im * x) *
        (|centeredThetaLogKernel x| *
          (Real.exp (-closedThetaTailRate alpha * x) *
            Real.exp (closedThetaTailRate alpha * x))) := by rw [hcancel]
    _ = Real.exp (-alpha.im * x) *
          Real.exp (-closedThetaTailRate alpha * x) *
        (|centeredThetaLogKernel x| *
          Real.exp (closedThetaTailRate alpha * x)) := by ring

/-- On the negative half-line, the original Mellin density is the negative
reference density times the opposite exponentially decreasing scalar. -/
theorem norm_centeredThetaMellinDensity_eq_negativeReference
    (alpha : ℂ) (x : ℝ) :
    ‖centeredThetaMellinDensity alpha x‖ =
      Real.exp ((closedThetaTailRate alpha - alpha.im) * x) *
        ‖negativeThetaTailReference alpha x‖ := by
  rw [norm_centeredThetaMellinDensity]
  unfold negativeThetaTailReference
  rw [norm_centeredThetaMellinDensity]
  have him :
      (Complex.I * (closedThetaTailRate alpha : ℂ)).im =
        closedThetaTailRate alpha := by
    norm_num
  rw [him]
  have hcancel :
      Real.exp (closedThetaTailRate alpha * x) *
          Real.exp (-closedThetaTailRate alpha * x) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  rw [show (closedThetaTailRate alpha - alpha.im) * x =
      -alpha.im * x + closedThetaTailRate alpha * x by ring]
  rw [Real.exp_add]
  calc
    |centeredThetaLogKernel x| * Real.exp (-alpha.im * x) =
        Real.exp (-alpha.im * x) * |centeredThetaLogKernel x| := by ring
    _ = Real.exp (-alpha.im * x) *
        (|centeredThetaLogKernel x| * 1) := by ring
    _ = Real.exp (-alpha.im * x) *
        (|centeredThetaLogKernel x| *
          (Real.exp (closedThetaTailRate alpha * x) *
            Real.exp (-closedThetaTailRate alpha * x))) := by rw [hcancel]
    _ = Real.exp (-alpha.im * x) *
          Real.exp (closedThetaTailRate alpha * x) *
        (|centeredThetaLogKernel x| *
          Real.exp (-closedThetaTailRate alpha * x)) := by ring

theorem alpha_im_add_closedThetaTailRate_pos (alpha : ℂ) :
    0 < alpha.im + closedThetaTailRate alpha := by
  unfold closedThetaTailRate
  linarith [neg_le_abs alpha.im]

theorem closedThetaTailRate_sub_alpha_im_pos (alpha : ℂ) :
    0 < closedThetaTailRate alpha - alpha.im := by
  unfold closedThetaTailRate
  linarith [le_abs_self alpha.im]

/-- The upper primitive has an explicit exponentially weighted tail bound.
The constant is the finite positive-reference mass and is independent of the
cut `x`. -/
theorem norm_centeredThetaUpperPrimitive_le
    (alpha : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖centeredThetaUpperPrimitive alpha x‖ ≤
      Real.exp (-(alpha.im + closedThetaTailRate alpha) * x) *
        positiveThetaTailMass alpha := by
  let c : ℝ :=
    Real.exp (-(alpha.im + closedThetaTailRate alpha) * x)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have horiginal :
      IntegrableOn
        (fun y : ℝ => ‖centeredThetaMellinDensity alpha y‖)
        (Ioi x) :=
    (integrable_centeredThetaMellinDensity alpha).norm.integrableOn
  have href :
      IntegrableOn
        (fun y : ℝ => ‖positiveThetaTailReference alpha y‖)
        (Ioi x) :=
    (positiveThetaTailReference_integrable alpha).norm.integrableOn
  have hscaled :
      IntegrableOn
        (fun y : ℝ => c * ‖positiveThetaTailReference alpha y‖)
        (Ioi x) := by
    exact href.const_mul c
  have hpoint : ∀ y ∈ Ioi x,
      ‖centeredThetaMellinDensity alpha y‖ ≤
        c * ‖positiveThetaTailReference alpha y‖ := by
    intro y hy
    rw [norm_centeredThetaMellinDensity_eq_positiveReference]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp [c]
    apply Real.exp_le_exp.mpr
    have hrate := alpha_im_add_closedThetaTailRate_pos alpha
    exact mul_le_mul_of_nonpos_left (le_of_lt hy) (neg_nonpos.mpr hrate.le)
  have hintegralPoint :
      (∫ y : ℝ in Ioi x,
          ‖centeredThetaMellinDensity alpha y‖) ≤
        ∫ y : ℝ in Ioi x,
          c * ‖positiveThetaTailReference alpha y‖ :=
    setIntegral_mono_on horiginal hscaled measurableSet_Ioi hpoint
  have hrefMono :
      (∫ y : ℝ in Ioi x,
          ‖positiveThetaTailReference alpha y‖) ≤
        positiveThetaTailMass alpha := by
    unfold positiveThetaTailMass
    exact setIntegral_mono_set
      (positiveThetaTailReference_integrable alpha).norm.integrableOn
      (Eventually.of_forall fun y => norm_nonneg _)
      (Ioi_subset_Ioi hx).eventuallyLE
  have hnormIntegral :
      ‖∫ y : ℝ in Ioi x,
          centeredThetaMellinDensity alpha y‖ ≤
        ∫ y : ℝ in Ioi x,
          ‖centeredThetaMellinDensity alpha y‖ :=
    norm_integral_le_integral_norm _
  calc
    ‖centeredThetaUpperPrimitive alpha x‖ =
        ‖∫ y : ℝ in Ioi x,
          centeredThetaMellinDensity alpha y‖ := by
      congr 2
    _ ≤ ∫ y : ℝ in Ioi x,
          ‖centeredThetaMellinDensity alpha y‖ := hnormIntegral
    _ ≤ ∫ y : ℝ in Ioi x,
          c * ‖positiveThetaTailReference alpha y‖ := hintegralPoint
    _ = c * (∫ y : ℝ in Ioi x,
          ‖positiveThetaTailReference alpha y‖) := by
      rw [integral_const_mul]
    _ ≤ c * positiveThetaTailMass alpha :=
      mul_le_mul_of_nonneg_left hrefMono hc
    _ = Real.exp (-(alpha.im + closedThetaTailRate alpha) * x) *
          positiveThetaTailMass alpha := rfl

/-- The upper boundary mode decays at the uniform rate
`q = |Im alpha| + 1`; the dependence on `Im alpha` cancels exactly. -/
theorem norm_centeredThetaUpperMode_le
    (alpha : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖centeredThetaUpperMode alpha x‖ ≤
      Real.exp (-closedThetaTailRate alpha * x) *
        positiveThetaTailMass alpha := by
  rw [centeredThetaUpperMode, norm_mul, norm_neg, Complex.norm_exp]
  have hphase :
      ((-Complex.I * alpha * (x : ℂ)).re) = alpha.im * x := by
    norm_num [Complex.mul_re]
  rw [hphase]
  calc
    Real.exp (alpha.im * x) * ‖centeredThetaUpperPrimitive alpha x‖ ≤
        Real.exp (alpha.im * x) *
          (Real.exp (-(alpha.im + closedThetaTailRate alpha) * x) *
            positiveThetaTailMass alpha) :=
      mul_le_mul_of_nonneg_left
        (norm_centeredThetaUpperPrimitive_le alpha hx)
        (Real.exp_pos _).le
    _ = Real.exp (-closedThetaTailRate alpha * x) *
          positiveThetaTailMass alpha := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 1
      ring

/-- The lower primitive has the corresponding negative-tail bound. -/
theorem norm_centeredThetaLowerPrimitive_le
    (alpha : ℂ) {x : ℝ} (hx : x ≤ 0) :
    ‖centeredThetaLowerPrimitive alpha x‖ ≤
      Real.exp ((closedThetaTailRate alpha - alpha.im) * x) *
        negativeThetaTailMass alpha := by
  let c : ℝ :=
    Real.exp ((closedThetaTailRate alpha - alpha.im) * x)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have horiginal :
      IntegrableOn
        (fun y : ℝ => ‖centeredThetaMellinDensity alpha y‖)
        (Iic x) :=
    (integrable_centeredThetaMellinDensity alpha).norm.integrableOn
  have href :
      IntegrableOn
        (fun y : ℝ => ‖negativeThetaTailReference alpha y‖)
        (Iic x) :=
    (negativeThetaTailReference_integrable alpha).norm.integrableOn
  have hscaled :
      IntegrableOn
        (fun y : ℝ => c * ‖negativeThetaTailReference alpha y‖)
        (Iic x) := by
    exact href.const_mul c
  have hpoint : ∀ y ∈ Iic x,
      ‖centeredThetaMellinDensity alpha y‖ ≤
        c * ‖negativeThetaTailReference alpha y‖ := by
    intro y hy
    rw [norm_centeredThetaMellinDensity_eq_negativeReference]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp [c]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hy
      (closedThetaTailRate_sub_alpha_im_pos alpha).le
  have hintegralPoint :
      (∫ y : ℝ in Iic x,
          ‖centeredThetaMellinDensity alpha y‖) ≤
        ∫ y : ℝ in Iic x,
          c * ‖negativeThetaTailReference alpha y‖ :=
    setIntegral_mono_on horiginal hscaled measurableSet_Iic hpoint
  have hrefMono :
      (∫ y : ℝ in Iic x,
          ‖negativeThetaTailReference alpha y‖) ≤
        negativeThetaTailMass alpha := by
    unfold negativeThetaTailMass
    exact setIntegral_mono_set
      (negativeThetaTailReference_integrable alpha).norm.integrableOn
      (Eventually.of_forall fun y => norm_nonneg _)
      (Iic_subset_Iic.mpr hx).eventuallyLE
  have hnormIntegral :
      ‖∫ y : ℝ in Iic x,
          centeredThetaMellinDensity alpha y‖ ≤
        ∫ y : ℝ in Iic x,
          ‖centeredThetaMellinDensity alpha y‖ :=
    norm_integral_le_integral_norm _
  calc
    ‖centeredThetaLowerPrimitive alpha x‖ =
        ‖∫ y : ℝ in Iic x,
          centeredThetaMellinDensity alpha y‖ := by
      apply congrArg norm
      apply setIntegral_congr_fun measurableSet_Iic
      intro y _
      unfold centeredThetaMellinDensity
      ring
    _ ≤ ∫ y : ℝ in Iic x,
          ‖centeredThetaMellinDensity alpha y‖ := hnormIntegral
    _ ≤ ∫ y : ℝ in Iic x,
          c * ‖negativeThetaTailReference alpha y‖ := hintegralPoint
    _ = c * (∫ y : ℝ in Iic x,
          ‖negativeThetaTailReference alpha y‖) := by
      rw [integral_const_mul]
    _ ≤ c * negativeThetaTailMass alpha :=
      mul_le_mul_of_nonneg_left hrefMono hc
    _ = Real.exp ((closedThetaTailRate alpha - alpha.im) * x) *
          negativeThetaTailMass alpha := rfl

/-- The lower boundary mode decays at the same uniform rate on the negative
half-line. -/
theorem norm_centeredThetaMode_le_of_nonpos
    (alpha : ℂ) {x : ℝ} (hx : x ≤ 0) :
    ‖centeredThetaMode alpha x‖ ≤
      Real.exp (closedThetaTailRate alpha * x) *
        negativeThetaTailMass alpha := by
  rw [centeredThetaMode, norm_mul, Complex.norm_exp]
  have hphase :
      ((-Complex.I * alpha * (x : ℂ)).re) = alpha.im * x := by
    norm_num [Complex.mul_re]
  rw [hphase]
  calc
    Real.exp (alpha.im * x) * ‖centeredThetaLowerPrimitive alpha x‖ ≤
        Real.exp (alpha.im * x) *
          (Real.exp ((closedThetaTailRate alpha - alpha.im) * x) *
            negativeThetaTailMass alpha) :=
      mul_le_mul_of_nonneg_left
        (norm_centeredThetaLowerPrimitive_le alpha hx)
        (Real.exp_pos _).le
    _ = Real.exp (closedThetaTailRate alpha * x) *
          negativeThetaTailMass alpha := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 1
      ring

/-- At a centered Xi zero, the common bilateral mode inherits the upper-tail
envelope on the positive half-line. -/
theorem norm_centeredThetaMode_le_of_nonneg_of_centeredXi
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖centeredThetaMode alpha x‖ ≤
      Real.exp (-closedThetaTailRate alpha * x) *
        positiveThetaTailMass alpha := by
  have hseam : bilateralThetaSourceReturnSeam 0 alpha x = 0 :=
    bilateralThetaSourceReturnSeam_eq_zero_of_centeredXi
      0 alpha x hzero
  have hglue :
      centeredThetaMode alpha x = centeredThetaUpperMode alpha x :=
    (bilateralThetaSourceReturnSeam_eq_zero_iff 0 alpha x).mp hseam
  rw [hglue]
  exact norm_centeredThetaUpperMode_le alpha hx

/-- The explicit lower theta mode is continuous for every parameter. -/
theorem continuous_centeredThetaMode (alpha : ℂ) :
    Continuous (centeredThetaMode alpha) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (hasDerivAt_centeredThetaMode alpha x).continuousAt

/-- At a centered Xi zero, the squared norm is integrable on the positive
half-line by the glued upper-tail formula. -/
theorem integrableOn_sq_norm_centeredThetaMode_Ioi_of_centeredXi
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    IntegrableOn (fun x : ℝ => ‖centeredThetaMode alpha x‖ ^ 2)
      (Ioi 0) := by
  let q := closedThetaTailRate alpha
  let mass := positiveThetaTailMass alpha
  let envelope : ℝ → ℝ := fun x =>
    mass ^ 2 * Real.exp ((-2 * q) * x)
  have hq : 0 < q := closedThetaTailRate_pos alpha
  have henvelope : IntegrableOn envelope (Ioi 0) := by
    have hexp : IntegrableOn
        (fun x : ℝ => Real.exp ((-2 * q) * x)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    exact hexp.const_mul (mass ^ 2)
  have hmeas :
      AEStronglyMeasurable
        (fun x : ℝ => ‖centeredThetaMode alpha x‖ ^ 2)
        (volume.restrict (Ioi 0)) := by
    exact ((continuous_centeredThetaMode alpha).norm.pow 2).aestronglyMeasurable
  apply Integrable.mono_nonneg henvelope hmeas
  · exact Eventually.of_forall fun x => sq_nonneg _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hbound :=
      norm_centeredThetaMode_le_of_nonneg_of_centeredXi
        alpha hzero (le_of_lt hx)
    have hmass : 0 ≤ mass := positiveThetaTailMass_nonneg alpha
    have hexp : 0 ≤ Real.exp (-q * x) := (Real.exp_pos _).le
    dsimp [envelope]
    have hsquare :
        ‖centeredThetaMode alpha x‖ ^ 2 ≤
          (Real.exp (-q * x) * mass) ^ 2 := by
      nlinarith [norm_nonneg (centeredThetaMode alpha x)]
    calc
      ‖centeredThetaMode alpha x‖ ^ 2 ≤
          (Real.exp (-q * x) * mass) ^ 2 := hsquare
      _ = mass ^ 2 * Real.exp ((-2 * q) * x) := by
        rw [mul_pow]
        have hexpEq :
            Real.exp (-q * x) ^ 2 = Real.exp ((-2 * q) * x) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        rw [hexpEq]
        ring

/-- The squared norm is integrable on the negative half-line from the lower
boundary formula, without using the zero condition. -/
theorem integrableOn_sq_norm_centeredThetaMode_Iic
    (alpha : ℂ) :
    IntegrableOn (fun x : ℝ => ‖centeredThetaMode alpha x‖ ^ 2)
      (Iic 0) := by
  let q := closedThetaTailRate alpha
  let mass := negativeThetaTailMass alpha
  let envelope : ℝ → ℝ := fun x =>
    mass ^ 2 * Real.exp ((2 * q) * x)
  have hq : 0 < q := closedThetaTailRate_pos alpha
  have henvelope : IntegrableOn envelope (Iic 0) := by
    have hexp : IntegrableOn
        (fun x : ℝ => Real.exp ((2 * q) * x)) (Iic 0) :=
      integrableOn_exp_mul_Iic (by linarith) 0
    exact hexp.const_mul (mass ^ 2)
  have hmeas :
      AEStronglyMeasurable
        (fun x : ℝ => ‖centeredThetaMode alpha x‖ ^ 2)
        (volume.restrict (Iic 0)) := by
    exact ((continuous_centeredThetaMode alpha).norm.pow 2).aestronglyMeasurable
  apply Integrable.mono_nonneg henvelope hmeas
  · exact Eventually.of_forall fun x => sq_nonneg _
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hbound := norm_centeredThetaMode_le_of_nonpos alpha hx
    have hmass : 0 ≤ mass := negativeThetaTailMass_nonneg alpha
    have hexp : 0 ≤ Real.exp (q * x) := (Real.exp_pos _).le
    dsimp [envelope]
    have hsquare :
        ‖centeredThetaMode alpha x‖ ^ 2 ≤
          (Real.exp (q * x) * mass) ^ 2 := by
      nlinarith [norm_nonneg (centeredThetaMode alpha x)]
    calc
      ‖centeredThetaMode alpha x‖ ^ 2 ≤
          (Real.exp (q * x) * mass) ^ 2 := hsquare
      _ = mass ^ 2 * Real.exp ((2 * q) * x) := by
        rw [mul_pow]
        have hexpEq :
            Real.exp (q * x) ^ 2 = Real.exp ((2 * q) * x) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        rw [hexpEq]
        ring

/-- A closed centered-Xi theta mode is an ordinary square-integrable
function.  Thus this explicit mode does not require a rigged-Hilbert carrier
merely to exist as a vector; the remaining issue is its source-extended
operator relation. -/
theorem integrable_sq_norm_centeredThetaMode_of_centeredXi
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    Integrable (fun x : ℝ => ‖centeredThetaMode alpha x‖ ^ 2) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    integrableOn_union]
  exact ⟨integrableOn_sq_norm_centeredThetaMode_Iic alpha,
    integrableOn_sq_norm_centeredThetaMode_Ioi_of_centeredXi alpha hzero⟩

/-- Final carrier classification: every closed centered-Xi mode belongs to
`L²(ℝ, ℂ)`. -/
theorem memLp_two_centeredThetaMode_of_centeredXi
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    MemLp (centeredThetaMode alpha) 2 (volume : Measure ℝ) := by
  apply (memLp_two_iff_integrable_sq_norm
    (continuous_centeredThetaMode alpha).aestronglyMeasurable).2
  exact integrable_sq_norm_centeredThetaMode_of_centeredXi alpha hzero

/-- The concrete `L²` representative of the glued mode. -/
def centeredThetaModeLp
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_centeredThetaMode_of_centeredXi alpha hzero).toLp
    (centeredThetaMode alpha)

/-- The `L²` representative is nonzero.  Continuity is important here:
it upgrades equality almost everywhere back to equality of the explicit
pointwise theta profile. -/
theorem centeredThetaModeLp_ne_zero
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    centeredThetaModeLp alpha hzero ≠ 0 := by
  intro hzeroLp
  have haeToLp :
      centeredThetaModeLp alpha hzero =ᵐ[volume]
        centeredThetaMode alpha :=
    (memLp_two_centeredThetaMode_of_centeredXi alpha hzero).coeFn_toLp
  have haeZero :
      centeredThetaMode alpha =ᵐ[(volume : Measure ℝ)] 0 := by
    rw [hzeroLp] at haeToLp
    exact haeToLp.symm.trans (Lp.coeFn_zero ℂ 2 volume)
  have hpointwise : centeredThetaMode alpha = 0 :=
    (Continuous.ae_eq_iff_eq (volume : Measure ℝ)
      (continuous_centeredThetaMode alpha) continuous_const).mp haeZero
  exact centeredThetaMode_ne_zero alpha hpointwise

end

end NativeContinuousThetaXiZeroL2Mode
end AnalyticEEP
end HatHull
end EEPRH
