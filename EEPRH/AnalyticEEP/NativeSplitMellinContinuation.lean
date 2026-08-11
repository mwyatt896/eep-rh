import EEPRH.AnalyticEEP.NativeArithmeticThetaReciprocity
import EEPRH.AnalyticEEP.NativePhaseRationalReservoir
import EEPRH.AnalyticEEP.NativeSpectralThetaMellinBridge
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The native split Mellin continuation formula

This file carries out the algebraic step which follows reciprocal Poisson
summation.  Heat time is normalized as `t = π a`, so the self-dual point is
`a = 1`.  If

`ψ(a) = Θ(π a) - 1`,

then the already proved reciprocal law says

`ψ(a) = a⁻¹⸍² ψ(a⁻¹) + a⁻¹⸍² - 1`.

Consequently the Mellin density on `0 < a < 1` is exactly the inverted
critical reflection of the density on `a > 1`, plus two elementary neutral
reservoir densities.  Their integrals are

`2 / (s - 1) - 2 / s`.

We represent reciprocal phase values directly in the faithful native
two-coordinate carrier; no field structure is silently imposed on the
four-coordinate EEP.  The resulting split expression has an exact
`s ↦ 1 - s` reflection law.

This is the rigorous split formula.  It does not claim holomorphy, a
determinant interpretation, an identification with Xi, or RH.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeSplitMellinContinuation

open scoped BigOperators Topology QuadraticAlgebra
open Filter MeasureTheory Set
open NativeSpectralEulerHalfPlane
open NativeSpectralGammaEEP
open NativeSpectralThetaMellinBridge
open NativeRenormalizedEulerThetaBridge
open NativeArithmeticThetaReciprocity
open NativePhaseRationalReservoir
open NativePositiveRealEuler

noncomputable section

/-! ## Normalized spectral Mellin densities -/

/--
The nonconstant theta Mellin density after setting native heat time to
`π a`.
-/
def normalizedThetaMellinDensity
    (σ τ scale : ℝ) :
    PhaseScalar :=
  realToPhaseHom
      (scale ^ (σ / 2 - 1) *
        renormalizedArithmeticTheta (Real.pi * scale)) *
    nativePhaseRotation ((τ / 2) * Real.log scale)

/-- Critical reflection on native spectral parameters. -/
def reflectedSigma (σ : ℝ) : ℝ :=
  1 - σ

/--
The Jacobian-weighted inverted density.  This is the density obtained from
the reflected large-time channel by the change of variables `u = a⁻¹`.
-/
def invertedReflectedDensity
    (σ τ scale : ℝ) :
    PhaseScalar :=
  realToPhaseHom (scale ^ (-2 : ℝ)) *
    normalizedThetaMellinDensity
      (reflectedSigma σ) (-τ) scale⁻¹

/--
The neutral reservoir density created by deleting the constant theta mode.
-/
def neutralReservoirDensity
    (σ τ scale : ℝ) :
    PhaseScalar :=
  realToPhaseHom
      (scale ^ ((σ - 1) / 2 - 1)) *
      nativePhaseRotation ((τ / 2) * Real.log scale) -
    realToPhaseHom
      (scale ^ (σ / 2 - 1)) *
      nativePhaseRotation ((τ / 2) * Real.log scale)

/--
Exact small-time reciprocal decomposition in native phase coordinates.

This is the pointwise theorem underlying the split Mellin continuation.  It
uses only the proved Hat theta reciprocity and elementary positive-real
power laws.
-/
theorem normalizedThetaMellinDensity_small_time
    {σ τ scale : ℝ}
    (hscale : 0 < scale) :
    normalizedThetaMellinDensity σ τ scale =
      invertedReflectedDensity σ τ scale +
        neutralReservoirDensity σ τ scale := by
  have htheta :=
    renormalizedArithmeticTheta_pi_mul_reciprocal_with_reservoir
      hscale
  have hlogInv :
      Real.log scale⁻¹ = -Real.log scale := by
    rw [Real.log_inv]
  have hinvRpow (exponent : ℝ) :
      scale⁻¹ ^ exponent = scale ^ (-exponent) := by
    rw [Real.inv_rpow hscale.le, Real.rpow_neg hscale.le]
  have hsqrt :
      1 / scale ^ (1 / 2 : ℝ) =
        scale ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, Real.rpow_neg hscale.le]
  have hleftPower :
      scale ^ (-1 + σ * (1 / 2)) *
          scale ^ ((-1 / 2 : ℝ)) =
        scale ^ (-3 / 2 + σ * (1 / 2)) := by
    rw [← Real.rpow_add hscale]
    congr 1
    ring
  have hrightPower :
      scale ^ (-2 : ℝ) *
          scale ^ (1 / 2 + σ * (1 / 2)) =
        scale ^ (-3 / 2 + σ * (1 / 2)) := by
    rw [← Real.rpow_add hscale]
    congr 1
    ring
  have hleftTheta :
      scale ^ (-1 + σ * (1 / 2)) *
          (scale ^ ((-1 / 2 : ℝ)) *
            renormalizedArithmeticTheta (Real.pi * scale⁻¹)) =
        scale ^ (-3 / 2 + σ * (1 / 2)) *
          renormalizedArithmeticTheta (Real.pi * scale⁻¹) := by
    rw [← mul_assoc, hleftPower]
  have hrightTheta :
      renormalizedArithmeticTheta (Real.pi * scale⁻¹) *
          scale ^ (-2 : ℝ) *
          scale ^ (1 / 2 + σ * (1 / 2)) =
        renormalizedArithmeticTheta (Real.pi * scale⁻¹) *
          scale ^ (-3 / 2 + σ * (1 / 2)) := by
    rw [mul_assoc, hrightPower]
  unfold normalizedThetaMellinDensity
    invertedReflectedDensity neutralReservoirDensity reflectedSigma
  simp only [normalizedThetaMellinDensity]
  rw [htheta, hlogInv, hsqrt]
  rw [show Real.pi * scale⁻¹ = Real.pi / scale by
    rw [div_eq_mul_inv]]
  simp only [map_mul, map_add, map_sub,
    realToPhaseHom_apply, nativePhaseRotation,
    phaseMk_mul, phaseMk_add, phaseMk_neg,
    phaseRe_mk, phaseIm_mk]
  rw [hinvRpow]
  simp only [zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  rw [show
      -τ / 2 * (-Real.log scale) =
        τ / 2 * Real.log scale by ring]
  ring_nf
  simp only [phaseMk_mul, phaseRe_mk, phaseIm_mk,
    zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  rw [hleftPower, hleftTheta, hrightTheta]
  congr 1 <;> ring

/-! ## Native inversion transport -/

/--
The exact inversion substitution on the positive half-line.  This is the
measure-theoretic form of `u = a⁻¹`; no integrability premise is needed
because `integral_comp_rpow_Ioi` already states the Bochner identity with
Mathlib's totalized integral.
-/
theorem integral_inverse_transport
    (f : ℝ → PhaseScalar) :
    (∫ scale : ℝ in Ioo (0 : ℝ) 1,
      (scale ^ (-2 : ℝ)) • f scale⁻¹) =
        ∫ scale : ℝ in Ioi (1 : ℝ), f scale := by
  have h :=
    integral_comp_rpow_Ioi
      ((Ioi (1 : ℝ)).indicator f)
      (p := (-1 : ℝ)) (by norm_num)
  have hright :
      Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := by
    ext scale
    simp only [mem_inter_iff, mem_Ioi]
    constructor
    · exact fun hscale => hscale.2
    · intro hscale
      exact ⟨lt_trans (by norm_num) hscale, hscale⟩
  rw [setIntegral_indicator measurableSet_Ioi, hright] at h
  have hleft :
      (∫ scale : ℝ in Ioi (0 : ℝ),
        (|(-1 : ℝ)| *
            scale ^ ((-1 : ℝ) - 1)) •
          (Ioi (1 : ℝ)).indicator f
            (scale ^ (-1 : ℝ))) =
        ∫ scale : ℝ in Ioo (0 : ℝ) 1,
          (scale ^ (-2 : ℝ)) • f scale⁻¹ := by
    rw [← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with scale
    by_cases hscale : 0 < scale
    · have hrpow :
          scale ^ (-1 : ℝ) = scale⁻¹ := by
        simp [Real.rpow_neg_one]
      have hcoefficient :
          |(-1 : ℝ)| *
              scale ^ ((-1 : ℝ) - 1) =
            scale ^ (-2 : ℝ) := by
        norm_num
      rw [Set.indicator_of_mem
          (show scale ∈ Ioi (0 : ℝ) from hscale),
        hcoefficient, hrpow]
      by_cases hone : scale < 1
      · have hinverse :
            1 < scale⁻¹ :=
          (one_lt_inv₀ hscale).2 hone
        rw [Set.indicator_of_mem
            (show scale⁻¹ ∈ Ioi (1 : ℝ) from
              hinverse) f,
          Set.indicator_of_mem
            (show scale ∈ Ioo (0 : ℝ) 1 from
              ⟨hscale, hone⟩)]
      · have hinverse :
            ¬ 1 < scale⁻¹ := by
          rw [not_lt]
          exact
            (inv_le_one₀ hscale).2
              (le_of_not_gt hone)
        rw [Set.indicator_of_notMem
            (show scale⁻¹ ∉ Ioi (1 : ℝ) from
              hinverse) f,
          Set.indicator_of_notMem
            (show scale ∉ Ioo (0 : ℝ) 1 from
              fun hmem => hone hmem.2)]
        simp
    · rw [Set.indicator_of_notMem
          (show scale ∉ Ioi (0 : ℝ) from hscale),
        Set.indicator_of_notMem
          (show scale ∉ Ioo (0 : ℝ) 1 from
            fun hmem => hscale hmem.1)]
  rw [← h, hleft]

/--
The inverted reflected theta channel on the small interval is exactly the
ordinary reflected channel after the self-dual point.
-/
theorem integral_invertedReflectedDensity
    (σ τ : ℝ) :
    (∫ scale : ℝ in Ioc (0 : ℝ) 1,
      invertedReflectedDensity σ τ scale) =
        ∫ scale : ℝ in Ioi (1 : ℝ),
          normalizedThetaMellinDensity
            (reflectedSigma σ) (-τ) scale := by
  rw [integral_Ioc_eq_integral_Ioo]
  calc
    (∫ scale : ℝ in Ioo (0 : ℝ) 1,
      invertedReflectedDensity σ τ scale) =
        ∫ scale : ℝ in Ioo (0 : ℝ) 1,
          (scale ^ (-2 : ℝ)) •
            normalizedThetaMellinDensity
              (reflectedSigma σ) (-τ) scale⁻¹ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro scale _
      unfold invertedReflectedDensity
      change
        realToPhaseHom (scale ^ (-2 : ℝ)) *
            normalizedThetaMellinDensity
              (reflectedSigma σ) (-τ) scale⁻¹ =
          (scale ^ (-2 : ℝ)) •
            normalizedThetaMellinDensity
              (reflectedSigma σ) (-τ) scale⁻¹
      rw [real_smul_phase_eq_mul]
    _ = _ :=
      integral_inverse_transport
        (normalizedThetaMellinDensity
          (reflectedSigma σ) (-τ))

/-! ## Large-time integrability -/

/-- The positive-real outer Mellin density used as a native majorant. -/
def realOuterThetaMellinDensity
    (σ time : ℝ) :
    ℝ :=
  time ^ (σ / 2 - 1) *
    renormalizedArithmeticTheta time

/--
The positive-real outer density is integrable on its unconditional
half-plane.  The existing exact integral is strictly positive, hence cannot
be Mathlib's default value for a nonintegrable function.
-/
theorem realOuterThetaMellinDensity_integrableOn
    {σ : ℝ}
    (hσ : 1 < σ) :
    IntegrableOn
      (realOuterThetaMellinDensity σ)
      (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  change
    (∫ time : ℝ in Ioi 0,
      time ^ (σ / 2 - 1) *
        renormalizedArithmeticTheta time) ≠ 0
  rw [integral_renormalizedArithmeticTheta_eq_nativeGammaEuler hσ]
  exact ne_of_gt
    (mul_pos
      (mul_pos (by norm_num)
        (nativeRealGamma_pos
          (by linarith : 0 < σ / 2)))
      (realAllPrimeEulerValue_pos hσ))

/--
The phase-aware outer density is integrable on `σ > 1`.
-/
theorem spectralOuterThetaMellinDensity_integrableOn
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    IntegrableOn
      (renormalizedSpectralThetaMellin σ τ)
      (Ioi 0) := by
  have hreal :=
    realOuterThetaMellinDensity_integrableOn hσ
  have hmeas :
      AEStronglyMeasurable
        (renormalizedSpectralThetaMellin σ τ)
        (volume.restrict (Ioi 0)) := by
    have hre :
        AEStronglyMeasurable
          (fun time : ℝ =>
            realOuterThetaMellinDensity σ time *
              Real.cos ((τ / 2) * Real.log time))
          (volume.restrict (Ioi 0)) :=
      hreal.aestronglyMeasurable.mul
        ((Real.continuous_cos.measurable.comp
          (measurable_const.mul Real.measurable_log)).aestronglyMeasurable)
    have him :
        AEStronglyMeasurable
          (fun time : ℝ =>
            realOuterThetaMellinDensity σ time *
              Real.sin ((τ / 2) * Real.log time))
          (volume.restrict (Ioi 0)) :=
      hreal.aestronglyMeasurable.mul
        ((Real.continuous_sin.measurable.comp
          (measurable_const.mul Real.measurable_log)).aestronglyMeasurable)
    have hpair := hre.prodMk him
    have hlp :
        AEStronglyMeasurable
          (fun time : ℝ =>
            WithLp.toLp 1
              (realOuterThetaMellinDensity σ time *
                  Real.cos ((τ / 2) * Real.log time),
                realOuterThetaMellinDensity σ time *
                  Real.sin ((τ / 2) * Real.log time)))
          (volume.restrict (Ioi 0)) :=
      (WithLp.prod_continuous_toLp 1 ℝ ℝ).comp_aestronglyMeasurable
        hpair
    rw [show
      renormalizedSpectralThetaMellin σ τ =
        fun time =>
          phaseIsometryEquivPair.symm
            (WithLp.toLp 1
              (realOuterThetaMellinDensity σ time *
                  Real.cos ((τ / 2) * Real.log time),
                realOuterThetaMellinDensity σ time *
                  Real.sin ((τ / 2) * Real.log time))) by
      funext time
      simp only [renormalizedSpectralThetaMellin,
        realOuterThetaMellinDensity, realToPhaseHom_apply,
        nativePhaseRotation, phaseMk_mul, phaseRe_mk,
        phaseIm_mk, zero_mul, sub_zero, zero_add, add_zero]
      rfl]
    exact
      phaseIsometryEquivPair.symm.continuous
        |>.comp_aestronglyMeasurable hlp
  apply hreal.const_mul 2 |>.mono' hmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with time htime
  calc
    ‖renormalizedSpectralThetaMellin σ τ time‖ ≤
        ‖realToPhaseHom
            (realOuterThetaMellinDensity σ time)‖ *
          ‖nativePhaseRotation
            ((τ / 2) * Real.log time)‖ := by
      unfold renormalizedSpectralThetaMellin
        realOuterThetaMellinDensity
      exact norm_mul_le _ _
    _ ≤
        realOuterThetaMellinDensity σ time * 2 := by
      apply mul_le_mul
      · rw [norm_realToPhase, Real.norm_eq_abs,
          abs_of_nonneg]
        exact mul_nonneg
          (Real.rpow_nonneg htime.le _)
          (le_of_lt
            (renormalizedArithmeticTheta_pos htime))
      · exact norm_nativePhaseRotation_le_two _
      · exact norm_nonneg _
      · exact mul_nonneg
          (Real.rpow_nonneg htime.le _)
          (le_of_lt
            (renormalizedArithmeticTheta_pos htime))
    _ = 2 * realOuterThetaMellinDensity σ time := by
      ring

/-- Positive-real normalized density at the self-dual coordinate. -/
def normalizedRealThetaMellinDensity
    (σ scale : ℝ) :
    ℝ :=
  scale ^ (σ / 2 - 1) *
    renormalizedArithmeticTheta (Real.pi * scale)

/-- Normalized phase density is integrable on `σ > 1`. -/
theorem normalizedThetaMellinDensity_integrableOn_outer
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    IntegrableOn
      (normalizedThetaMellinDensity σ τ)
      (Ioi 0) := by
  have hcomp :
      IntegrableOn
        (fun scale : ℝ =>
          renormalizedSpectralThetaMellin
            σ τ (Real.pi * scale))
        (Ioi 0) := by
    exact
      (integrableOn_Ioi_comp_mul_left_iff
        (renormalizedSpectralThetaMellin σ τ)
        0 Real.pi_pos).2
        (by
          simpa only [mul_zero] using
            (spectralOuterThetaMellinDensity_integrableOn
              (σ := σ) (τ := τ) hσ))
  let factor : PhaseScalar :=
    (realToPhaseHom
      (Real.pi ^ (σ / 2 - 1)) *
      nativePhaseRotation
        ((τ / 2) * Real.log Real.pi))⁻¹
  have hmapped :
      IntegrableOn
        (fun scale : ℝ =>
          phaseMulLeftCLM factor
            (renormalizedSpectralThetaMellin
              σ τ (Real.pi * scale)))
        (Ioi 0) :=
    (phaseMulLeftCLM factor).integrable_comp hcomp
  refine hmapped.congr_fun ?_ measurableSet_Ioi
  intro scale hscale
  have hmulRpow :
      (Real.pi * scale) ^ (σ / 2 - 1) =
        Real.pi ^ (σ / 2 - 1) *
          scale ^ (σ / 2 - 1) :=
    Real.mul_rpow Real.pi_pos.le hscale.le
  have hlog :
      Real.log (Real.pi * scale) =
        Real.log Real.pi + Real.log scale :=
    Real.log_mul Real.pi_ne_zero hscale.ne'
  have hfactorNe :
      realToPhaseHom
          (Real.pi ^ (σ / 2 - 1)) *
          nativePhaseRotation
            ((τ / 2) * Real.log Real.pi) ≠ 0 := by
    apply mul_ne_zero
    · intro hzero
      have hre := congrArg phaseRe hzero
      simp only [realToPhaseHom_apply, phaseRe_mk,
        phaseRe_zero] at hre
      exact (Real.rpow_pos_of_pos Real.pi_pos _).ne' hre
    · intro hzero
      have hre := congrArg phaseRe hzero
      have him := congrArg phaseIm hzero
      simp only [nativePhaseRotation, phaseRe_mk,
        phaseIm_mk, phaseRe_zero] at hre
      simp only [nativePhaseRotation, phaseRe_mk,
        phaseIm_mk, phaseIm_zero] at him
      nlinarith [Real.cos_sq_add_sin_sq
        ((τ / 2) * Real.log Real.pi)]
  have hscaled :
      renormalizedSpectralThetaMellin
          σ τ (Real.pi * scale) =
        (realToPhaseHom
            (Real.pi ^ (σ / 2 - 1)) *
          nativePhaseRotation
            ((τ / 2) * Real.log Real.pi)) *
          normalizedThetaMellinDensity σ τ scale := by
    unfold normalizedThetaMellinDensity
      renormalizedSpectralThetaMellin
    rw [hmulRpow, hlog,
      show
        τ / 2 *
            (Real.log Real.pi + Real.log scale) =
          τ / 2 * Real.log Real.pi +
            τ / 2 * Real.log scale by ring,
      nativePhaseRotation_add, map_mul]
    simp only [map_mul]
    ring
  change
    phaseMulLeftCLM factor
        (renormalizedSpectralThetaMellin
          σ τ (Real.pi * scale)) =
      normalizedThetaMellinDensity σ τ scale
  rw [phaseMulLeftCLM_apply, hscaled]
  change
    (realToPhaseHom
          (Real.pi ^ (σ / 2 - 1)) *
        nativePhaseRotation
          ((τ / 2) * Real.log Real.pi))⁻¹ *
        ((realToPhaseHom
              (Real.pi ^ (σ / 2 - 1)) *
            nativePhaseRotation
              ((τ / 2) * Real.log Real.pi)) *
          normalizedThetaMellinDensity σ τ scale) =
      normalizedThetaMellinDensity σ τ scale
  rw [← mul_assoc, inv_mul_cancel₀ hfactorNe, one_mul]

/--
After the self-dual point the normalized phase density is integrable for
every real spectral parameter.  Exponential theta decay absorbs every
fixed real Mellin power.
-/
theorem normalizedThetaMellinDensity_integrableOn_large
    (σ τ : ℝ) :
    IntegrableOn
      (normalizedThetaMellinDensity σ τ)
      (Ioi 1) := by
  let exponent : ℝ := σ / 2 - 1
  let majorExponent : ℝ := |exponent| + 1
  let majorSigma : ℝ := 2 * (majorExponent + 1)
  have hmajorSigma : 1 < majorSigma := by
    dsimp [majorSigma, majorExponent]
    nlinarith [abs_nonneg exponent]
  have hmajor :
      IntegrableOn
        (normalizedThetaMellinDensity majorSigma τ)
        (Ioi 1) :=
    (normalizedThetaMellinDensity_integrableOn_outer
      (τ := τ) hmajorSigma).mono_set
      (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have hexponent :
      exponent ≤ majorExponent := by
    dsimp [majorExponent]
    linarith [le_abs_self exponent]
  let scalar : ℝ → ℝ :=
    fun scale => scale ^ (exponent - majorExponent)
  have hscalarMeas :
      AEStronglyMeasurable scalar
        (volume.restrict (Ioi 1)) := by
    apply ContinuousOn.aestronglyMeasurable
      (s := Ioi (1 : ℝ)) _ measurableSet_Ioi
    intro scale hscale
    dsimp [scalar]
    exact
      (continuousAt_id.rpow_const
        (Or.inl
          (ne_of_gt (lt_trans (by norm_num) hscale)))).continuousWithinAt
  have hpoint :
      ∀ scale ∈ Ioi (1 : ℝ),
        normalizedThetaMellinDensity σ τ scale =
          scalar scale •
            normalizedThetaMellinDensity
              majorSigma τ scale := by
    intro scale hscale
    have hscalePos : 0 < scale :=
      lt_trans (by norm_num) hscale
    have hmajorEq :
        majorSigma / 2 - 1 = majorExponent := by
      dsimp [majorSigma]
      ring
    have hpower :
        scale ^ (exponent - majorExponent) *
            scale ^ (majorSigma / 2 - 1) =
          scale ^ (σ / 2 - 1) := by
      rw [hmajorEq, ← Real.rpow_add hscalePos]
      congr 1
      dsimp [exponent]
      ring
    unfold scalar normalizedThetaMellinDensity
    rw [real_smul_phase_eq_mul]
    rw [← mul_assoc, ← map_mul, ← mul_assoc, hpower]
  have htargetMeas :
      AEStronglyMeasurable
        (normalizedThetaMellinDensity σ τ)
        (volume.restrict (Ioi 1)) := by
    have hsmul :=
      hscalarMeas.smul hmajor.aestronglyMeasurable
    refine hsmul.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with scale hscale
    exact (hpoint scale hscale).symm
  refine hmajor.norm.mono' htargetMeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi]
    with scale hscale
  rw [hpoint scale hscale, norm_smul, Real.norm_eq_abs]
  have hscaleOne : 1 ≤ scale := le_of_lt hscale
  have hscalarNonneg :
      0 ≤ scalar scale :=
    Real.rpow_nonneg (le_trans (by norm_num) hscaleOne) _
  rw [abs_of_nonneg hscalarNonneg]
  apply mul_le_of_le_one_left (norm_nonneg _)
  dsimp [scalar]
  calc
    scale ^ (exponent - majorExponent) ≤
        scale ^ (0 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hscaleOne
      linarith
    _ = 1 := by simp

/-! ## The split expression and its exact reflection -/

/--
The large-time paired density.  Both summands are evaluated only after the
self-dual scale.
-/
def pairedLargeTimeDensity
    (σ τ scale : ℝ) :
    PhaseScalar :=
  normalizedThetaMellinDensity σ τ scale +
    normalizedThetaMellinDensity
      (reflectedSigma σ) (-τ) scale

/-- The paired reflected large-time density is integrable everywhere. -/
theorem pairedLargeTimeDensity_integrableOn
    (σ τ : ℝ) :
    IntegrableOn
      (pairedLargeTimeDensity σ τ)
      (Ioi 1) :=
  (normalizedThetaMellinDensity_integrableOn_large σ τ).add
    (normalizedThetaMellinDensity_integrableOn_large
      (reflectedSigma σ) (-τ))

/-- The paired large-time density is fixed by critical reflection. -/
theorem pairedLargeTimeDensity_reflection
    (σ τ scale : ℝ) :
    pairedLargeTimeDensity (reflectedSigma σ) (-τ) scale =
      pairedLargeTimeDensity σ τ scale := by
  unfold pairedLargeTimeDensity reflectedSigma
  ring_nf

/--
The explicit neutral reservoir obtained by integrating the two deleted
constant-mode densities.
-/
def neutralPoleReservoir
    (σ τ : ℝ) :
    PhaseScalar :=
  nativeThetaRawNeutralReservoir σ τ

/-- The explicit neutral pole reservoir has exact critical reflection. -/
theorem neutralPoleReservoir_reflection
    (σ τ : ℝ) :
    neutralPoleReservoir (reflectedSigma σ) (-τ) =
      neutralPoleReservoir σ τ := by
  exact nativeThetaRawNeutralReservoir_reflect σ τ

/--
The native split Mellin expression.

The set integral is taken only over `a > 1`; the two singular contributions
from the neutral channel are recorded explicitly.
-/
def splitMellinContinuation
    (σ τ : ℝ) :
    PhaseScalar :=
  (∫ scale : ℝ in Ioi 1,
    pairedLargeTimeDensity σ τ scale) +
    neutralPoleReservoir σ τ

/--
The split expression has an exact critical reflection law.  This algebraic
identity does not depend on a holomorphy claim.
-/
theorem splitMellinContinuation_reflection
    (σ τ : ℝ) :
    splitMellinContinuation (reflectedSigma σ) (-τ) =
      splitMellinContinuation σ τ := by
  unfold splitMellinContinuation
  rw [neutralPoleReservoir_reflection]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro scale _
  exact pairedLargeTimeDensity_reflection σ τ scale

/-! ## Exact outer-domain boundary -/

/--
The remaining outer-agreement obligation is exactly the normalized
small-time integral identity.  Once that identity is supplied, the ordinary
outer Mellin integral is the split continuation.

Keeping this implication explicit prevents the desired continuation from
being inserted as a definition.
-/
theorem outerMellin_eq_split_of_small_time_identity
    {σ τ : ℝ}
    (hsmallIntegrable :
      IntegrableOn
        (normalizedThetaMellinDensity σ τ)
        (Ioc 0 1))
    (hlarge :
      IntegrableOn
        (normalizedThetaMellinDensity σ τ)
        (Ioi 1))
    (hreflected :
      IntegrableOn
        (normalizedThetaMellinDensity
          (reflectedSigma σ) (-τ))
        (Ioi 1))
    (hsmall :
      (∫ scale : ℝ in Ioc 0 1,
        normalizedThetaMellinDensity σ τ scale) =
        (∫ scale : ℝ in Ioi 1,
          normalizedThetaMellinDensity
            (reflectedSigma σ) (-τ) scale) +
          neutralPoleReservoir σ τ) :
    (∫ scale : ℝ in Ioi 0,
      normalizedThetaMellinDensity σ τ scale) =
      splitMellinContinuation σ τ := by
  have hset :
      Ioi (0 : ℝ) =
        Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
    ext scale
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro h
      rcases le_or_gt scale 1 with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr hgt
    · rintro (h | h)
      · exact h.1
      · linarith
  rw [hset, setIntegral_union
    (s := Ioc (0 : ℝ) 1)
    (t := Ioi (1 : ℝ))
    (f := normalizedThetaMellinDensity σ τ)
    (Ioc_disjoint_Ioi_same)
    measurableSet_Ioi
    hsmallIntegrable
    hlarge]
  · rw [hsmall]
    unfold splitMellinContinuation pairedLargeTimeDensity
    rw [integral_add]
    · abel
    · exact hlarge
    · exact hreflected

end

end NativeSplitMellinContinuation
end AnalyticEEP
end HatHull
end EEPRH
