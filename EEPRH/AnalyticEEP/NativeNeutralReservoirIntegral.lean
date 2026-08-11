import EEPRH.AnalyticEEP.NativeSplitMellinContinuation
import EEPRH.AnalyticEEP.NativePhaseHolomorphy
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The native neutral-reservoir integral

This file closes the elementary small-time gate in the split Mellin
continuation.  For `α > 0`, it evaluates

`∫₀¹ a^(α-1) (cos (β log a) + ι sin (β log a)) da`

directly in the native two-coordinate phase field.  The proof uses an
explicit real-coordinate primitive in `PhaseScalar`; no classical complex
value is introduced.

Applying the formula at `(α, β) = ((σ-1)/2, τ/2)` and
`(σ/2, τ/2)` proves that the neutral density contributes exactly

`2 / (s - 1) - 2 / s = 2 / (s(s-1))`.

Together with the already proved inversion transport and pointwise theta
reciprocity, this gives the unconditional small-time identity and hence the
outer-domain agreement between the ordinary Mellin integral and the native
split continuation on `σ > 1`.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeNeutralReservoirIntegral

open scoped Topology QuadraticAlgebra
open Filter MeasureTheory Set
open NativeSpectralEulerHalfPlane
open NativeSpectralGammaEEP
open NativeSpectralThetaMellinBridge
open NativePhaseRationalReservoir
open NativePhaseAnalyticity
open NativeSplitMellinContinuation

noncomputable section

/-! ## Coordinatewise differentiation in the native phase carrier -/

section NativePowerCalculus

/-
The explicit phase `Field` instance is introduced after the native
`NormedAddCommGroup` and therefore contains a propositionally equal, but not
definitionally identical, additive dictionary.  Bochner integration and the
real Banach-space structure use the original normed additive dictionary.  Pin
that coherent dictionary throughout this calculus section.
-/
local instance phaseScalarCalculusAddCommGroup :
    AddCommGroup PhaseScalar :=
  phaseScalarNormedAddCommGroup.toAddCommGroup

/-- Insert a real value on the native imaginary coordinate line. -/
noncomputable def imaginaryToPhaseContinuousLinearMap :
    ℝ →L[ℝ] PhaseScalar :=
  (phaseMulLeftCLM (phaseMk 0 1)).comp
    realToPhaseContinuousLinearMap

@[simp]
theorem imaginaryToPhaseContinuousLinearMap_apply
    (value : ℝ) :
    imaginaryToPhaseContinuousLinearMap value =
      phaseMk 0 value := by
  change phaseMk 0 1 * phaseMk value 0 = phaseMk 0 value
  rw [phaseMk_mul]
  congr 1 <;> ring

/-- Pair two real derivatives into one native phase derivative. -/
theorem HasDerivAt.phaseMk
    {realPart imagPart : ℝ → ℝ}
    {realDerivative imagDerivative point : ℝ}
    (hreal :
      HasDerivAt realPart realDerivative point)
    (himag :
      HasDerivAt imagPart imagDerivative point) :
    HasDerivAt
      (fun x => phaseMk (realPart x) (imagPart x))
      (phaseMk realDerivative imagDerivative)
      point := by
  have hpair :
      HasDerivAt
        (fun x => (realPart x, imagPart x))
        (realDerivative, imagDerivative)
        point :=
    hreal.prodMk himag
  have hcomposed :=
    (phaseMkContinuousLinearMap.hasFDerivAt.comp
      point hpair.hasFDerivAt).hasDerivAt
  convert hcomposed using 1
  · rfl
  · rfl
  · funext x
    exact
      (phaseMkContinuousLinearMap_apply
        (realPart x, imagPart x)).symm
  · simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply_one,
      phaseMkContinuousLinearMap_apply]

/-! ## A native power primitive -/

/-- Native oscillatory power density on the positive real line. -/
def nativePowerDensity
    (α β scale : ℝ) :
    PhaseScalar :=
  realToPhaseHom (scale ^ (α - 1)) *
    nativePhaseRotation (β * Real.log scale)

/--
Explicit native primitive for `nativePowerDensity α β`.

The denominator is `α² + β²`.  It is nonzero under the only hypothesis used
below, `0 < α`.
-/
def nativePowerPrimitive
    (α β scale : ℝ) :
    PhaseScalar :=
  let angle := β * Real.log scale
  let denominator := α ^ 2 + β ^ 2
  phaseMk
    (scale ^ α *
      (α * Real.cos angle + β * Real.sin angle) /
      denominator)
    (scale ^ α *
      (-β * Real.cos angle + α * Real.sin angle) /
      denominator)

/-- The explicit primitive differentiates to the native power density. -/
theorem hasDerivAt_nativePowerPrimitive
    {α β scale : ℝ}
    (hα : 0 < α)
    (hscale : 0 < scale) :
    HasDerivAt
      (nativePowerPrimitive α β)
      (nativePowerDensity α β scale)
      scale := by
  let angle : ℝ → ℝ :=
    fun x => β * Real.log x
  let denominator : ℝ := α ^ 2 + β ^ 2
  have hdenominator : denominator ≠ 0 := by
    dsimp [denominator]
    nlinarith [sq_pos_of_pos hα]
  have hpow :
      HasDerivAt (fun x : ℝ => x ^ α)
        (α * scale ^ (α - 1)) scale := by
    convert
      (Real.hasDerivAt_rpow_const
        (p := α) (Or.inl hscale.ne')) using 1
  have hangle :
      HasDerivAt angle (β / scale) scale := by
    dsimp [angle]
    simpa [div_eq_mul_inv] using
      (Real.hasDerivAt_log hscale.ne').const_mul β
  have hcos :
      HasDerivAt
        (fun x => Real.cos (angle x))
        (-Real.sin (angle scale) * (β / scale))
        scale :=
    (Real.hasDerivAt_cos (angle scale)).comp scale hangle
  have hsin :
      HasDerivAt
        (fun x => Real.sin (angle x))
        (Real.cos (angle scale) * (β / scale))
        scale :=
    (Real.hasDerivAt_sin (angle scale)).comp scale hangle
  have hpowShift :
      scale ^ α =
        scale ^ (α - 1) * scale := by
    calc
      scale ^ α =
          scale ^ ((α - 1) + 1) := by ring_nf
      _ =
          scale ^ (α - 1) * scale ^ (1 : ℝ) := by
        rw [Real.rpow_add hscale]
      _ = scale ^ (α - 1) * scale := by simp
  have hreal :
      HasDerivAt
        (fun x =>
          x ^ α *
            (α * Real.cos (angle x) +
              β * Real.sin (angle x)) /
            denominator)
        (scale ^ (α - 1) *
          Real.cos (angle scale))
        scale := by
    apply
      (hpow.mul
          ((hcos.const_mul α).add
            (hsin.const_mul β))
        |>.div_const denominator).congr_deriv
    rw [hpowShift]
    field_simp [hdenominator, hscale.ne']
    simp only [Pi.add_apply]
    ring
  have himag :
      HasDerivAt
        (fun x =>
          x ^ α *
            (-β * Real.cos (angle x) +
              α * Real.sin (angle x)) /
            denominator)
        (scale ^ (α - 1) *
          Real.sin (angle scale))
        scale := by
    apply
      (hpow.mul
          ((hcos.const_mul (-β)).add
            (hsin.const_mul α))
        |>.div_const denominator).congr_deriv
    rw [hpowShift]
    field_simp [hdenominator, hscale.ne']
    simp only [Pi.add_apply]
    ring
  unfold nativePowerPrimitive nativePowerDensity
  dsimp only
  convert HasDerivAt.phaseMk hreal himag using 1
  simp only [realToPhaseHom_apply, nativePhaseRotation,
    phaseMk_mul]
  simp only [angle]
  congr 1 <;> ring

/-- Coordinate form of the native power density. -/
theorem nativePowerDensity_coordinates
    (α β scale : ℝ) :
    nativePowerDensity α β scale =
      phaseMk
        (scale ^ (α - 1) *
          Real.cos (β * Real.log scale))
        (scale ^ (α - 1) *
          Real.sin (β * Real.log scale)) := by
  unfold nativePowerDensity nativePhaseRotation
  rw [realToPhaseHom_apply, phaseMk_mul]
  congr 1 <;> ring

/-- The explicit primitive is the native power core times `(α+βι)⁻¹`. -/
theorem nativePowerPrimitive_eq
    {α β scale : ℝ}
    (hα : 0 < α) :
    nativePowerPrimitive α β scale =
      (realToPhaseHom (scale ^ α) *
        nativePhaseRotation (β * Real.log scale)) *
        nativePhaseInverse (phaseMk α β) := by
  have hdenominator : α ^ 2 + β ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_pos hα]
  unfold nativePowerPrimitive nativePhaseRotation
  simp only [realToPhaseHom_apply, nativePhaseInverse_mk,
    phaseMk_mul]
  congr 1 <;> field_simp [hdenominator] <;> ring

/-- The native power density is integrable at zero exactly in the needed
half-plane `α > 0`. -/
theorem nativePowerDensity_integrableOn
    {α β : ℝ}
    (hα : 0 < α) :
    IntegrableOn
      (nativePowerDensity α β)
      (Ioc 0 1) := by
  have hmajor :
      IntegrableOn
        (fun scale : ℝ =>
          2 * scale ^ (α - 1))
        (Ioo 0 1) := by
    exact
      ((intervalIntegral.integrableOn_Ioo_rpow_iff
        (show (0 : ℝ) < 1 by norm_num)).2
        (by linarith : -1 < α - 1)).const_mul 2
  have hcontinuous :
      ContinuousOn
        (nativePowerDensity α β)
        (Ioo 0 1) := by
    intro scale hscale
    rw [show
      nativePowerDensity α β =
        fun x =>
          phaseMk
            (x ^ (α - 1) *
              Real.cos (β * Real.log x))
            (x ^ (α - 1) *
              Real.sin (β * Real.log x)) by
      funext x
      exact nativePowerDensity_coordinates α β x]
    change
      ContinuousWithinAt
        (fun x =>
          phaseMk
            (x ^ (α - 1) *
              Real.cos (β * Real.log x))
            (x ^ (α - 1) *
              Real.sin (β * Real.log x)))
        (Ioo 0 1) scale
    have hpow :
        ContinuousAt
          (fun x : ℝ => x ^ (α - 1))
          scale :=
      continuousAt_id.rpow_const
        (Or.inl hscale.1.ne')
    have hangle :
        ContinuousAt
          (fun x : ℝ => β * Real.log x)
          scale :=
      continuousAt_const.mul
        (Real.continuousAt_log hscale.1.ne')
    have hre :
        ContinuousAt
          (fun x =>
            x ^ (α - 1) *
              Real.cos (β * Real.log x))
          scale :=
      hpow.mul (Real.continuous_cos.continuousAt.comp hangle)
    have him :
        ContinuousAt
          (fun x =>
            x ^ (α - 1) *
              Real.sin (β * Real.log x))
          scale :=
      hpow.mul (Real.continuous_sin.continuousAt.comp hangle)
    have hpair := hre.prodMk him
    have hlp :
        ContinuousAt
          (fun x =>
            WithLp.toLp 1
              (x ^ (α - 1) *
                  Real.cos (β * Real.log x),
                x ^ (α - 1) *
                  Real.sin (β * Real.log x)))
          scale :=
      (WithLp.prod_continuous_toLp 1 ℝ ℝ).continuousAt.comp
        hpair
    change
      ContinuousWithinAt
        (fun x =>
          phaseIsometryEquivPair.symm
            (WithLp.toLp 1
              (x ^ (α - 1) *
                  Real.cos (β * Real.log x),
                x ^ (α - 1) *
                  Real.sin (β * Real.log x))))
        (Ioo 0 1) scale
    exact
      (phaseIsometryEquivPair.symm.continuous.continuousAt.comp
        hlp).continuousWithinAt
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  refine hmajor.mono'
    (hcontinuous.aestronglyMeasurable measurableSet_Ioo)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo]
    with scale hscale
  have hscaleNonneg : 0 ≤ scale :=
    le_of_lt hscale.1
  rw [nativePowerDensity_coordinates, phaseNorm_eq]
  simp only [phaseRe_mk, phaseIm_mk, abs_mul]
  rw [abs_of_nonneg
      (Real.rpow_nonneg hscaleNonneg (α - 1))]
  calc
    scale ^ (α - 1) *
          |Real.cos (β * Real.log scale)| +
        scale ^ (α - 1) *
          |Real.sin (β * Real.log scale)| =
      scale ^ (α - 1) *
        (|Real.cos (β * Real.log scale)| +
          |Real.sin (β * Real.log scale)|) := by ring
    _ ≤ scale ^ (α - 1) * 2 := by
      gcongr
      linarith [Real.abs_cos_le_one (β * Real.log scale),
        Real.abs_sin_le_one (β * Real.log scale)]
    _ = 2 * scale ^ (α - 1) := by ring

/-- The primitive vanishes at the punctured lower endpoint. -/
theorem nativePowerPrimitive_tendsto_zero
    {α β : ℝ}
    (hα : 0 < α) :
    Tendsto
      (nativePowerPrimitive α β)
      (𝓝[>] 0)
      (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero'
    (f := fun scale =>
      ‖nativePowerPrimitive α β scale‖)
    (g := fun scale =>
      (2 * ‖nativePhaseInverse (phaseMk α β)‖) *
        scale ^ α)
    (Eventually.of_forall (fun _ => norm_nonneg _))
    ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with scale hscale
    rw [nativePowerPrimitive_eq hα]
    calc
      ‖(realToPhaseHom (scale ^ α) *
            nativePhaseRotation (β * Real.log scale)) *
          nativePhaseInverse (phaseMk α β)‖ ≤
          ‖realToPhaseHom (scale ^ α)‖ *
            ‖nativePhaseRotation (β * Real.log scale)‖ *
            ‖nativePhaseInverse (phaseMk α β)‖ := by
        exact
          (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right
              (norm_mul_le _ _) (norm_nonneg _))
      _ ≤
          (2 * ‖nativePhaseInverse (phaseMk α β)‖) *
            scale ^ α := by
        rw [norm_realToPhase, Real.norm_eq_abs,
          abs_of_nonneg
            (Real.rpow_nonneg (le_of_lt hscale) α)]
        have hrotation :=
          norm_nativePhaseRotation_le_two
            (β * Real.log scale)
        calc
          scale ^ α *
                ‖nativePhaseRotation (β * Real.log scale)‖ *
                ‖nativePhaseInverse (phaseMk α β)‖ =
              (scale ^ α *
                ‖nativePhaseInverse (phaseMk α β)‖) *
                ‖nativePhaseRotation (β * Real.log scale)‖ := by
            ring
          _ ≤
              (scale ^ α *
                ‖nativePhaseInverse (phaseMk α β)‖) * 2 := by
            exact
              mul_le_mul_of_nonneg_left hrotation
                (mul_nonneg
                  (Real.rpow_nonneg (le_of_lt hscale) α)
                  (norm_nonneg _))
          _ =
              (2 * ‖nativePhaseInverse (phaseMk α β)‖) *
                scale ^ α := by ring
  · have hpow :
        Tendsto (fun scale : ℝ => scale ^ α)
          (𝓝[>] 0) (𝓝 0) := by
      have h :
          ContinuousWithinAt
            (fun scale : ℝ => scale ^ α)
            (Ioi 0) 0 :=
        (continuousAt_id.rpow_const
          (x := (0 : ℝ)) (p := α)
          (Or.inr hα.le)).continuousWithinAt
      change
        Tendsto (fun scale : ℝ => scale ^ α)
          (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ α)) at h
      simpa [Real.zero_rpow hα.ne'] using h
    simpa only [mul_zero] using
      ((tendsto_const_nhds :
        Tendsto
          (fun _ : ℝ =>
            2 * ‖nativePhaseInverse (phaseMk α β)‖)
          (𝓝[>] 0)
          (𝓝
            (2 * ‖nativePhaseInverse (phaseMk α β)‖))).mul
        hpow)

/-- Value of the native primitive at the self-dual endpoint. -/
theorem nativePowerPrimitive_one
    {α β : ℝ}
    (hα : 0 < α) :
    nativePowerPrimitive α β 1 =
      nativePhaseInverse (phaseMk α β) := by
  rw [nativePowerPrimitive_eq hα]
  simp [nativePhaseRotation_zero]

/--
Exact native oscillatory power integral on `(0,1]`.

This is the phase-field analogue of
`∫₀¹ x^(α+βι-1) dx = (α+βι)⁻¹`, proved without introducing an
external complex value.
-/
theorem integral_nativePowerDensity
    {α β : ℝ}
    (hα : 0 < α) :
    (∫ scale : ℝ in Ioc 0 1,
      nativePowerDensity α β scale) =
      nativePhaseInverse (phaseMk α β) := by
  have hinterval :
      IntervalIntegrable
        (nativePowerDensity α β) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le
      (show (0 : ℝ) ≤ 1 by norm_num)]
    exact
      ((integrableOn_Ioc_iff_integrableOn_Ioo).1
        (nativePowerDensity_integrableOn
          (β := β) hα))
  have hupper :
      Tendsto
        (nativePowerPrimitive α β)
        (𝓝[<] 1)
        (𝓝 (nativePowerPrimitive α β 1)) := by
    exact
      tendsto_nhdsWithin_of_tendsto_nhds
        ((hasDerivAt_nativePowerPrimitive
          hα (show (0 : ℝ) < 1 by norm_num)).continuousAt.tendsto)
  have hfundamental :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (f := nativePowerPrimitive α β)
      (f' := nativePowerDensity α β)
      (fa := (0 : PhaseScalar))
      (fb := nativePowerPrimitive α β 1)
      (show (0 : ℝ) < 1 by norm_num)
      (fun scale hscale =>
        hasDerivAt_nativePowerPrimitive hα hscale.1)
      hinterval
      (nativePowerPrimitive_tendsto_zero hα)
      hupper
  rw [intervalIntegral.integral_of_le
    (show (0 : ℝ) ≤ 1 by norm_num)] at hfundamental
  rw [hfundamental, sub_zero,
    nativePowerPrimitive_one hα]

end NativePowerCalculus

/-! ## Exact neutral reservoir -/

theorem integral_firstNeutralDensity
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    (∫ scale : ℝ in Ioc 0 1,
      nativePowerDensity ((σ - 1) / 2) (τ / 2) scale) =
      (2 : PhaseScalar) * nativeInvSSubOne σ τ := by
  rw [integral_nativePowerDensity
    (by linarith : 0 < (σ - 1) / 2)]
  unfold nativeInvSSubOne
  simp only [nativeSSubOne_coordinates,
    nativePhaseInverse_mk]
  change
    phaseMk
        (((σ - 1) / 2) /
          (((σ - 1) / 2) ^ 2 + (τ / 2) ^ 2))
        (-(τ / 2) /
          (((σ - 1) / 2) ^ 2 + (τ / 2) ^ 2)) =
      phaseMk 2 0 *
        phaseMk
          ((σ - 1) / ((σ - 1) ^ 2 + τ ^ 2))
          (-τ / ((σ - 1) ^ 2 + τ ^ 2))
  rw [phaseMk_mul]
  have hden : (σ - 1) ^ 2 + τ ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_pos (sub_pos.2 hσ)]
  congr 1 <;> field_simp [hden] <;> ring

theorem integral_secondNeutralDensity
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    (∫ scale : ℝ in Ioc 0 1,
      nativePowerDensity (σ / 2) (τ / 2) scale) =
      (2 : PhaseScalar) * nativeInvS σ τ := by
  rw [integral_nativePowerDensity
    (by linarith : 0 < σ / 2)]
  unfold nativeInvS nativeS
  simp only [nativePhaseInverse_mk]
  change
    phaseMk
        ((σ / 2) / ((σ / 2) ^ 2 + (τ / 2) ^ 2))
        (-(τ / 2) /
          ((σ / 2) ^ 2 + (τ / 2) ^ 2)) =
      phaseMk 2 0 *
        phaseMk
          (σ / (σ ^ 2 + τ ^ 2))
          (-τ / (σ ^ 2 + τ ^ 2))
  rw [phaseMk_mul]
  have hden : σ ^ 2 + τ ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_pos (lt_trans (by norm_num) hσ)]
  congr 1 <;> field_simp [hden] <;> ring

/-- Algebraic identity behind the neutral reservoir. -/
theorem twoInvSubTwoInv_eq_rawNeutralReservoir
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    (2 : PhaseScalar) * nativeInvSSubOne σ τ -
        (2 : PhaseScalar) * nativeInvS σ τ =
      nativeThetaRawNeutralReservoir σ τ := by
  have hs : nativeS σ τ ≠ 0 :=
    (nativeS_ne_zero_iff σ τ).2
      (Or.inl (ne_of_gt (lt_trans (by norm_num) hσ)))
  have hsone : nativeSSubOne σ τ ≠ 0 :=
    (nativeSSubOne_ne_zero_iff σ τ).2
      (Or.inl (ne_of_gt hσ))
  unfold nativeThetaRawNeutralReservoir
    nativeThetaNeutralReservoir
    nativeInvS nativeInvSSubOne
  change
    2 * (nativeSSubOne σ τ)⁻¹ -
        2 * (nativeS σ τ)⁻¹ =
      2 * ((nativeS σ τ)⁻¹ *
        (nativeSSubOne σ τ)⁻¹)
  field_simp [hs, hsone]
  unfold nativeSSubOne
  ring

/--
The neutral small-time density integrates to the exact raw pole reservoir
`2/(s-1) - 2/s = 2/(s(s-1))`.
-/
theorem integral_neutralReservoirDensity
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    (∫ scale : ℝ in Ioc 0 1,
      neutralReservoirDensity σ τ scale) =
      neutralPoleReservoir σ τ := by
  have hfirst :
      IntegrableOn
        (nativePowerDensity ((σ - 1) / 2) (τ / 2))
        (Ioc 0 1) :=
    nativePowerDensity_integrableOn
      (by linarith : 0 < (σ - 1) / 2)
  have hsecond :
      IntegrableOn
        (nativePowerDensity (σ / 2) (τ / 2))
        (Ioc 0 1) :=
    nativePowerDensity_integrableOn
      (by linarith : 0 < σ / 2)
  have hdensity :
      neutralReservoirDensity σ τ =
        fun scale =>
          nativePowerDensity ((σ - 1) / 2) (τ / 2) scale -
            nativePowerDensity (σ / 2) (τ / 2) scale := by
    funext scale
    unfold neutralReservoirDensity nativePowerDensity
    congr 1 <;> ring
  rw [hdensity, integral_sub hfirst hsecond,
    integral_firstNeutralDensity hσ,
    integral_secondNeutralDensity hσ,
    twoInvSubTwoInv_eq_rawNeutralReservoir hσ]
  rfl

/-! ## Integrability under inversion -/

/--
Inversion transports large-time integrability to the punctured small
interval.
-/
theorem integrableOn_inverse_transport
    {f : ℝ → PhaseScalar}
    (hf : IntegrableOn f (Ioi 1)) :
    IntegrableOn
      (fun scale : ℝ =>
        (scale ^ (-2 : ℝ)) • f scale⁻¹)
      (Ioo 0 1) := by
  let supported : ℝ → PhaseScalar :=
    (Ioi (1 : ℝ)).indicator f
  have hsupported :
      Integrable supported :=
    hf.integrable_indicator measurableSet_Ioi
  have htransformed :
      IntegrableOn
        (fun scale : ℝ =>
          (scale ^ (-2 : ℝ)) •
            supported (scale ^ (-1 : ℝ)))
        (Ioi 0) := by
    have h :=
      (integrableOn_Ioi_comp_rpow_iff
        supported (p := (-1 : ℝ)) (by norm_num)).2
        hsupported.integrableOn
    convert h using 1 <;> norm_num
  refine
    (htransformed.mono_set Ioo_subset_Ioi_self).congr_fun
      ?_ measurableSet_Ioo
  intro scale hscale
  have hrpow :
      scale ^ (-1 : ℝ) = scale⁻¹ := by
    simp [Real.rpow_neg_one]
  have hinverse : 1 < scale⁻¹ :=
    (one_lt_inv₀ hscale.1).2 hscale.2
  change
    (scale ^ (-2 : ℝ)) •
        supported (scale ^ (-1 : ℝ)) =
      (scale ^ (-2 : ℝ)) • f scale⁻¹
  rw [hrpow]
  exact congrArg
    (fun value : PhaseScalar =>
      (scale ^ (-2 : ℝ)) • value)
    (Set.indicator_of_mem hinverse f)

/-- The inverted reflected theta density is integrable on the small
interval because its uninverted counterpart is integrable after scale one. -/
theorem invertedReflectedDensity_integrableOn
    (σ τ : ℝ) :
    IntegrableOn
      (invertedReflectedDensity σ τ)
      (Ioc 0 1) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have h :=
    integrableOn_inverse_transport
      (normalizedThetaMellinDensity_integrableOn_large
        (reflectedSigma σ) (-τ))
  refine h.congr_fun ?_ measurableSet_Ioo
  intro scale _
  unfold invertedReflectedDensity
  change
    (scale ^ (-2 : ℝ)) •
        normalizedThetaMellinDensity
          (reflectedSigma σ) (-τ) scale⁻¹ =
      realToPhaseHom (scale ^ (-2 : ℝ)) *
        normalizedThetaMellinDensity
          (reflectedSigma σ) (-τ) scale⁻¹
  rw [real_smul_phase_eq_mul]

/-! ## Unconditional small-time and outer agreement -/

/-- Exact small-time split identity on `σ > 1`, with no inserted integral
hypothesis. -/
theorem smallTimeMellinIdentity
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    (∫ scale : ℝ in Ioc 0 1,
      normalizedThetaMellinDensity σ τ scale) =
      (∫ scale : ℝ in Ioi 1,
        normalizedThetaMellinDensity
          (reflectedSigma σ) (-τ) scale) +
        neutralPoleReservoir σ τ := by
  have hinverted :=
    invertedReflectedDensity_integrableOn σ τ
  have hneutral :
      IntegrableOn
        (neutralReservoirDensity σ τ)
        (Ioc 0 1) := by
    have hfirst :=
      nativePowerDensity_integrableOn
        (β := τ / 2)
        (by linarith : 0 < (σ - 1) / 2)
    have hsecond :=
      nativePowerDensity_integrableOn
        (β := τ / 2)
        (by linarith : 0 < σ / 2)
    have hdensity :
        neutralReservoirDensity σ τ =
          fun scale =>
            nativePowerDensity ((σ - 1) / 2) (τ / 2) scale -
              nativePowerDensity (σ / 2) (τ / 2) scale := by
      funext scale
      unfold neutralReservoirDensity nativePowerDensity
      congr 1 <;> ring
    rw [hdensity]
    exact hfirst.sub hsecond
  calc
    (∫ scale : ℝ in Ioc 0 1,
      normalizedThetaMellinDensity σ τ scale) =
        ∫ scale : ℝ in Ioc 0 1,
          (invertedReflectedDensity σ τ scale +
            neutralReservoirDensity σ τ scale) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro scale hscale
      exact normalizedThetaMellinDensity_small_time
        hscale.1
    _ =
        (∫ scale : ℝ in Ioc 0 1,
          invertedReflectedDensity σ τ scale) +
        ∫ scale : ℝ in Ioc 0 1,
          neutralReservoirDensity σ τ scale := by
      rw [integral_add hinverted hneutral]
    _ = _ := by
      rw [integral_invertedReflectedDensity,
        integral_neutralReservoirDensity hσ]

/-- Small-time integrability is a theorem on the ordinary outer half-plane. -/
theorem normalizedThetaMellinDensity_integrableOn_small
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    IntegrableOn
      (normalizedThetaMellinDensity σ τ)
      (Ioc 0 1) := by
  have hinverted :=
    invertedReflectedDensity_integrableOn σ τ
  have hneutral :
      IntegrableOn
        (neutralReservoirDensity σ τ)
        (Ioc 0 1) := by
    have hfirst :=
      nativePowerDensity_integrableOn
        (β := τ / 2)
        (by linarith : 0 < (σ - 1) / 2)
    have hsecond :=
      nativePowerDensity_integrableOn
        (β := τ / 2)
        (by linarith : 0 < σ / 2)
    have hdensity :
        neutralReservoirDensity σ τ =
          fun scale =>
            nativePowerDensity ((σ - 1) / 2) (τ / 2) scale -
              nativePowerDensity (σ / 2) (τ / 2) scale := by
      funext scale
      unfold neutralReservoirDensity nativePowerDensity
      congr 1 <;> ring
    rw [hdensity]
    exact hfirst.sub hsecond
  refine (hinverted.add hneutral).congr_fun ?_ measurableSet_Ioc
  intro scale hscale
  exact
    (normalizedThetaMellinDensity_small_time
      hscale.1).symm

/--
Unconditional outer-domain agreement between the ordinary normalized
Mellin integral and the split continuation.
-/
theorem outerMellin_eq_split
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    (∫ scale : ℝ in Ioi 0,
      normalizedThetaMellinDensity σ τ scale) =
      splitMellinContinuation σ τ := by
  exact
    outerMellin_eq_split_of_small_time_identity
      (normalizedThetaMellinDensity_integrableOn_small hσ)
      (normalizedThetaMellinDensity_integrableOn_large σ τ)
      (normalizedThetaMellinDensity_integrableOn_large
        (reflectedSigma σ) (-τ))
      (smallTimeMellinIdentity hσ)

end

end NativeNeutralReservoirIntegral
end AnalyticEEP
end HatHull
end EEPRH
