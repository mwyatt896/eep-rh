import EEPRH.AnalyticEEP.NativeSpectralGammaEEP

/-!
# The full native spectral Gamma recurrence

This file proves the two-channel recurrence

`Γ_EEP(σ + 1, τ) = (σ + τι) Γ_EEP(σ, τ)`

on the intrinsic phase carrier, for `σ > 0`.  The proof is a direct
improper integration-by-parts argument on the two real channels of
`PhaseScalar`.  It neither imports nor invokes a classical complex Gamma
function.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeSpectralGammaRecurrence

open Real Set Filter MeasureTheory
open scoped Topology QuadraticAlgebra
open NativeSpectralEulerHalfPlane
open NativeSpectralGammaEEP

noncomputable section

/-! ## Continuous native coordinate observations -/

/-- Continuous observation of the real channel of the native phase carrier. -/
noncomputable def phaseReContinuousLinearMap :
    PhaseScalar →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := phaseRe
      map_add' := phaseRe_add
      map_smul' := fun scalar value => by
        change
          phaseRe
              (phaseMk
                (scalar * phaseRe value)
                (scalar * phaseIm value)) =
            scalar * phaseRe value
        simp }
    1
    (fun value => by
      rw [phaseNorm_eq]
      change
        |phaseRe value| ≤
          1 * (|phaseRe value| + |phaseIm value|)
      rw [one_mul]
      exact le_add_of_nonneg_right (abs_nonneg _))

/-- Continuous observation of the imaginary channel of the native phase carrier. -/
noncomputable def phaseImContinuousLinearMap :
    PhaseScalar →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := phaseIm
      map_add' := phaseIm_add
      map_smul' := fun scalar value => by
        change
          phaseIm
              (phaseMk
                (scalar * phaseRe value)
                (scalar * phaseIm value)) =
            scalar * phaseIm value
        simp }
    1
    (fun value => by
      rw [phaseNorm_eq]
      change
        |phaseIm value| ≤
          1 * (|phaseRe value| + |phaseIm value|)
      rw [one_mul]
      exact le_add_of_nonneg_left (abs_nonneg _))

@[simp]
theorem phaseReContinuousLinearMap_apply
    (value : PhaseScalar) :
    phaseReContinuousLinearMap value = phaseRe value :=
  rfl

@[simp]
theorem phaseImContinuousLinearMap_apply
    (value : PhaseScalar) :
    phaseImContinuousLinearMap value = phaseIm value :=
  rfl

/-! ## Scalar boundary currents and their derivatives -/

/-- Real channel of the undamped native spectral boundary current. -/
def spectralBoundaryRe
    (σ τ time : ℝ) : ℝ :=
  time ^ σ * Real.cos (τ * Real.log time)

/-- Imaginary channel of the undamped native spectral boundary current. -/
def spectralBoundaryIm
    (σ τ time : ℝ) : ℝ :=
  time ^ σ * Real.sin (τ * Real.log time)

/-- Scalar real-channel heat integrand of native spectral Gamma. -/
def spectralGammaReIntegrand
    (σ τ time : ℝ) : ℝ :=
  nativeRealGammaIntegrand σ time *
    Real.cos (τ * Real.log time)

/-- Scalar imaginary-channel heat integrand of native spectral Gamma. -/
def spectralGammaImIntegrand
    (σ τ time : ℝ) : ℝ :=
  nativeRealGammaIntegrand σ time *
    Real.sin (τ * Real.log time)

/-- Derivative of the real native spectral boundary channel. -/
theorem hasDerivAt_spectralBoundaryRe
    {σ τ time : ℝ}
    (htime : 0 < time) :
    HasDerivAt
      (spectralBoundaryRe σ τ)
      (σ * time ^ (σ - 1) *
          Real.cos (τ * Real.log time) -
        τ * time ^ (σ - 1) *
          Real.sin (τ * Real.log time))
      time := by
  have hpow :
      HasDerivAt
        (fun x : ℝ => x ^ σ)
        (σ * time ^ (σ - 1))
        time :=
    Real.hasDerivAt_rpow_const
      (Or.inl htime.ne')
  have hangle :
      HasDerivAt
        (fun x : ℝ => τ * Real.log x)
        (τ * time⁻¹)
        time := by
    simpa [mul_comm] using
      (Real.hasDerivAt_log htime.ne').const_mul τ
  have hcos :
      HasDerivAt
        (fun x : ℝ =>
          Real.cos (τ * Real.log x))
        (-Real.sin (τ * Real.log time) *
          (τ * time⁻¹))
        time :=
    hangle.cos
  have hproduct := hpow.mul hcos
  have hproduct' :
      HasDerivAt
        (spectralBoundaryRe σ τ)
        (σ * time ^ (σ - 1) *
            Real.cos (τ * Real.log time) +
          time ^ σ *
            (-Real.sin (τ * Real.log time) *
              (τ * time⁻¹)))
        time := by
    convert hproduct using 1 <;> rfl
  apply hproduct'.congr_deriv
  rw [Real.rpow_sub_one htime.ne' σ]
  field_simp
  ring

/-- Derivative of the imaginary native spectral boundary channel. -/
theorem hasDerivAt_spectralBoundaryIm
    {σ τ time : ℝ}
    (htime : 0 < time) :
    HasDerivAt
      (spectralBoundaryIm σ τ)
      (σ * time ^ (σ - 1) *
          Real.sin (τ * Real.log time) +
        τ * time ^ (σ - 1) *
          Real.cos (τ * Real.log time))
      time := by
  have hpow :
      HasDerivAt
        (fun x : ℝ => x ^ σ)
        (σ * time ^ (σ - 1))
        time :=
    Real.hasDerivAt_rpow_const
      (Or.inl htime.ne')
  have hangle :
      HasDerivAt
        (fun x : ℝ => τ * Real.log x)
        (τ * time⁻¹)
        time := by
    simpa [mul_comm] using
      (Real.hasDerivAt_log htime.ne').const_mul τ
  have hsin :
      HasDerivAt
        (fun x : ℝ =>
          Real.sin (τ * Real.log x))
        (Real.cos (τ * Real.log time) *
          (τ * time⁻¹))
        time :=
    hangle.sin
  have hproduct := hpow.mul hsin
  have hproduct' :
      HasDerivAt
        (spectralBoundaryIm σ τ)
        (σ * time ^ (σ - 1) *
            Real.sin (τ * Real.log time) +
          time ^ σ *
            (Real.cos (τ * Real.log time) *
              (τ * time⁻¹)))
        time := by
    convert hproduct using 1 <;> rfl
  apply hproduct'.congr_deriv
  rw [Real.rpow_sub_one htime.ne' σ]
  field_simp

/-! ## Native Gamma coordinates -/

/-- The real channel of native spectral Gamma is its scalar heat integral. -/
theorem phaseRe_nativeSpectralGamma
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    phaseRe (nativeSpectralGamma σ τ) =
      ∫ time : ℝ in Ioi 0,
        spectralGammaReIntegrand σ τ time := by
  unfold nativeSpectralGamma
  have hcomm :=
    phaseReContinuousLinearMap.integral_comp_comm
      (nativeSpectralGammaIntegrable
        (τ := τ) hσ)
  simpa [nativeSpectralGammaIntegrand,
    spectralGammaReIntegrand] using hcomm.symm

/-- The imaginary channel of native spectral Gamma is its scalar heat integral. -/
theorem phaseIm_nativeSpectralGamma
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    phaseIm (nativeSpectralGamma σ τ) =
      ∫ time : ℝ in Ioi 0,
        spectralGammaImIntegrand σ τ time := by
  unfold nativeSpectralGamma
  have hcomm :=
    phaseImContinuousLinearMap.integral_comp_comm
      (nativeSpectralGammaIntegrable
        (τ := τ) hσ)
  simpa [nativeSpectralGammaIntegrand,
    spectralGammaImIntegrand] using hcomm.symm

/-- The scalar real-channel Gamma heat ray is integrable for `σ > 0`. -/
theorem spectralGammaReIntegrable
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    IntegrableOn
      (spectralGammaReIntegrand σ τ)
      (Ioi 0) := by
  have h :=
    phaseReContinuousLinearMap.integrable_comp
      (nativeSpectralGammaIntegrable
        (τ := τ) hσ)
  change
    Integrable
      (fun time =>
        nativeRealGammaIntegrand σ time *
          Real.cos (τ * Real.log time))
      (volume.restrict (Ioi 0))
  simpa only [nativeSpectralGammaIntegrand,
    spectralGammaReIntegrand,
    phaseReContinuousLinearMap_apply,
    phaseRe_mk] using h

/-- The scalar imaginary-channel Gamma heat ray is integrable for `σ > 0`. -/
theorem spectralGammaImIntegrable
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    IntegrableOn
      (spectralGammaImIntegrand σ τ)
      (Ioi 0) := by
  have h :=
    phaseImContinuousLinearMap.integrable_comp
      (nativeSpectralGammaIntegrable
        (τ := τ) hσ)
  change
    Integrable
      (fun time =>
        nativeRealGammaIntegrand σ time *
          Real.sin (τ * Real.log time))
      (volume.restrict (Ioi 0))
  simpa only [nativeSpectralGammaIntegrand,
    spectralGammaImIntegrand,
    phaseImContinuousLinearMap_apply,
    phaseIm_mk] using h

/-! ## Vanishing boundary currents -/

/--
A scalar boundary amplitude tending to zero remains zero after either native
oscillatory channel is applied.
-/
theorem tendsto_mul_phase_of_tendsto_zero
    {l : Filter ℝ}
    {amplitude phase : ℝ → ℝ}
    (hamplitude :
      Tendsto amplitude l (𝓝 0))
    (hphase :
      ∀ᶠ time in l, |phase time| ≤ 1) :
    Tendsto
      (fun time => amplitude time * phase time)
      l
      (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall
      (fun _ => norm_nonneg _)
  · filter_upwards [hphase] with time htime
    simp only [Real.norm_eq_abs, abs_mul]
    exact
      mul_le_of_le_one_right (abs_nonneg _)
        htime
  · simpa [Real.norm_eq_abs] using hamplitude.norm

/-- The real spectral boundary current vanishes at positive hierarchy origin. -/
theorem spectralBoundaryRe_heat_tendsto_zero
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    Tendsto
      (fun time : ℝ =>
        spectralBoundaryRe σ τ time *
          heatDamping time)
      (𝓝[>] 0)
      (𝓝 0) := by
  have h :=
    tendsto_mul_phase_of_tendsto_zero
      (nativeRealGamma_boundary_zero hσ)
      (Filter.Eventually.of_forall
        (fun time =>
          Real.abs_cos_le_one
            (τ * Real.log time)))
  simpa [spectralBoundaryRe, mul_assoc,
    mul_comm, mul_left_comm] using h

/-- The imaginary spectral boundary current vanishes at positive hierarchy origin. -/
theorem spectralBoundaryIm_heat_tendsto_zero
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    Tendsto
      (fun time : ℝ =>
        spectralBoundaryIm σ τ time *
          heatDamping time)
      (𝓝[>] 0)
      (𝓝 0) := by
  have h :=
    tendsto_mul_phase_of_tendsto_zero
      (nativeRealGamma_boundary_zero hσ)
      (Filter.Eventually.of_forall
        (fun time =>
          Real.abs_sin_le_one
            (τ * Real.log time)))
  simpa [spectralBoundaryIm, mul_assoc,
    mul_comm, mul_left_comm] using h

/-- The real spectral boundary current vanishes at infinite hierarchy time. -/
theorem spectralBoundaryRe_heat_tendsto_infty
    (σ τ : ℝ) :
    Tendsto
      (fun time : ℝ =>
        spectralBoundaryRe σ τ time *
          heatDamping time)
      atTop
      (𝓝 0) := by
  have h :=
    tendsto_mul_phase_of_tendsto_zero
      (nativeRealGamma_boundary_infty σ)
      (Filter.Eventually.of_forall
        (fun time =>
          Real.abs_cos_le_one
            (τ * Real.log time)))
  simpa [spectralBoundaryRe, mul_assoc,
    mul_comm, mul_left_comm] using h

/-- The imaginary spectral boundary current vanishes at infinite hierarchy time. -/
theorem spectralBoundaryIm_heat_tendsto_infty
    (σ τ : ℝ) :
    Tendsto
      (fun time : ℝ =>
        spectralBoundaryIm σ τ time *
          heatDamping time)
      atTop
      (𝓝 0) := by
  have h :=
    tendsto_mul_phase_of_tendsto_zero
      (nativeRealGamma_boundary_infty σ)
      (Filter.Eventually.of_forall
        (fun time =>
          Real.abs_sin_le_one
            (τ * Real.log time)))
  simpa [spectralBoundaryIm, mul_assoc,
    mul_comm, mul_left_comm] using h

/-! ## Channelwise improper integration by parts -/

/-- Pointwise real-channel left integrand in the recurrence calculation. -/
theorem spectralBoundaryRe_mul_neg_heat
    {σ τ time : ℝ}
    (_htime : 0 < time) :
    spectralBoundaryRe σ τ time *
        (-heatDamping time) =
      -spectralGammaReIntegrand
        (σ + 1) τ time := by
  unfold spectralBoundaryRe
    spectralGammaReIntegrand
    nativeRealGammaIntegrand
  rw [show σ + 1 - 1 = σ by ring]
  ring

/-- Pointwise imaginary-channel left integrand in the recurrence calculation. -/
theorem spectralBoundaryIm_mul_neg_heat
    {σ τ time : ℝ}
    (_htime : 0 < time) :
    spectralBoundaryIm σ τ time *
        (-heatDamping time) =
      -spectralGammaImIntegrand
        (σ + 1) τ time := by
  unfold spectralBoundaryIm
    spectralGammaImIntegrand
    nativeRealGammaIntegrand
  rw [show σ + 1 - 1 = σ by ring]
  ring

/-- Pointwise real-channel derivative integrand in the recurrence calculation. -/
theorem spectralBoundaryRe_deriv_mul_heat
    {σ τ time : ℝ}
    (_htime : 0 < time) :
    (σ * time ^ (σ - 1) *
          Real.cos (τ * Real.log time) -
        τ * time ^ (σ - 1) *
          Real.sin (τ * Real.log time)) *
        heatDamping time =
      σ * spectralGammaReIntegrand σ τ time -
        τ * spectralGammaImIntegrand σ τ time := by
  unfold spectralGammaReIntegrand
    spectralGammaImIntegrand
    nativeRealGammaIntegrand
  ring

/-- Pointwise imaginary-channel derivative integrand in the recurrence calculation. -/
theorem spectralBoundaryIm_deriv_mul_heat
    {σ τ time : ℝ}
    (_htime : 0 < time) :
    (σ * time ^ (σ - 1) *
          Real.sin (τ * Real.log time) +
        τ * time ^ (σ - 1) *
          Real.cos (τ * Real.log time)) *
        heatDamping time =
      σ * spectralGammaImIntegrand σ τ time +
        τ * spectralGammaReIntegrand σ τ time := by
  unfold spectralGammaReIntegrand
    spectralGammaImIntegrand
    nativeRealGammaIntegrand
  ring

/-! ## Exact channel recurrences -/

/-- Real-channel form of the full native spectral Gamma recurrence. -/
theorem phaseRe_nativeSpectralGamma_add_one
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    phaseRe (nativeSpectralGamma (σ + 1) τ) =
      σ * phaseRe (nativeSpectralGamma σ τ) -
        τ * phaseIm (nativeSpectralGamma σ τ) := by
  let u : ℝ → ℝ :=
    spectralBoundaryRe σ τ
  let u' : ℝ → ℝ :=
    fun time =>
      σ * time ^ (σ - 1) *
          Real.cos (τ * Real.log time) -
        τ * time ^ (σ - 1) *
          Real.sin (τ * Real.log time)
  let v : ℝ → ℝ :=
    heatDamping
  let v' : ℝ → ℝ :=
    fun time => -heatDamping time
  have hu :
      ∀ time ∈ Ioi (0 : ℝ),
        HasDerivAt u (u' time) time := by
    intro time htime
    exact hasDerivAt_spectralBoundaryRe htime
  have hv :
      ∀ time ∈ Ioi (0 : ℝ),
        HasDerivAt v (v' time) time := by
    intro time _
    unfold v v' heatDamping
    simpa using
      (hasDerivAt_id time).neg.exp
  have huv' :
      IntegrableOn (u * v') (Ioi (0 : ℝ)) := by
    have hbase :=
      (spectralGammaReIntegrable
        (τ := τ)
        (show 0 < σ + 1 by linarith)).neg
    refine hbase.congr_fun ?_ measurableSet_Ioi
    intro time htime
    dsimp [u, v']
    simpa using
      (spectralBoundaryRe_mul_neg_heat
        (σ := σ) (τ := τ) htime).symm
  have hu'v :
      IntegrableOn (u' * v) (Ioi (0 : ℝ)) := by
    have hre :=
      (spectralGammaReIntegrable
        (τ := τ) hσ).const_mul σ
    have him :=
      (spectralGammaImIntegrable
        (τ := τ) hσ).const_mul τ
    have hbase :
        IntegrableOn
          (fun time =>
            σ * spectralGammaReIntegrand σ τ time -
              τ * spectralGammaImIntegrand σ τ time)
          (Ioi 0) :=
      hre.sub him
    refine hbase.congr_fun ?_ measurableSet_Ioi
    intro time htime
    dsimp [u', v]
    simpa using
      (spectralBoundaryRe_deriv_mul_heat
        (σ := σ) (τ := τ) htime).symm
  have hparts :=
    integral_Ioi_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ))
      (a' := (0 : ℝ))
      (b' := (0 : ℝ))
      hu hv huv' hu'v
      (by
        change
          Tendsto
            (fun time : ℝ =>
              spectralBoundaryRe σ τ time *
                heatDamping time)
            (𝓝[>] 0)
            (𝓝 0)
        exact
          spectralBoundaryRe_heat_tendsto_zero hσ)
      (by
        change
          Tendsto
            (fun time : ℝ =>
              spectralBoundaryRe σ τ time *
                heatDamping time)
            atTop
            (𝓝 0)
        exact
          spectralBoundaryRe_heat_tendsto_infty
            σ τ)
  have hleft :
      (∫ time : ℝ in Ioi 0,
          u time * v' time) =
        -(∫ time : ℝ in Ioi 0,
          spectralGammaReIntegrand
            (σ + 1) τ time) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact
      ae_restrict_of_forall_mem measurableSet_Ioi
        (fun time htime =>
          spectralBoundaryRe_mul_neg_heat
            (σ := σ) (τ := τ) htime)
  have hright :
      (∫ time : ℝ in Ioi 0,
          u' time * v time) =
        σ *
            (∫ time : ℝ in Ioi 0,
              spectralGammaReIntegrand σ τ time) -
          τ *
            (∫ time : ℝ in Ioi 0,
              spectralGammaImIntegrand σ τ time) := by
    calc
      _ =
          ∫ time : ℝ in Ioi 0,
            (σ * spectralGammaReIntegrand σ τ time -
              τ * spectralGammaImIntegrand σ τ time) := by
            apply integral_congr_ae
            exact
              ae_restrict_of_forall_mem measurableSet_Ioi
                (fun time htime =>
                  spectralBoundaryRe_deriv_mul_heat
                    (σ := σ) (τ := τ) htime)
      _ = _ := by
        rw [integral_sub
          ((spectralGammaReIntegrable
            (τ := τ) hσ).const_mul σ)
          ((spectralGammaImIntegrable
            (τ := τ) hσ).const_mul τ)]
        simp only [integral_const_mul]
  have hparts' :
      -(∫ time : ℝ in Ioi 0,
          spectralGammaReIntegrand
            (σ + 1) τ time) =
        -(σ *
              (∫ time : ℝ in Ioi 0,
                spectralGammaReIntegrand σ τ time) -
            τ *
              (∫ time : ℝ in Ioi 0,
                spectralGammaImIntegrand σ τ time)) := by
    calc
      _ = ∫ time : ℝ in Ioi 0,
            u time * v' time :=
        hleft.symm
      _ = 0 - 0 -
            ∫ time : ℝ in Ioi 0,
              u' time * v time :=
        hparts
      _ = _ := by rw [hright]; ring
  rw [phaseRe_nativeSpectralGamma
      (show 0 < σ + 1 by linarith),
    phaseRe_nativeSpectralGamma hσ,
    phaseIm_nativeSpectralGamma hσ]
  linarith

/-- Imaginary-channel form of the full native spectral Gamma recurrence. -/
theorem phaseIm_nativeSpectralGamma_add_one
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    phaseIm (nativeSpectralGamma (σ + 1) τ) =
      σ * phaseIm (nativeSpectralGamma σ τ) +
        τ * phaseRe (nativeSpectralGamma σ τ) := by
  let u : ℝ → ℝ :=
    spectralBoundaryIm σ τ
  let u' : ℝ → ℝ :=
    fun time =>
      σ * time ^ (σ - 1) *
          Real.sin (τ * Real.log time) +
        τ * time ^ (σ - 1) *
          Real.cos (τ * Real.log time)
  let v : ℝ → ℝ :=
    heatDamping
  let v' : ℝ → ℝ :=
    fun time => -heatDamping time
  have hu :
      ∀ time ∈ Ioi (0 : ℝ),
        HasDerivAt u (u' time) time := by
    intro time htime
    exact hasDerivAt_spectralBoundaryIm htime
  have hv :
      ∀ time ∈ Ioi (0 : ℝ),
        HasDerivAt v (v' time) time := by
    intro time _
    unfold v v' heatDamping
    simpa using
      (hasDerivAt_id time).neg.exp
  have huv' :
      IntegrableOn (u * v') (Ioi (0 : ℝ)) := by
    have hbase :=
      (spectralGammaImIntegrable
        (τ := τ)
        (show 0 < σ + 1 by linarith)).neg
    refine hbase.congr_fun ?_ measurableSet_Ioi
    intro time htime
    dsimp [u, v']
    simpa using
      (spectralBoundaryIm_mul_neg_heat
        (σ := σ) (τ := τ) htime).symm
  have hu'v :
      IntegrableOn (u' * v) (Ioi (0 : ℝ)) := by
    have him :=
      (spectralGammaImIntegrable
        (τ := τ) hσ).const_mul σ
    have hre :=
      (spectralGammaReIntegrable
        (τ := τ) hσ).const_mul τ
    have hbase :
        IntegrableOn
          (fun time =>
            σ * spectralGammaImIntegrand σ τ time +
              τ * spectralGammaReIntegrand σ τ time)
          (Ioi 0) :=
      him.add hre
    refine hbase.congr_fun ?_ measurableSet_Ioi
    intro time htime
    dsimp [u', v]
    simpa using
      (spectralBoundaryIm_deriv_mul_heat
        (σ := σ) (τ := τ) htime).symm
  have hparts :=
    integral_Ioi_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ))
      (a' := (0 : ℝ))
      (b' := (0 : ℝ))
      hu hv huv' hu'v
      (by
        change
          Tendsto
            (fun time : ℝ =>
              spectralBoundaryIm σ τ time *
                heatDamping time)
            (𝓝[>] 0)
            (𝓝 0)
        exact
          spectralBoundaryIm_heat_tendsto_zero hσ)
      (by
        change
          Tendsto
            (fun time : ℝ =>
              spectralBoundaryIm σ τ time *
                heatDamping time)
            atTop
            (𝓝 0)
        exact
          spectralBoundaryIm_heat_tendsto_infty
            σ τ)
  have hleft :
      (∫ time : ℝ in Ioi 0,
          u time * v' time) =
        -(∫ time : ℝ in Ioi 0,
          spectralGammaImIntegrand
            (σ + 1) τ time) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact
      ae_restrict_of_forall_mem measurableSet_Ioi
        (fun time htime =>
          spectralBoundaryIm_mul_neg_heat
            (σ := σ) (τ := τ) htime)
  have hright :
      (∫ time : ℝ in Ioi 0,
          u' time * v time) =
        σ *
            (∫ time : ℝ in Ioi 0,
              spectralGammaImIntegrand σ τ time) +
          τ *
            (∫ time : ℝ in Ioi 0,
              spectralGammaReIntegrand σ τ time) := by
    calc
      _ =
          ∫ time : ℝ in Ioi 0,
            (σ * spectralGammaImIntegrand σ τ time +
              τ * spectralGammaReIntegrand σ τ time) := by
            apply integral_congr_ae
            exact
              ae_restrict_of_forall_mem measurableSet_Ioi
                (fun time htime =>
                  spectralBoundaryIm_deriv_mul_heat
                    (σ := σ) (τ := τ) htime)
      _ = _ := by
        rw [integral_add
          ((spectralGammaImIntegrable
            (τ := τ) hσ).const_mul σ)
          ((spectralGammaReIntegrable
            (τ := τ) hσ).const_mul τ)]
        simp only [integral_const_mul]
  have hparts' :
      -(∫ time : ℝ in Ioi 0,
          spectralGammaImIntegrand
            (σ + 1) τ time) =
        -(σ *
              (∫ time : ℝ in Ioi 0,
                spectralGammaImIntegrand σ τ time) +
            τ *
              (∫ time : ℝ in Ioi 0,
                spectralGammaReIntegrand σ τ time)) := by
    calc
      _ = ∫ time : ℝ in Ioi 0,
            u time * v' time :=
        hleft.symm
      _ = 0 - 0 -
            ∫ time : ℝ in Ioi 0,
              u' time * v time :=
        hparts
      _ = _ := by rw [hright]; ring
  rw [phaseIm_nativeSpectralGamma
      (show 0 < σ + 1 by linarith),
    phaseIm_nativeSpectralGamma hσ,
    phaseRe_nativeSpectralGamma hσ]
  linarith

/-! ## The native two-channel functional equation -/

/--
Full native spectral Gamma recurrence on the positive half-plane.

Both multiplication and the spectral parameter live in `PhaseScalar`; no
external complex coordinate or classical Gamma identity is used.
-/
theorem nativeSpectralGamma_add_one
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    nativeSpectralGamma (σ + 1) τ =
      phaseMk σ τ *
        nativeSpectralGamma σ τ := by
  rw [eq_phaseMk_coordinates
      (nativeSpectralGamma (σ + 1) τ),
    eq_phaseMk_coordinates
      (nativeSpectralGamma σ τ),
    phaseMk_mul,
    phaseRe_nativeSpectralGamma_add_one hσ,
    phaseIm_nativeSpectralGamma_add_one hσ]

/--
The recurrence transported to the four-coordinate EEP plane is exactly one
native `fold`.
-/
theorem phaseToEEP_nativeSpectralGamma_add_one
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    phaseToEEP
        (nativeSpectralGamma (σ + 1) τ) =
      NativeSpectralParameterPlane.fold
        (phaseToEEP (phaseMk σ τ))
        (phaseToEEP
          (nativeSpectralGamma σ τ)) := by
  rw [nativeSpectralGamma_add_one hσ,
    phaseToEEP_mul]

/-- Spectral recurrence is equivariant under native phase conjugation. -/
theorem phaseConj_nativeSpectralGamma_add_one
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    phaseConjScalar
        (nativeSpectralGamma (σ + 1) τ) =
      phaseMk σ (-τ) *
        phaseConjScalar
          (nativeSpectralGamma σ τ) := by
  rw [nativeSpectralGamma_add_one hσ,
    phaseConjScalar_mul]
  simp

end

end NativeSpectralGammaRecurrence
end AnalyticEEP
end HatHull
end EEPRH
