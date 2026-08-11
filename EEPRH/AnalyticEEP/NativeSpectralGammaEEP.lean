import EEPRH.AnalyticEEP.NativeRealGammaEEP
import EEPRH.AnalyticEEP.NativeSpectralEulerHalfPlane

/-!
# A native spectral Gamma factor on the EEP phase carrier

This file extends the intrinsic positive-real Hat heat moment to the native
two-channel spectral parameter `σ + τι`.  For positive hierarchy time,

`t^(σ - 1) exp(-t) (cos(τ log t) + ι sin(τ log t))`

is integrated directly as a Bochner integral in `PhaseScalar`.  The
construction does not import or invoke Mathlib's complex Gamma function.

The phase carrier previously had a complete `ℓ¹` norm but no real normed
vector-space structure.  We transport the obvious coordinatewise real
action, making native phase-valued Bochner integration available.  We then
prove convergence for every `σ > 0`, phase conjugation under `τ ↦ -τ`, and
exact agreement with `nativeRealGamma` on the zero-phase ray.

No analytic continuation, pole structure, functional equation outside the
positive half-plane, zeta function, Xi function, or Riemann-hypothesis
statement is introduced.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeSpectralGammaEEP

open Real Set Filter MeasureTheory
open scoped Topology QuadraticAlgebra
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Real Banach-space structure on the native phase carrier -/

/-- Coordinatewise real scaling of the native phase plane. -/
noncomputable instance phaseScalarSMulReal :
    SMul ℝ PhaseScalar :=
  ⟨fun scalar value =>
    phaseMk
      (scalar * phaseRe value)
      (scalar * phaseIm value)⟩

/-- The coordinatewise real action makes the phase plane a real module. -/
noncomputable instance phaseScalarModuleReal :
    Module ℝ PhaseScalar where
  one_smul value := by
    change
      phaseMk (1 * phaseRe value) (1 * phaseIm value) =
        value
    simpa using (eq_phaseMk_coordinates value).symm
  mul_smul left right value := by
    change
      phaseMk ((left * right) * phaseRe value)
          ((left * right) * phaseIm value) =
        phaseMk (left * (right * phaseRe value))
          (left * (right * phaseIm value))
    congr 1 <;> ring
  smul_add scalar left right := by
    change
      phaseMk (scalar * phaseRe (left + right))
          (scalar * phaseIm (left + right)) =
        phaseMk (scalar * phaseRe left)
            (scalar * phaseIm left) +
          phaseMk (scalar * phaseRe right)
            (scalar * phaseIm right)
    rw [phaseRe_add, phaseIm_add, phaseMk_add]
    congr 1 <;> ring
  smul_zero scalar := by
    change
      phaseMk (scalar * phaseRe 0)
          (scalar * phaseIm 0) = 0
    simp
  add_smul left right value := by
    change
      phaseMk ((left + right) * phaseRe value)
          ((left + right) * phaseIm value) =
        phaseMk (left * phaseRe value)
            (left * phaseIm value) +
          phaseMk (right * phaseRe value)
            (right * phaseIm value)
    rw [phaseMk_add]
    congr 1 <;> ring
  zero_smul value := by
    change
      phaseMk (0 * phaseRe value)
          (0 * phaseIm value) = 0
    simp

/--
The existing `ℓ¹` phase norm is compatible with coordinatewise real
scaling.  Completeness was already proved in
`NativeSpectralEulerHalfPlane`.
-/
noncomputable instance phaseScalarNormedSpaceReal :
    NormedSpace ℝ PhaseScalar where
  norm_smul_le scalar value := by
    change
      ‖phaseMk (scalar * phaseRe value)
          (scalar * phaseIm value)‖ ≤
        ‖scalar‖ * ‖value‖
    rw [phaseNorm_eq, phaseNorm_eq]
    simp only [phaseRe_mk, phaseIm_mk,
      Real.norm_eq_abs, abs_mul]
    ring_nf
    exact le_rfl

/-! ## The oscillatory native Hat heat ray -/

/--
The native spectral Gamma integrand at `σ + τι`.

The real Mellin/heat amplitude is exactly the already proved
`nativeRealGammaIntegrand`; only the intrinsic two-channel phase rotation is
new.
-/
def nativeSpectralGammaIntegrand
    (σ τ time : ℝ) :
    PhaseScalar :=
  let amplitude :=
    nativeRealGammaIntegrand σ time
  let angle := τ * Real.log time
  phaseMk
    (amplitude * Real.cos angle)
    (amplitude * Real.sin angle)

/-- Pointwise phase norm bound by twice the real native Gamma integrand. -/
theorem norm_nativeSpectralGammaIntegrand_le
    {σ τ time : ℝ}
    (htime : 0 < time) :
    ‖nativeSpectralGammaIntegrand σ τ time‖ ≤
      2 * nativeRealGammaIntegrand σ time := by
  unfold nativeSpectralGammaIntegrand
  rw [phaseNorm_eq]
  simp only [phaseRe_mk, phaseIm_mk, abs_mul]
  have hamplitude :
      0 ≤ nativeRealGammaIntegrand σ time := by
    unfold nativeRealGammaIntegrand heatDamping
    exact mul_nonneg
      (Real.rpow_nonneg htime.le _)
      (Real.exp_nonneg _)
  rw [abs_of_nonneg hamplitude]
  nlinarith
    [Real.abs_cos_le_one (τ * Real.log time),
      Real.abs_sin_le_one (τ * Real.log time)]

/-- The spectral Gamma integrand is continuous on positive hierarchy time. -/
theorem continuousOn_nativeSpectralGammaIntegrand
    (σ τ : ℝ) :
    ContinuousOn
      (nativeSpectralGammaIntegrand σ τ)
      (Ioi 0) := by
  have hamplitude :
      ContinuousOn
        (nativeRealGammaIntegrand σ)
        (Ioi 0) := by
    apply ContinuousOn.mul
    · intro time htime
      exact
        (continuousAt_id.rpow_const
          (Or.inl htime.ne')).continuousWithinAt
    · intro time _
      unfold heatDamping
      fun_prop
  have hangle :
      ContinuousOn
        (fun time : ℝ => τ * Real.log time)
        (Ioi 0) := by
    exact
      (continuousOn_id.log
        (fun time htime => htime.ne')).const_mul τ
  have hre :
      ContinuousOn
        (fun time : ℝ =>
          nativeRealGammaIntegrand σ time *
            Real.cos (τ * Real.log time))
        (Ioi 0) :=
    hamplitude.mul
      (Real.continuous_cos.comp_continuousOn' hangle)
  have him :
      ContinuousOn
        (fun time : ℝ =>
          nativeRealGammaIntegrand σ time *
            Real.sin (τ * Real.log time))
        (Ioi 0) :=
    hamplitude.mul
      (Real.continuous_sin.comp_continuousOn' hangle)
  have hpair :
      ContinuousOn
        (fun time : ℝ =>
          (nativeRealGammaIntegrand σ time *
              Real.cos (τ * Real.log time),
            nativeRealGammaIntegrand σ time *
              Real.sin (τ * Real.log time)))
        (Ioi 0) :=
    hre.prodMk him
  have hlp :
      ContinuousOn
        (fun time : ℝ =>
          WithLp.toLp 1
            (nativeRealGammaIntegrand σ time *
                Real.cos (τ * Real.log time),
              nativeRealGammaIntegrand σ time *
                Real.sin (τ * Real.log time)))
        (Ioi 0) :=
    (WithLp.prod_continuous_toLp 1 ℝ ℝ).comp_continuousOn'
      hpair
  rw [show
      nativeSpectralGammaIntegrand σ τ =
        fun time =>
          phaseIsometryEquivPair.symm
            (WithLp.toLp 1
              (nativeRealGammaIntegrand σ time *
                  Real.cos (τ * Real.log time),
                nativeRealGammaIntegrand σ time *
                  Real.sin (τ * Real.log time))) by
    funext time
    rfl]
  exact
    phaseIsometryEquivPair.symm.continuous.comp_continuousOn'
      hlp

/--
The native spectral Gamma heat ray is Bochner integrable throughout the
positive half-plane `σ > 0`.
-/
theorem nativeSpectralGammaIntegrable
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    IntegrableOn
      (nativeSpectralGammaIntegrand σ τ)
      (Ioi 0) := by
  have hmajorant :
      IntegrableOn
        (fun time : ℝ =>
          2 * nativeRealGammaIntegrand σ time)
        (Ioi 0) :=
    (nativeRealGammaIntegrable hσ).const_mul 2
  apply hmajorant.mono'
  · exact
      (continuousOn_nativeSpectralGammaIntegrand σ τ)
        |>.aestronglyMeasurable measurableSet_Ioi
  · exact
      ae_restrict_of_forall_mem measurableSet_Ioi
        (fun time htime =>
          norm_nativeSpectralGammaIntegrand_le htime)

/-! ## The native spectral Gamma factor -/

/-- Bochner integral of the intrinsic spectral Hat heat ray. -/
def nativeSpectralGamma
    (σ τ : ℝ) :
    PhaseScalar :=
  ∫ time : ℝ in Ioi 0,
    nativeSpectralGammaIntegrand σ τ time

/-! ## Continuous linear coordinate maps -/

/-- The scalar-line insertion `x ↦ x + 0ι` as a continuous real-linear map. -/
noncomputable def realToPhaseContinuousLinearMap :
    ℝ →L[ℝ] PhaseScalar :=
  LinearMap.mkContinuous
    { toFun := fun value : ℝ =>
        phaseMk value 0
      map_add' := fun left right => by
        simpa using phaseMk_add left 0 right 0
      map_smul' := fun scalar value => by
        change
          phaseMk (scalar * value) 0 =
            phaseMk (scalar * value)
              (scalar * 0)
        simp }
    1
    (fun value => by
      rw [phaseNorm_eq]
      simp [Real.norm_eq_abs])

@[simp]
theorem realToPhaseContinuousLinearMap_apply
    (value : ℝ) :
    realToPhaseContinuousLinearMap value =
      realToPhaseHom value :=
  rfl

/-- Native phase conjugation as a continuous real-linear equivalence. -/
noncomputable def phaseConjContinuousLinearEquiv :
    PhaseScalar ≃L[ℝ] PhaseScalar :=
  { phaseConjAddEquiv.toLinearEquiv
      (fun scalar value => by
        rw [eq_phaseMk_coordinates value]
        change
          phaseMk
              (scalar * phaseRe (phaseMk
                (phaseRe value) (phaseIm value)))
              (-(scalar * phaseIm (phaseMk
                (phaseRe value) (phaseIm value)))) =
            phaseMk
              (scalar * phaseRe value)
              (scalar * (-phaseIm value))
        simp)
      with
    continuous_toFun :=
      phaseConj_isometry.continuous
    continuous_invFun :=
      phaseConj_isometry.continuous }

@[simp]
theorem phaseConjContinuousLinearEquiv_apply
    (value : PhaseScalar) :
    phaseConjContinuousLinearEquiv value =
      phaseConjScalar value :=
  rfl

/-! ## Conjugation and zero-phase agreement -/

/-- Reversing spectral phase conjugates the heat integrand pointwise. -/
theorem nativeSpectralGammaIntegrand_neg_phase
    (σ τ time : ℝ) :
    nativeSpectralGammaIntegrand σ (-τ) time =
      phaseConjScalar
        (nativeSpectralGammaIntegrand σ τ time) := by
  simp [nativeSpectralGammaIntegrand,
    phaseConjScalar]

/-- Native spectral Gamma respects phase conjugation. -/
theorem nativeSpectralGamma_neg_phase
    (σ τ : ℝ) :
    nativeSpectralGamma σ (-τ) =
      phaseConjScalar
        (nativeSpectralGamma σ τ) := by
  unfold nativeSpectralGamma
  rw [show
      (fun time : ℝ =>
        nativeSpectralGammaIntegrand σ (-τ) time) =
        fun time =>
          phaseConjContinuousLinearEquiv
            (nativeSpectralGammaIntegrand σ τ time) by
    funext time
    simp [nativeSpectralGammaIntegrand_neg_phase]]
  exact
    phaseConjContinuousLinearEquiv.integral_comp_comm
      (fun time : ℝ =>
        nativeSpectralGammaIntegrand σ τ time)

/-- At zero phase, the spectral integrand is exactly the real heat moment. -/
theorem nativeSpectralGammaIntegrand_zero_phase
    (σ time : ℝ) :
    nativeSpectralGammaIntegrand σ 0 time =
      realToPhaseHom
        (nativeRealGammaIntegrand σ time) := by
  simp [nativeSpectralGammaIntegrand,
    realToPhaseHom]

/--
At zero phase the native spectral Gamma factor agrees exactly with the
previously proved positive-real heat moment.
-/
theorem nativeSpectralGamma_zero_phase
    {σ : ℝ}
    (hσ : 0 < σ) :
    nativeSpectralGamma σ 0 =
      realToPhaseHom (nativeRealGamma σ) := by
  unfold nativeSpectralGamma nativeRealGamma
  rw [show
      (fun time : ℝ =>
        nativeSpectralGammaIntegrand σ 0 time) =
        fun time =>
          realToPhaseContinuousLinearMap
            (nativeRealGammaIntegrand σ time) by
    funext time
    simp [nativeSpectralGammaIntegrand_zero_phase]]
  exact
    realToPhaseContinuousLinearMap.integral_comp_comm
      (nativeRealGammaIntegrable hσ)

/--
The native spectral Gamma factor is controlled by the positive-real heat
moment.  The factor two is the direct bound supplied by the chosen `ℓ¹`
phase norm and the elementary bounds on sine and cosine.
-/
theorem norm_nativeSpectralGamma_le
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    ‖nativeSpectralGamma σ τ‖ ≤
      2 * nativeRealGamma σ := by
  have hmajorant :
      IntegrableOn
        (fun time : ℝ =>
          2 * nativeRealGammaIntegrand σ time)
        (Ioi 0) :=
    (nativeRealGammaIntegrable hσ).const_mul 2
  have hbound :
      ‖∫ time : ℝ in Ioi 0,
          nativeSpectralGammaIntegrand σ τ time‖ ≤
        ∫ time : ℝ in Ioi 0,
          2 * nativeRealGammaIntegrand σ time :=
    MeasureTheory.norm_integral_le_of_norm_le
      (f := fun time : ℝ =>
        nativeSpectralGammaIntegrand σ τ time)
      hmajorant
      (ae_restrict_of_forall_mem measurableSet_Ioi
        (fun time htime =>
          norm_nativeSpectralGammaIntegrand_le
            (τ := τ) htime))
  simpa [nativeSpectralGamma, nativeRealGamma,
    MeasureTheory.integral_const_mul] using hbound

/--
The zero-phase spectral construction agrees with `realGammaEEP` after both
are inserted into the same four-coordinate EEP parameter plane.
-/
theorem phaseToEEP_nativeSpectralGamma_zero_phase
    {σ : ℝ}
    (hσ : 0 < σ) :
    phaseToEEP (nativeSpectralGamma σ 0) =
      NativeSpectralParameterPlane.hatEmbed
        (realGammaEEP σ) := by
  rw [nativeSpectralGamma_zero_phase hσ]
  ext <;>
    simp [phaseToEEP, realToPhaseHom,
      realGammaEEP, nativeEEPScalar,
      NativeSpectralParameterPlane.hatEmbed,
      NativeSpectralParameterPlane.mk4]

/-! ## Positive-ray recurrence inherited by the spectral construction -/

/--
On the zero-phase ray, the spectral construction inherits the native heat
recurrence exactly.

The full two-channel identity
`Γ_EEP(σ + 1, τ) = (σ + τι) Γ_EEP(σ, τ)` requires a separate oscillatory
integration-by-parts theorem and is intentionally not asserted here.
-/
theorem nativeSpectralGamma_add_one_zero_phase
    {σ : ℝ}
    (hσ : 0 < σ) :
    nativeSpectralGamma (σ + 1) 0 =
      realToPhaseHom σ *
        nativeSpectralGamma σ 0 := by
  rw [nativeSpectralGamma_zero_phase
      (show 0 < σ + 1 by linarith),
    nativeSpectralGamma_zero_phase hσ,
    nativeRealGamma_add_one hσ]
  exact realToPhaseHom.map_mul σ
    (nativeRealGamma σ)

/-- Unit mass at the native spectral base point `(σ,τ) = (1,0)`. -/
@[simp]
theorem nativeSpectralGamma_one_zero :
    nativeSpectralGamma 1 0 = 1 := by
  rw [nativeSpectralGamma_zero_phase zero_lt_one,
    nativeRealGamma_one]
  exact realToPhaseHom.map_one

end

end NativeSpectralGammaEEP
end AnalyticEEP
end HatHull
end EEPRH
