import EEPRH.EEPXiCompletion
import EEPRH.AnalyticEEP.NativeClassicalEulerAgreement
import EEPRH.AnalyticEEP.NativeXiOuterAgreement
import EEPRH.AnalyticEEP.NativeXiHolomorphy

/-!
# Conservative comparison of native and classical completed Euler values

This module advances the comparison in
`NativeClassicalEulerAgreement` from the uncompleted Euler value to the
intrinsic pole-free native function `nativeXiEEP`.

Everything below is unconditional on the ordinary Euler half-plane
`1 < σ`.  The native small-time identity, the normalized `t = πa`
change of variables, and the Gamma--Euler Mellin identity discharge all
auxiliary integral hypotheses.  The resulting formula then replaces only
the native all-natural Dirichlet value by the faithfully inserted classical
`riemannZeta` value.

The development then proves that the intrinsic Gamma heat ray and `π`
normalization are exactly the faithful native insertions of the classical
`Gammaℝ` factors.  Consequently the native completed value agrees with the
faithfully inserted classical `eepXi` on `Re(s) > 1`, both in the phase field
and in the legal EEP hierarchy.  Globalization still requires a same-field
analytic-uniqueness bridge.  No statement about zeros or the Riemann
hypothesis occurs here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeClassicalXiAgreement

open scoped Topology QuadraticAlgebra
open Complex MeasureTheory Set
open NativeSpectralEulerHalfPlane
open NativeSpectralGammaEEP
open NativeSpectralThetaMellinBridge
open NativeSplitMellinContinuation
open NativeNormalizedOuterMellinAgreement
open NativeCompletedXiEEP
open NativeXiOuterAgreement
open NativeClassicalEulerAgreement
open ClassicalAnalyticLegalHierarchyState
open NativePhaseRationalReservoir
open NativePhaseAnalyticity

noncomputable section

/-! ## Unconditional native outer agreement -/

/--
The split native definition and the normalized outer Mellin definition agree
on `σ > 1`, with every former integrability and small-time premise discharged
by the native theta-reciprocity development.
-/
theorem nativeXiEEP_eq_nativeOuterMellinCompletion_unconditional
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    nativeXiEEP σ τ =
      nativeOuterMellinCompletion σ τ := by
  exact
    nativeXiEEP_eq_nativeOuterMellinCompletion_of_one_lt hσ

/--
The native completed function is exactly its normalized native
Gamma--Euler expression on `σ > 1`.  In particular, the previous conditional
normalization theorem now has no remaining hypotheses.
-/
theorem nativeXiEEP_eq_nativeOuterGammaEulerCompletion_unconditional
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    nativeXiEEP σ τ =
      nativeOuterGammaEulerCompletion σ τ := by
  exact
    nativeXiEEP_eq_nativeOuterGammaEulerCompletion_of_one_lt hσ

/-! ## Conservative comparison of the native Gamma ray -/

/--
The faithful classical-to-native phase insertion, bundled as a continuous
real-linear map so that it commutes with Bochner integration.
-/
noncomputable def complexToNativePhaseCLM :
    ℂ →L[ℝ] PhaseScalar :=
  phaseMkContinuousLinearMap.comp
    Complex.equivRealProdCLM.toContinuousLinearMap

@[simp]
theorem complexToNativePhaseCLM_apply
    (value : ℂ) :
    complexToNativePhaseCLM value =
      complexToNativePhase value := by
  rfl

/--
For positive heat time, the classical complex Gamma kernel enters the native
phase carrier as exactly the intrinsic spectral Gamma kernel.
-/
theorem complexToNativePhase_gammaKernel
    {σ τ time : ℝ}
    (htime : 0 < time) :
    complexToNativePhase
        (((Real.exp (-time) : ℝ) : ℂ) *
          (time : ℂ) ^
            (classicalSpectralPoint σ τ - 1)) =
      nativeSpectralGammaIntegrand σ τ time := by
  have htimeC : (time : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr htime.ne'
  have hlogRe :
      (Complex.log (time : ℂ)).re =
        Real.log time :=
    Complex.log_ofReal_re _
  have hlogIm :
      (Complex.log (time : ℂ)).im = 0 := by
    rw [Complex.log_im]
    exact
      Complex.arg_ofReal_of_nonneg htime.le
  rw [complexToNativePhase_apply]
  unfold nativeSpectralGammaIntegrand
    nativeRealGammaIntegrand
    heatDamping
  rw [Complex.cpow_def_of_ne_zero htimeC]
  congr 1
  · rw [Complex.mul_re, Complex.exp_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    simp [classicalSpectralPoint, hlogRe, hlogIm,
      Real.rpow_def_of_pos htime]
    ring
  · rw [Complex.mul_im, Complex.exp_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, zero_add]
    simp [classicalSpectralPoint, hlogRe, hlogIm,
      Real.rpow_def_of_pos htime]
    ring

/--
On the classical convergence half-plane, the ordinary complex Gamma value
enters the native phase carrier as exactly the intrinsic native spectral
Gamma value.  The proof compares the two heat kernels and commutes the
faithful continuous-linear insertion through the Bochner integral.
-/
theorem complexToNativePhase_Gamma_eq_nativeSpectralGamma
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    complexToNativePhase
        (Complex.Gamma
          (classicalSpectralPoint σ τ)) =
      nativeSpectralGamma σ τ := by
  have hsRe :
      0 <
        (classicalSpectralPoint σ τ).re := by
    simpa [classicalSpectralPoint] using hσ
  rw [Complex.Gamma_eq_integral hsRe]
  unfold Complex.GammaIntegral nativeSpectralGamma
  change
    complexToNativePhaseCLM
        (∫ time : ℝ in Ioi 0,
          ((Real.exp (-time) : ℝ) : ℂ) *
            (time : ℂ) ^
              (classicalSpectralPoint σ τ - 1)) =
      ∫ time : ℝ in Ioi 0,
        nativeSpectralGammaIntegrand σ τ time
  rw [←
    complexToNativePhaseCLM.integral_comp_comm
      (Complex.GammaIntegral_convergent hsRe)]
  apply integral_congr_ae
  filter_upwards
      [ae_restrict_mem measurableSet_Ioi] with time htime
  exact
    complexToNativePhase_gammaKernel htime

/-! ## Conservative classical `π` normalization -/

/--
The classical factor `π ^ (-s/2)` enters the native phase carrier as the
intrinsic EEP `π` normalization.  This is an equality in the native phase
field, not a coordinate-level approximation.
-/
theorem complexToNativePhase_pi_cpow_neg_half_spectralPoint
    (σ τ : ℝ) :
    complexToNativePhase
        ((Real.pi : ℂ) ^
          (-(classicalSpectralPoint σ τ) / 2)) =
      nativePiHalfPowerFactor σ τ := by
  have hpiC : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  have hlogRe :
      (Complex.log (Real.pi : ℂ)).re =
        Real.log Real.pi :=
    Complex.log_ofReal_re _
  have hlogIm :
      (Complex.log (Real.pi : ℂ)).im = 0 := by
    rw [Complex.log_im]
    exact
      Complex.arg_ofReal_of_nonneg Real.pi_pos.le
  rw [Complex.cpow_def_of_ne_zero hpiC]
  rw [complexToNativePhase_apply]
  unfold nativePiHalfPowerFactor
    nativePhaseRotation
  rw [realToPhaseHom_apply, phaseMk_mul]
  congr 1
  all_goals
    simp only [zero_mul, sub_zero, zero_add, add_zero]
  · change
      (Complex.exp
          (Complex.log (Real.pi : ℂ) *
            (-(classicalSpectralPoint σ τ) / 2))).re =
        Real.pi ^ (-(σ / 2)) *
          Real.cos (-((τ / 2) * Real.log Real.pi))
    rw [Complex.exp_re]
    simp [classicalSpectralPoint, hlogRe, hlogIm,
      Real.rpow_def_of_pos Real.pi_pos]
    rw [show
        Real.log Real.pi * (-σ / 2) =
          -(Real.log Real.pi * (σ / 2)) by ring]
    rw [show
        Real.log Real.pi * (-τ / 2) =
          -(τ / 2 * Real.log Real.pi) by ring,
      Real.cos_neg]
  · change
      (Complex.exp
          (Complex.log (Real.pi : ℂ) *
            (-(classicalSpectralPoint σ τ) / 2))).im =
        Real.pi ^ (-(σ / 2)) *
          Real.sin (-((τ / 2) * Real.log Real.pi))
    rw [Complex.exp_im]
    simp [classicalSpectralPoint, hlogRe, hlogIm,
      Real.rpow_def_of_pos Real.pi_pos]
    rw [show
        Real.log Real.pi * (-σ / 2) =
          -(Real.log Real.pi * (σ / 2)) by ring]
    rw [show
        Real.log Real.pi * (-τ / 2) =
          -(τ / 2 * Real.log Real.pi) by ring,
      Real.sin_neg]
    ring

/--
The complete classical real-place Gamma factor enters the native EEP phase
field as the product of the intrinsic `π` normalization and native spectral
Gamma ray.
-/
theorem complexToNativePhase_GammaR_eq_nativeArchimedean
    {σ τ : ℝ}
    (hσ : 0 < σ) :
    complexToNativePhase
        (Complex.Gammaℝ
          (classicalSpectralPoint σ τ)) =
      nativePiHalfPowerFactor σ τ *
        nativeSpectralGamma (σ / 2) (τ / 2) := by
  have hhalf : 0 < σ / 2 := by
    linarith
  rw [Complex.Gammaℝ_def, map_mul]
  rw [
    complexToNativePhase_pi_cpow_neg_half_spectralPoint]
  have hpoint :
      classicalSpectralPoint σ τ / 2 =
        classicalSpectralPoint (σ / 2) (τ / 2) := by
    unfold classicalSpectralPoint
    push_cast
    ring
  rw [hpoint]
  rw [
    complexToNativePhase_Gamma_eq_nativeSpectralGamma
      hhalf]

/-! ## Exact entry of the classical spectral parameter -/

@[simp]
theorem complexToNativePhase_classicalSpectralPoint
    (σ τ : ℝ) :
    complexToNativePhase
        (classicalSpectralPoint σ τ) =
      nativeS σ τ := by
  unfold classicalSpectralPoint nativeS
  rw [complexToNativePhase_apply]
  simp

@[simp]
theorem complexToNativePhase_classicalSpectralPoint_sub_one
    (σ τ : ℝ) :
    complexToNativePhase
        (classicalSpectralPoint σ τ - 1) =
      nativeSSubOne σ τ := by
  rw [map_sub, map_one,
    complexToNativePhase_classicalSpectralPoint]
  rfl

@[simp]
theorem complexToNativePhase_one_half :
    complexToNativePhase (1 / 2 : ℂ) =
      nativeHalf := by
  rw [complexToNativePhase_apply,
    nativeHalf, realToPhaseHom_apply]
  norm_num

/-! ## Conservative classical zeta insertion -/

/--
On the Euler half-plane, `nativeXiEEP` is the exact native Archimedean
completion multiplied by the faithfully inserted classical zeta value.

This is stronger than merely comparing decoded coordinates: both sides are
equal as elements of the native phase field.  It is still intentionally
weaker than identifying the whole expression with classical `eepXi`, because
the native Archimedean factor has not been replaced by a classical one.
-/
theorem nativeXiEEP_eq_nativeArchimedean_mul_classicalZeta
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    nativeXiEEP σ τ =
      nativeHalf *
        (nativeS σ τ * nativeSSubOne σ τ) *
        nativePiHalfPowerInverse σ τ *
        nativeSpectralGamma (σ / 2) (τ / 2) *
        complexToNativePhase
          (riemannZeta
            (classicalSpectralPoint σ τ)) := by
  rw [
    nativeXiEEP_eq_nativeOuterGammaEulerCompletion_unconditional
      hσ]
  unfold nativeOuterGammaEulerCompletion
  rw [
    complexToNativePhase_riemannZeta_eq_spectralAllNaturalValue
      hσ]

/-! ## Exact completed-Xi agreement on the common Euler half-plane -/

/--
On `Re(s) > 1`, the intrinsic native completed function is exactly the
faithful EEP insertion of the classical entire completed function `eepXi`.

This theorem closes every value-level comparison on the common convergence
domain: the prime Euler value, the Gamma heat ray, the `π` normalization,
the pole factor, and the half normalization.  It does not use analytic
continuation and makes no assertion about zero locations.
-/
theorem nativeXiEEP_eq_complexToNativePhase_eepXi_of_one_lt
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    nativeXiEEP σ τ =
      complexToNativePhase
        (EEPRH.Hat.eepXi
          (classicalSpectralPoint σ τ)) := by
  let s := classicalSpectralPoint σ τ
  have hsRe : 1 < s.re := by
    simpa [s] using hσ
  have hs0 : s ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp [s] at hre
    linarith
  have hs1 : s ≠ 1 := by
    intro hone
    have hre := congrArg Complex.re hone
    simp [s] at hre
    linarith
  have hclassical :
      EEPRH.Hat.eepXi s =
        (1 / 2 : ℂ) *
          (s * (s - 1)) *
          Complex.Gammaℝ s *
          riemannZeta s := by
    calc
      EEPRH.Hat.eepXi s =
          (s * (s - 1) *
            completedRiemannZeta s) / 2 :=
        EEPRH.Hat.eepXi_eq_completed hs0 hs1
      _ =
          (s * (s - 1) *
            (Complex.Gammaℝ s * riemannZeta s)) / 2 := by
        rw [
          EEPRH.Hat.gamma_mul_riemannZeta_eq_completed
            hsRe]
      _ =
          (1 / 2 : ℂ) *
            (s * (s - 1)) *
            Complex.Gammaℝ s *
            riemannZeta s := by
        ring
  rw [
    nativeXiEEP_eq_nativeArchimedean_mul_classicalZeta
      hσ]
  rw [show
      classicalSpectralPoint σ τ = s by rfl,
    hclassical]
  dsimp [s]
  change
    nativeHalf *
          (nativeS σ τ * nativeSSubOne σ τ) *
          nativePiHalfPowerInverse σ τ *
          nativeSpectralGamma (σ / 2) (τ / 2) *
          complexToNativePhase
            (riemannZeta
              (classicalSpectralPoint σ τ)) =
      complexToNativePhase
        ((1 / 2 : ℂ) *
          (classicalSpectralPoint σ τ *
            (classicalSpectralPoint σ τ - 1)) *
          Complex.Gammaℝ
            (classicalSpectralPoint σ τ) *
          riemannZeta
            (classicalSpectralPoint σ τ))
  simp only [map_mul,
    complexToNativePhase_one_half,
    complexToNativePhase_classicalSpectralPoint,
    complexToNativePhase_classicalSpectralPoint_sub_one]
  rw [
    complexToNativePhase_GammaR_eq_nativeArchimedean
      (show 0 < σ by linarith)]
  rw [nativePiHalfPowerInverse_eq_factor]
  ring

/--
The same completed comparison transported into the four-coordinate EEP
carrier.  No coordinate decoder is introduced.
-/
theorem nativeXiEEPCell_eq_nativeArchimedean_mul_classicalZeta
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    nativeXiEEPCell σ τ =
      phaseToEEP
        (nativeHalf *
          (nativeS σ τ * nativeSSubOne σ τ) *
          nativePiHalfPowerInverse σ τ *
          nativeSpectralGamma (σ / 2) (τ / 2) *
          complexToNativePhase
            (riemannZeta
              (classicalSpectralPoint σ τ))) := by
  unfold nativeXiEEPCell
  rw [nativeXiEEP_eq_nativeArchimedean_mul_classicalZeta hσ]

/--
The exact completed comparison transported into the four-coordinate EEP
carrier.  The classical value enters only through the faithful EEP insertion;
no coordinate decoder or projection out of EEP is used.
-/
theorem nativeXiEEPCell_eq_complexToNativePhase_eepXi_of_one_lt
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    nativeXiEEPCell σ τ =
      phaseToEEP
        (complexToNativePhase
          (EEPRH.Hat.eepXi
            (classicalSpectralPoint σ τ))) := by
  unfold nativeXiEEPCell
  rw [
    nativeXiEEP_eq_complexToNativePhase_eepXi_of_one_lt
      hσ]

/--
The completed legal hierarchy packages agree on the same half-plane.
-/
theorem nativeXiEEPLegalHierarchy_eq_nativeArchimedean_mul_classicalZeta
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    nativeXiEEPLegalHierarchy σ τ =
      NativeEulerLegalHierarchyState.phaseLegalHierarchy
        (nativeHalf *
          (nativeS σ τ * nativeSSubOne σ τ) *
          nativePiHalfPowerInverse σ τ *
          nativeSpectralGamma (σ / 2) (τ / 2) *
          complexToNativePhase
            (riemannZeta
              (classicalSpectralPoint σ τ))) := by
  unfold nativeXiEEPLegalHierarchy
  rw [nativeXiEEP_eq_nativeArchimedean_mul_classicalZeta hσ]

/--
The intrinsic completed EEP legal hierarchy is exactly the legal hierarchy
obtained by faithfully inserting the classical completed value on
`Re(s) > 1`.
-/
theorem nativeXiEEPLegalHierarchy_eq_classical_eepXi_of_one_lt
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    nativeXiEEPLegalHierarchy σ τ =
      classicalValueLegalHierarchy
        (EEPRH.Hat.eepXi
          (classicalSpectralPoint σ τ)) := by
  unfold nativeXiEEPLegalHierarchy
    classicalValueLegalHierarchy
  rw [
    nativeXiEEP_eq_complexToNativePhase_eepXi_of_one_lt
      hσ]

end

end NativeClassicalXiAgreement
end AnalyticEEP
end HatHull
end EEPRH
