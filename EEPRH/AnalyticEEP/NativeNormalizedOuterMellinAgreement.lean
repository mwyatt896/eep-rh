import EEPRH.AnalyticEEP.NativeSplitMellinContinuation

/-!
# Exact agreement for the normalized outer Mellin channel

The split-continuation development uses the self-dual heat coordinate
`time = π * scale`, whereas the previously proved native Gamma--Euler bridge
is written in the original heat-time coordinate.  This file proves the exact
change of variables between those two presentations on the unconditional
half-plane `σ > 1`.

The normalization factor is represented intrinsically in `PhaseScalar`:

`π ^ (-(σ + τ ι) / 2)
  = π ^ (-σ / 2) · rotation (-(τ / 2) log π)`.

No classical complex Gamma, zeta, Xi, analytic-continuation, or
Riemann-hypothesis API is imported or used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeNormalizedOuterMellinAgreement

open scoped BigOperators Topology QuadraticAlgebra
open Filter MeasureTheory Set
open NativeSpectralEulerHalfPlane
open NativeSpectralGammaEEP
open NativeSpectralThetaMellinBridge
open NativeSplitMellinContinuation
open NativeRenormalizedEulerThetaBridge

noncomputable section

/-! ## The intrinsic `π⁻ˢ⸍²` phase factor -/

/--
The native phase representative of `π ^ (-(σ + τ ι) / 2)`.
-/
def nativePiHalfPowerFactor
    (σ τ : ℝ) :
    PhaseScalar :=
  realToPhaseHom (Real.pi ^ (-(σ / 2))) *
    nativePhaseRotation
      (-((τ / 2) * Real.log Real.pi))

/--
Pointwise normalization under `time = π * scale`.

The extra factor `π` here is the Jacobian which will subsequently cancel
the `π⁻¹` supplied by the change-of-variables theorem.
-/
theorem normalizedThetaMellinDensity_eq_pi_factor_mul
    {σ τ scale : ℝ}
    (hscale : 0 < scale) :
    normalizedThetaMellinDensity σ τ scale =
      realToPhaseHom
          (Real.pi ^ (1 - σ / 2)) *
        nativePhaseRotation
          (-((τ / 2) * Real.log Real.pi)) *
        renormalizedSpectralThetaMellin
          σ τ (Real.pi * scale) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpiscale : 0 < Real.pi * scale :=
    mul_pos hpi hscale
  have hrpow :
      (Real.pi * scale) ^ (σ / 2 - 1) =
        Real.pi ^ (σ / 2 - 1) *
          scale ^ (σ / 2 - 1) :=
    Real.mul_rpow hpi.le hscale.le
  have hlog :
      Real.log (Real.pi * scale) =
        Real.log Real.pi + Real.log scale :=
    Real.log_mul Real.pi_ne_zero hscale.ne'
  have hpiPowers :
      Real.pi ^ (1 - σ / 2) *
          Real.pi ^ (σ / 2 - 1) =
        1 := by
    rw [← Real.rpow_add hpi]
    norm_num
  unfold normalizedThetaMellinDensity
    renormalizedSpectralThetaMellin
  rw [hrpow, hlog,
    show
      τ / 2 *
          (Real.log Real.pi + Real.log scale) =
        τ / 2 * Real.log Real.pi +
          τ / 2 * Real.log scale by ring,
    nativePhaseRotation_add]
  have hphase :
      nativePhaseRotation
            (-((τ / 2) * Real.log Real.pi)) *
          nativePhaseRotation
            ((τ / 2) * Real.log Real.pi) =
        1 :=
    nativePhaseRotation_neg_mul
      ((τ / 2) * Real.log Real.pi)
  have hmapPi :
      realToPhaseHom
            (Real.pi ^ (1 - σ / 2)) *
          realToPhaseHom
            (Real.pi ^ (σ / 2 - 1)) =
        1 := by
    rw [← map_mul, hpiPowers, map_one]
  simp only [map_mul]
  calc
    realToPhaseHom (scale ^ (σ / 2 - 1)) *
          realToPhaseHom
            (renormalizedArithmeticTheta (Real.pi * scale)) *
          nativePhaseRotation ((τ / 2) * Real.log scale) =
      (realToPhaseHom
            (Real.pi ^ (1 - σ / 2)) *
          realToPhaseHom
            (Real.pi ^ (σ / 2 - 1))) *
        (nativePhaseRotation
              (-((τ / 2) * Real.log Real.pi)) *
            nativePhaseRotation
              ((τ / 2) * Real.log Real.pi)) *
        (realToPhaseHom (scale ^ (σ / 2 - 1)) *
            realToPhaseHom
              (renormalizedArithmeticTheta
                (Real.pi * scale)) *
            nativePhaseRotation
              ((τ / 2) * Real.log scale)) := by
      rw [hmapPi, hphase]
      simp
    _ =
      realToPhaseHom
          (Real.pi ^ (1 - σ / 2)) *
        nativePhaseRotation
          (-((τ / 2) * Real.log Real.pi)) *
        ((realToPhaseHom
              (Real.pi ^ (σ / 2 - 1)) *
            realToPhaseHom
              (scale ^ (σ / 2 - 1))) *
          realToPhaseHom
            (renormalizedArithmeticTheta (Real.pi * scale)) *
          (nativePhaseRotation
              ((τ / 2) * Real.log Real.pi) *
            nativePhaseRotation
              ((τ / 2) * Real.log scale))) := by
      ring

/--
The normalized outer Mellin integral is exactly the native
`π ^ (-(σ + τ ι) / 2)` multiple of the original heat-time integral.
-/
theorem integral_normalizedThetaMellinDensity_eq_pi_factor
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    (∫ scale : ℝ in Ioi 0,
      normalizedThetaMellinDensity σ τ scale) =
      nativePiHalfPowerFactor σ τ *
        (∫ time : ℝ in Ioi 0,
          renormalizedSpectralThetaMellin σ τ time) := by
  let preJacobian : PhaseScalar :=
    realToPhaseHom
        (Real.pi ^ (1 - σ / 2)) *
      nativePhaseRotation
        (-((τ / 2) * Real.log Real.pi))
  have houter :
      IntegrableOn
        (renormalizedSpectralThetaMellin σ τ)
        (Ioi 0) :=
    spectralOuterThetaMellinDensity_integrableOn hσ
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
        (by simpa only [mul_zero] using houter)
  have hchange :=
    integral_comp_mul_left_Ioi
      (renormalizedSpectralThetaMellin σ τ)
      0 Real.pi_pos
  have hchange' :
      (∫ scale : ℝ in Ioi 0,
        renormalizedSpectralThetaMellin
          σ τ (Real.pi * scale)) =
        Real.pi⁻¹ •
          (∫ time : ℝ in Ioi 0,
            renormalizedSpectralThetaMellin σ τ time) := by
    simpa only [mul_zero] using hchange
  calc
    (∫ scale : ℝ in Ioi 0,
      normalizedThetaMellinDensity σ τ scale) =
        ∫ scale : ℝ in Ioi 0,
          phaseMulLeftCLM preJacobian
            (renormalizedSpectralThetaMellin
              σ τ (Real.pi * scale)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro scale hscale
      change
        normalizedThetaMellinDensity σ τ scale =
          preJacobian *
            renormalizedSpectralThetaMellin
              σ τ (Real.pi * scale)
      exact
        normalizedThetaMellinDensity_eq_pi_factor_mul
          (σ := σ) (τ := τ) hscale
    _ =
        phaseMulLeftCLM preJacobian
          (∫ scale : ℝ in Ioi 0,
            renormalizedSpectralThetaMellin
              σ τ (Real.pi * scale)) := by
      exact
        (phaseMulLeftCLM preJacobian).integral_comp_comm hcomp
    _ =
        preJacobian *
          (Real.pi⁻¹ •
            (∫ time : ℝ in Ioi 0,
              renormalizedSpectralThetaMellin σ τ time)) := by
      rw [phaseMulLeftCLM_apply, hchange']
    _ =
        nativePiHalfPowerFactor σ τ *
          (∫ time : ℝ in Ioi 0,
            renormalizedSpectralThetaMellin σ τ time) := by
      rw [real_smul_phase_eq_mul]
      unfold preJacobian nativePiHalfPowerFactor
      have hpiPower :
          Real.pi ^ (1 - σ / 2) * Real.pi⁻¹ =
            Real.pi ^ (-(σ / 2)) := by
        rw [← Real.rpow_neg_one,
          ← Real.rpow_add Real.pi_pos]
        congr 1
        ring
      calc
        (realToPhaseHom (Real.pi ^ (1 - σ / 2)) *
              nativePhaseRotation
                (-((τ / 2) * Real.log Real.pi))) *
              (realToPhaseHom Real.pi⁻¹ *
                (∫ time : ℝ in Ioi 0,
                  renormalizedSpectralThetaMellin σ τ time)) =
            (realToPhaseHom (Real.pi ^ (1 - σ / 2)) *
                realToPhaseHom Real.pi⁻¹) *
              nativePhaseRotation
                (-((τ / 2) * Real.log Real.pi)) *
              (∫ time : ℝ in Ioi 0,
                renormalizedSpectralThetaMellin σ τ time) := by
          ring
        _ =
            realToPhaseHom (Real.pi ^ (-(σ / 2))) *
              nativePhaseRotation
                (-((τ / 2) * Real.log Real.pi)) *
              (∫ time : ℝ in Ioi 0,
                renormalizedSpectralThetaMellin σ τ time) := by
          rw [← map_mul, hpiPower]

/-! ## Exact Gamma--Euler agreement -/

/--
The normalized self-dual Mellin channel equals the intrinsic
Gamma--Euler product on the unconditional half-plane.
-/
theorem integral_normalizedThetaMellinDensity_eq_nativeGammaEuler
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    (∫ scale : ℝ in Ioi 0,
      normalizedThetaMellinDensity σ τ scale) =
      nativePiHalfPowerFactor σ τ *
        ((2 : PhaseScalar) *
          nativeSpectralGamma (σ / 2) (τ / 2) *
          spectralAllNaturalValue σ τ) := by
  rw [integral_normalizedThetaMellinDensity_eq_pi_factor hσ,
    integral_renormalizedSpectralThetaMellin_eq_nativeGammaEuler hσ]

/--
Equivalent association exposing the conventional leading factor `2`.
-/
theorem integral_normalizedThetaMellinDensity_eq_two_piGammaEuler
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    (∫ scale : ℝ in Ioi 0,
      normalizedThetaMellinDensity σ τ scale) =
      (2 : PhaseScalar) *
        nativePiHalfPowerFactor σ τ *
        nativeSpectralGamma (σ / 2) (τ / 2) *
        spectralAllNaturalValue σ τ := by
  rw [integral_normalizedThetaMellinDensity_eq_nativeGammaEuler hσ]
  ring

/-! ## EEP and completed legal-hierarchy transport -/

/-- The exact normalized agreement transported into the EEP parameter plane. -/
theorem eep_integral_normalizedThetaMellinDensity
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    phaseToEEP
        (∫ scale : ℝ in Ioi 0,
          normalizedThetaMellinDensity σ τ scale) =
      phaseToEEP
        ((2 : PhaseScalar) *
          nativePiHalfPowerFactor σ τ *
          nativeSpectralGamma (σ / 2) (τ / 2) *
          spectralAllNaturalValue σ τ) := by
  rw [integral_normalizedThetaMellinDensity_eq_two_piGammaEuler hσ]

/--
The same equality as an equality of coherent completed legal Hat
hierarchies.
-/
theorem legalHierarchy_integral_normalizedThetaMellinDensity
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    NativeEulerLegalHierarchyState.phaseLegalHierarchy
        (∫ scale : ℝ in Ioi 0,
          normalizedThetaMellinDensity σ τ scale) =
      NativeEulerLegalHierarchyState.phaseLegalHierarchy
        ((2 : PhaseScalar) *
          nativePiHalfPowerFactor σ τ *
          nativeSpectralGamma (σ / 2) (τ / 2) *
          spectralAllNaturalValue σ τ) := by
  rw [integral_normalizedThetaMellinDensity_eq_two_piGammaEuler hσ]

end

end NativeNormalizedOuterMellinAgreement
end AnalyticEEP
end HatHull
end EEPRH
