import EEPRH.AnalyticEEP.NativeNeutralReservoirIntegral
import EEPRH.AnalyticEEP.NativeNormalizedOuterMellinAgreement
import EEPRH.AnalyticEEP.NativeCompletedXiEEP

/-!
# Unconditional outer agreement for the intrinsic EEP Xi function

The component theorems already establish:

* exact small-time inversion and neutral-reservoir integration;
* integrability of both reflected large-time channels;
* the normalized `t = πa` change of variables; and
* the phase-aware Gamma--Euler Mellin identity on `Re(s) > 1`.

This file composes those results.  It removes the hypothesis bundle from the
earlier interface theorem and records the unconditional outer-half-plane
agreement of the globally defined native `Xi_EEP`.

This is an identification of two intrinsic EEP presentations on their common
domain.  It is not a comparison with classical `Xi` and contains no
zero-location statement.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiOuterAgreement

open MeasureTheory Set
open NativeSpectralParameterPlane
open NativeSpectralThetaMellinBridge
open NativeSplitMellinContinuation
open NativeNeutralReservoirIntegral
open NativeNormalizedOuterMellinAgreement
open NativeCompletedXiEEP
open NativePhaseRationalReservoir

noncomputable section

/-- The two native presentations of `π⁻ˢ⸍²` are definitionally the same. -/
theorem nativePiHalfPowerInverse_eq_factor
    (σ τ : ℝ) :
    nativePiHalfPowerInverse σ τ =
      nativePiHalfPowerFactor σ τ := by
  unfold nativePiHalfPowerInverse nativePiHalfPowerFactor
  congr 2
  ring

/--
The globally defined native `Xi_EEP` agrees unconditionally with its
normalized outer Mellin presentation on `Re(s) > 1`.
-/
theorem nativeXiEEP_eq_nativeOuterMellinCompletion_of_one_lt
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    nativeXiEEP σ τ =
      nativeOuterMellinCompletion σ τ := by
  exact
    nativeXiEEP_eq_nativeOuterMellinCompletion
      hσ
      (normalizedThetaMellinDensity_integrableOn_small hσ)
      (normalizedThetaMellinDensity_integrableOn_large σ τ)
      (normalizedThetaMellinDensity_integrableOn_large
        (reflectedSigma σ) (-τ))
      (smallTimeMellinIdentity hσ)

/--
The same outer agreement in the native Gamma--Euler factorization.
-/
theorem nativeXiEEP_eq_nativeOuterGammaEulerCompletion_of_one_lt
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    nativeXiEEP σ τ =
      nativeOuterGammaEulerCompletion σ τ := by
  apply
    nativeXiEEP_eq_nativeOuterGammaEulerCompletion
      hσ
      (normalizedThetaMellinDensity_integrableOn_small hσ)
      (normalizedThetaMellinDensity_integrableOn_large σ τ)
      (normalizedThetaMellinDensity_integrableOn_large
        (reflectedSigma σ) (-τ))
      (smallTimeMellinIdentity hσ)
  simpa only [nativePiHalfPowerInverse_eq_factor] using
    (integral_normalizedThetaMellinDensity_eq_pi_factor
      (σ := σ) (τ := τ) hσ)

/--
Expanded unconditional formula, exposing the exact half normalization.
-/
theorem nativeXiEEP_eq_half_pole_piGammaEuler_of_one_lt
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    nativeXiEEP σ τ =
      nativeHalf *
        (nativeS σ τ * nativeSSubOne σ τ) *
        nativePiHalfPowerFactor σ τ *
        NativeSpectralGammaEEP.nativeSpectralGamma
          (σ / 2) (τ / 2) *
        NativeSpectralEulerHalfPlane.spectralAllNaturalValue σ τ := by
  rw [
    nativeXiEEP_eq_nativeOuterGammaEulerCompletion_of_one_lt hσ]
  unfold nativeOuterGammaEulerCompletion
  rw [nativePiHalfPowerInverse_eq_factor]

end

end NativeXiOuterAgreement
end AnalyticEEP
end HatHull
end EEPRH
