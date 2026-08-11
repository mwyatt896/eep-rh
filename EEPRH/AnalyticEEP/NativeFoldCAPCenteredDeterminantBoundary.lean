import EEPRH.AnalyticEEP.NativeFoldCAPHermitianFredholmRealization
import EEPRH.Analytic.SpectralLimit

/-!
# Boundary for a centered determinant built from the realized Fold/CAP flow

The Hermitian/Fredholm crosswalk identifies the finite source-coupled Fold
with a dynamical determinant.  It is natural to ask whether multiplying those
finite responses by cutoff-dependent normalizers can turn them directly into
the centered Hermitian approximants required by `EEPSpectralApproximation`.

This file proves that the answer is no, independently of every choice of
normalizer.  Every finite source response vanishes at `s = 0`, while the
entire completion has value `eepXi 0 = 1/2`.  Multiplication cannot remove
that finite zero, so neither pointwise nor locally uniform convergence on the
whole plane is possible.

The theorem does not obstruct the already-proved Euler-half-plane dynamical
determinant.  It isolates what a Hilbert--Polya completion must add: a genuine
global renormalized CAP operator whose finite centered determinants are not
mere scalar multiples of the raw Fold response.
-/

namespace EEPRH
namespace Hat
namespace AnalyticEEP
namespace NativeFoldCAPCenteredDeterminantBoundary

open Complex Filter Set Topology
open scoped Topology
open NativeSourceCoupledEulerTransfer
open NativeFoldCAPHermitianFredholmRealization

noncomputable section

/-- An arbitrary multiplicative normalization of the realized finite response. -/
def multiplicativelyNormalizedFoldCAPResponse
    (normalizer : ℕ → ℂ → ℂ)
    (cutoff : ℕ)
    (s : ℂ) : ℂ :=
  normalizer cutoff s *
    finiteFoldCAPFredholmResponse cutoff s

/-- Every multiplicatively normalized finite response still vanishes at zero. -/
@[simp]
theorem multiplicativelyNormalizedFoldCAPResponse_zero
    (normalizer : ℕ → ℂ → ℂ)
    (cutoff : ℕ) :
    multiplicativelyNormalizedFoldCAPResponse
        normalizer cutoff 0 = 0 := by
  rw [multiplicativelyNormalizedFoldCAPResponse,
    finiteFoldCAPFredholmResponse_eq_finiteEulerTransferResponse,
    finiteEulerTransferResponse_zero, mul_zero]

/-- No multiplicative normalization converges pointwise to Xi everywhere. -/
theorem not_pointwise_tendsto_multiplicativelyNormalizedFoldCAPResponse
    (normalizer : ℕ → ℂ → ℂ) :
    ¬ ∀ s : ℂ,
      Tendsto
        (fun cutoff : ℕ =>
          multiplicativelyNormalizedFoldCAPResponse
            normalizer cutoff s)
        atTop
        (nhds (eepXi s)) := by
  intro hpointwise
  have htarget := hpointwise 0
  have hzero :
      Tendsto
        (fun _cutoff : ℕ => (0 : ℂ))
        atTop
        (nhds 0) :=
    tendsto_const_nhds
  have heq :
      (fun cutoff : ℕ =>
          multiplicativelyNormalizedFoldCAPResponse
            normalizer cutoff 0) =
        (fun _cutoff : ℕ => (0 : ℂ)) := by
    funext cutoff
    exact
      multiplicativelyNormalizedFoldCAPResponse_zero
        normalizer cutoff
  rw [heq] at htarget
  have hXiZero : eepXi 0 = 0 :=
    tendsto_nhds_unique htarget hzero
  rw [eepXi_zero] at hXiZero
  norm_num at hXiZero

/--
In particular, no multiplicative normalization of the realized Fold/CAP
responses converges locally uniformly to Xi on the whole complex plane.
-/
theorem not_tendstoLocallyUniformly_multiplicativelyNormalizedFoldCAPResponse
    (normalizer : ℕ → ℂ → ℂ) :
    ¬ TendstoLocallyUniformly
        (fun cutoff s =>
          multiplicativelyNormalizedFoldCAPResponse
            normalizer cutoff s)
        eepXi
        atTop := by
  intro hlocal
  apply
    not_pointwise_tendsto_multiplicativelyNormalizedFoldCAPResponse
      normalizer
  intro s
  exact
    (tendstoLocallyUniformlyOn_univ.mpr hlocal).tendsto_at
      (mem_univ s)

/--
A proposed centered spectral approximation which identifies every finite
approximant with a scalar multiple of the realized Fold response is empty.
-/
structure DirectFoldCAPCenteredSpectralApproximation where
  spectral : EEPSpectralApproximation
  responseNormalizer : ℕ → ℂ → ℂ
  finiteIdentification :
    ∀ cutoff s,
      spectral.family.approximant cutoff s =
        multiplicativelyNormalizedFoldCAPResponse
          responseNormalizer cutoff s

/-- The raw Fold determinant cannot itself be the missing centered family. -/
theorem not_nonempty_directFoldCAPCenteredSpectralApproximation :
    ¬ Nonempty DirectFoldCAPCenteredSpectralApproximation := by
  rintro ⟨candidate⟩
  have htend :
      Tendsto
        (fun cutoff : ℕ =>
          candidate.spectral.family.approximant cutoff 0)
        atTop
        (nhds (eepXi 0)) :=
    (tendstoLocallyUniformlyOn_univ.mpr
      candidate.spectral.converges).tendsto_at
        (mem_univ 0)
  have heq :
      (fun cutoff : ℕ =>
          candidate.spectral.family.approximant cutoff 0) =
        (fun _cutoff : ℕ => (0 : ℂ)) := by
    funext cutoff
    rw [candidate.finiteIdentification cutoff 0]
    exact
      multiplicativelyNormalizedFoldCAPResponse_zero
        candidate.responseNormalizer cutoff
  rw [heq] at htend
  have hXiZero : eepXi 0 = 0 :=
    tendsto_nhds_unique htend tendsto_const_nhds
  rw [eepXi_zero] at hXiZero
  norm_num at hXiZero

end

end NativeFoldCAPCenteredDeterminantBoundary
end AnalyticEEP
end Hat
end EEPRH
