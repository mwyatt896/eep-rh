import EEPRH.AnalyticEEP.NativeXiMellinEnergy

/-!
# Orthogonal-reservoir boundary for the native paired Mellin mode

The Hilbert-valued paired Mellin mode has two genuinely orthogonal coordinate
reservoirs: its real phase channel and its imaginary phase channel.  This
file packages their exact reconstruction and Pythagorean energy identity.

That coordinate split must not be confused with an orthogonal split of the
two arithmetic summands in `pairedLargeTimeDensity`.  At the centered real
parameter `(σ, τ) = (1/2, 0)`, the direct and reflected density summands
coincide and are nonzero at every positive scale.  Their Hat-mode
representatives therefore have nonzero self-overlap and are not orthogonal.

Thus the current carrier supplies an exact coordinate Pythagorean ledger,
but it does not yet supply the missing arithmetic direct/reflected reservoir
intertwiner.  No passivity, zero-location, or RH statement is asserted.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeMellinOrthogonalReservoirBoundary

open scoped Classical Topology RealInnerProductSpace
open NativeSpectralEulerHalfPlane
open NativeSpectralThetaMellinBridge
open NativeRenormalizedEulerThetaBridge
open NativeSplitMellinContinuation
open NativeSpectralHatCoupling
open NativeXiHatOperator
open NativeXiMellinEnergy

noncomputable section

/-! ## Exact orthogonal coordinate reservoirs -/

/-- Real-coordinate reservoir of the Hilbert-valued paired Mellin mode. -/
def pairedMellinHatRealReservoir
    (σ τ : ℝ) :
    SpectralHatHilbert :=
  spectralHatMk
    (spectralHatRe (pairedMellinHatMode σ τ))
    0

/-- Phase-coordinate reservoir of the Hilbert-valued paired Mellin mode. -/
def pairedMellinHatPhaseReservoir
    (σ τ : ℝ) :
    SpectralHatHilbert :=
  spectralHatMk
    0
    (spectralHatIm (pairedMellinHatMode σ τ))

/-- The two coordinate reservoirs reconstruct the paired Mellin Hat mode. -/
theorem pairedMellinHatMode_reconstruct
    (σ τ : ℝ) :
    pairedMellinHatRealReservoir σ τ +
        pairedMellinHatPhaseReservoir σ τ =
      pairedMellinHatMode σ τ := by
  apply spectralHat_ext <;>
    simp [pairedMellinHatRealReservoir,
      pairedMellinHatPhaseReservoir]

/-- The real and phase coordinate reservoirs are exactly orthogonal. -/
theorem pairedMellinHatReservoirs_orthogonal
    (σ τ : ℝ) :
    inner ℝ
        (pairedMellinHatRealReservoir σ τ)
        (pairedMellinHatPhaseReservoir σ τ) =
      0 := by
  rw [pairedMellinHatRealReservoir,
    pairedMellinHatPhaseReservoir,
    inner_spectralHatMk]
  simp

/-- Exact squared-norm Pythagorean ledger for the paired Mellin Hat mode. -/
theorem norm_pairedMellinHatMode_sq
    (σ τ : ℝ) :
    ‖pairedMellinHatMode σ τ‖ ^ 2 =
      ‖pairedMellinHatRealReservoir σ τ‖ ^ 2 +
        ‖pairedMellinHatPhaseReservoir σ τ‖ ^ 2 := by
  rw [← pairedMellinHatMode_reconstruct]
  simpa only [pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (pairedMellinHatRealReservoir σ τ)
      (pairedMellinHatPhaseReservoir σ τ)
      (pairedMellinHatReservoirs_orthogonal σ τ)

/-! ## The arithmetic direct/reflected summands are not generally orthogonal -/

/-- Hat-mode representative of the direct large-time Mellin density. -/
def directMellinHatDensityMode
    (σ τ scale : ℝ) :
    SpectralHatHilbert :=
  spectralHatMultiplicationOperator
    (normalizedThetaMellinDensity σ τ scale)
    xiOperatorTestState

/-- Hat-mode representative of the critically reflected Mellin density. -/
def reflectedMellinHatDensityMode
    (σ τ scale : ℝ) :
    SpectralHatHilbert :=
  spectralHatMultiplicationOperator
    (normalizedThetaMellinDensity
      (reflectedSigma σ) (-τ) scale)
    xiOperatorTestState

/-- At the centered real parameter the direct and reflected summands agree. -/
theorem centered_direct_eq_reflectedMellinHatDensityMode
    (scale : ℝ) :
    directMellinHatDensityMode
        (1 / 2 : ℝ) 0 scale =
      reflectedMellinHatDensityMode
        (1 / 2 : ℝ) 0 scale := by
  unfold directMellinHatDensityMode
    reflectedMellinHatDensityMode
  congr 2
  norm_num [reflectedSigma]

/--
The centered real direct density coefficient is nonzero at every positive
scale.
-/
theorem centered_normalizedThetaMellinDensity_ne_zero
    {scale : ℝ}
    (hscale : 0 < scale) :
    normalizedThetaMellinDensity
        (1 / 2 : ℝ) 0 scale ≠
      0 := by
  intro hzero
  have hre := congrArg phaseRe hzero
  unfold normalizedThetaMellinDensity at hre
  simp only [zero_div, zero_mul,
    nativePhaseRotation_zero, mul_one,
    realToPhaseHom_apply, phaseRe_mk,
    phaseRe_zero] at hre
  have hpower :
      0 < scale ^ ((1 / 2 : ℝ) / 2 - 1) :=
    Real.rpow_pos_of_pos hscale _
  have htheta :
      0 <
        renormalizedArithmeticTheta
          (Real.pi * scale) :=
    renormalizedArithmeticTheta_pos
      (mul_pos Real.pi_pos hscale)
  exact (mul_pos hpower htheta).ne' hre

/-- The centered direct Hat density mode is nonzero at positive scale. -/
theorem centered_directMellinHatDensityMode_ne_zero
    {scale : ℝ}
    (hscale : 0 < scale) :
    directMellinHatDensityMode
        (1 / 2 : ℝ) 0 scale ≠
      0 := by
  intro hzero
  apply
    centered_normalizedThetaMellinDensity_ne_zero
      hscale
  exact
    (spectralHatMultiplication_testState_eq_zero_iff
      (normalizedThetaMellinDensity
        (1 / 2 : ℝ) 0 scale)).mp hzero

/--
At the centered real parameter the direct/reflected summands are equal,
nonzero, and hence not orthogonal.
-/
theorem centered_direct_reflectedMellinHatDensityMode_not_orthogonal
    {scale : ℝ}
    (hscale : 0 < scale) :
    inner ℝ
        (directMellinHatDensityMode
          (1 / 2 : ℝ) 0 scale)
        (reflectedMellinHatDensityMode
          (1 / 2 : ℝ) 0 scale) ≠
      0 := by
  rw [← centered_direct_eq_reflectedMellinHatDensityMode]
  exact
    inner_self_ne_zero.mpr
      (centered_directMellinHatDensityMode_ne_zero
        hscale)

end

end NativeMellinOrthogonalReservoirBoundary
end AnalyticEEP
end HatHull
end EEPRH
