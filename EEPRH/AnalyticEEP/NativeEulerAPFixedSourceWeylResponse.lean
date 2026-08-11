import EEPRH.AnalyticEEP.NativeEulerAPFixedSourceSelfAdjointColligation
import EEPRH.AnalyticEEP.NativeEulerAPInfinitePrimeLogCompression

/-!
# Finite Weyl/Schur response of the fixed source colligation

This file computes the finite response of the parameter-independent
self-adjoint source junction.  The spectral parameter appears only when the
fixed operator is shifted.  Eliminating the finite prime channel leaves the
scalar Weyl denominator

`a - z - Σ |gₚ|² / (log p - z)`.

The calculation keeps the whole prime packet until the final scalar boundary
readout.  It is therefore an operator Schur calculation, not a scalar
encoding of the arithmetic state.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPFixedSourceWeylResponse

open scoped BigOperators ENNReal lp

open Complex
open NativeEulerAPInfinitePrimeLogOperator
open NativeEulerAPInfinitePrimeLogCompression
open NativeEulerAPRelativeDeterminantSourceBlock
open NativeEulerAPPrimeLogGenerator
open EEPRH.Hat.AnalyticEEP.NativePrimeOrbitTransfer
open EEPRH.Hat

noncomputable section

/-- Restriction of a fixed infinite source to a finite prime packet. -/
def finiteFixedSourceCoordinate
    {cutoff : ℕ} (source : InfinitePrimeLogHilbert)
    (prime : PrimeBelow cutoff) : ℂ :=
  source (primeBelowAsPrimeIndex prime)

/-- A nonreal spectral parameter misses every real prime-log diagonal. -/
theorem primeLog_sub_parameter_ne_zero
    {cutoff : ℕ} (prime : PrimeBelow cutoff)
    {z : ℂ} (hz : z.im ≠ 0) :
    (primeLogRate (primeBelowAsPrimeIndex prime) : ℂ) - z ≠ 0 := by
  intro heq
  have him := congrArg Complex.im heq
  simp at him
  exact hz him

/-- Prime packet obtained by eliminating the shifted finite prime channel. -/
def finiteFixedSourceSchurPrimePacket
    (cutoff : ℕ) (source : InfinitePrimeLogHilbert)
    (z scalar : ℂ) : PrimeBelow cutoff → ℂ :=
  fun prime =>
    -scalar * finiteFixedSourceCoordinate source prime /
      ((primeLogRate (primeBelowAsPrimeIndex prime) : ℂ) - z)

/-- Scalar Weyl denominator of the fixed source-aware finite colligation. -/
def finiteFixedSourceWeylDenominator
    (cutoff : ℕ) (source : InfinitePrimeLogHilbert)
    (anchor : ℝ) (z : ℂ) : ℂ :=
  (anchor : ℂ) - z -
    ∑ prime : PrimeBelow cutoff,
      (star (finiteFixedSourceCoordinate source prime) *
          finiteFixedSourceCoordinate source prime) /
        ((primeLogRate (primeBelowAsPrimeIndex prime) : ℂ) - z)

/-- Every prime row of the shifted colligation closes exactly after Schur
elimination. -/
theorem finiteFixedSourceSchurPrimePacket_closes
    (cutoff : ℕ) (source : InfinitePrimeLogHilbert)
    (z scalar : ℂ) (hz : z.im ≠ 0)
    (prime : PrimeBelow cutoff) :
    (((primeLogRate (primeBelowAsPrimeIndex prime) : ℂ) - z) *
        finiteFixedSourceSchurPrimePacket
          cutoff source z scalar prime) +
      scalar * finiteFixedSourceCoordinate source prime = 0 := by
  have hdenom := primeLog_sub_parameter_ne_zero prime hz
  unfold finiteFixedSourceSchurPrimePacket
  field_simp [hdenom]
  ring

/-- The scalar row is exactly multiplication by the Weyl denominator. -/
theorem finiteFixedSourceSchurScalarRow_eq
    (cutoff : ℕ) (source : InfinitePrimeLogHilbert)
    (anchor : ℝ) (z scalar : ℂ) :
    ((anchor : ℂ) - z) * scalar +
        ∑ prime : PrimeBelow cutoff,
          finiteFixedSourceSchurPrimePacket
              cutoff source z scalar prime *
            star (finiteFixedSourceCoordinate source prime) =
      scalar *
        finiteFixedSourceWeylDenominator
          cutoff source anchor z := by
  unfold finiteFixedSourceSchurPrimePacket
  unfold finiteFixedSourceWeylDenominator
  have hsum :
      (∑ prime : PrimeBelow cutoff,
        ((-scalar * finiteFixedSourceCoordinate source prime /
            ((primeLogRate
              (primeBelowAsPrimeIndex prime) : ℂ) - z)) *
          star (finiteFixedSourceCoordinate source prime)) =
        -scalar *
          ∑ prime : PrimeBelow cutoff,
            (star (finiteFixedSourceCoordinate source prime) *
                finiteFixedSourceCoordinate source prime) /
              ((primeLogRate
                (primeBelowAsPrimeIndex prime) : ℂ) - z)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro prime _
    ring
  rw [hsum]
  ring

/-- Vanishing of the finite Weyl denominator produces a genuine nonzero
shifted block solution whenever the scalar boundary coordinate is nonzero. -/
theorem finiteFixedSourceWeylDenominator_zero_gives_block_solution
    (cutoff : ℕ) (source : InfinitePrimeLogHilbert)
    (anchor : ℝ) (z scalar : ℂ)
    (hz : z.im ≠ 0)
    (hweyl : finiteFixedSourceWeylDenominator
      cutoff source anchor z = 0) :
    (∀ prime : PrimeBelow cutoff,
      (((primeLogRate (primeBelowAsPrimeIndex prime) : ℂ) - z) *
          finiteFixedSourceSchurPrimePacket
            cutoff source z scalar prime) +
        scalar * finiteFixedSourceCoordinate source prime = 0) ∧
      (((anchor : ℂ) - z) * scalar +
        ∑ prime : PrimeBelow cutoff,
          finiteFixedSourceSchurPrimePacket
              cutoff source z scalar prime *
            star (finiteFixedSourceCoordinate source prime) = 0) := by
  constructor
  · intro prime
    exact finiteFixedSourceSchurPrimePacket_closes
      cutoff source z scalar hz prime
  · rw [finiteFixedSourceSchurScalarRow_eq]
    rw [hweyl, mul_zero]

/-- Imaginary part of one self-adjoint source resolvent term.  The numerator
is a positive square, while the diagonal prime-log entry is real. -/
theorem fixedSourceResolventTerm_im
    (g z : ℂ) (rate : ℝ) :
    ((star g * g) / ((rate : ℂ) - z)).im =
      Complex.normSq g * z.im /
        Complex.normSq ((rate : ℂ) - z) := by
  rw [div_im]
  simp [Complex.normSq_apply]
  ring

/-- Positive mass multiplying the imaginary part of the spectral parameter
in the finite Weyl denominator. -/
def finiteFixedSourceWeylMass
    (cutoff : ℕ) (source : InfinitePrimeLogHilbert)
    (z : ℂ) : ℝ :=
  1 +
    ∑ prime : PrimeBelow cutoff,
      Complex.normSq (finiteFixedSourceCoordinate source prime) /
        Complex.normSq
          ((primeLogRate (primeBelowAsPrimeIndex prime) : ℂ) - z)

/-- The finite Weyl mass is strictly positive. -/
theorem finiteFixedSourceWeylMass_pos
    (cutoff : ℕ) (source : InfinitePrimeLogHilbert)
    (z : ℂ) :
    0 < finiteFixedSourceWeylMass cutoff source z := by
  unfold finiteFixedSourceWeylMass
  have hsum :
      0 ≤
        ∑ prime : PrimeBelow cutoff,
          Complex.normSq (finiteFixedSourceCoordinate source prime) /
            Complex.normSq
              ((primeLogRate (primeBelowAsPrimeIndex prime) : ℂ) - z) := by
    apply Finset.sum_nonneg
    intro prime _
    exact div_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  linarith

/-- Herglotz sign law for the finite fixed source response.  A self-adjoint
source colligation sends the upper half-plane to the lower half-plane, and
conversely. -/
theorem finiteFixedSourceWeylDenominator_im
    (cutoff : ℕ) (source : InfinitePrimeLogHilbert)
    (anchor : ℝ) (z : ℂ) :
    (finiteFixedSourceWeylDenominator cutoff source anchor z).im =
      -finiteFixedSourceWeylMass cutoff source z * z.im := by
  unfold finiteFixedSourceWeylDenominator
  unfold finiteFixedSourceWeylMass
  simp only [sub_im, ofReal_im, zero_sub]
  have hsum_im :
      (∑ prime : PrimeBelow cutoff,
          (star (finiteFixedSourceCoordinate source prime) *
              finiteFixedSourceCoordinate source prime) /
            ((primeLogRate (primeBelowAsPrimeIndex prime) : ℂ) - z)).im =
        ∑ prime : PrimeBelow cutoff,
          Complex.normSq (finiteFixedSourceCoordinate source prime) * z.im /
            Complex.normSq
              ((primeLogRate (primeBelowAsPrimeIndex prime) : ℂ) - z) := by
    change Complex.imCLM (∑ prime : PrimeBelow cutoff,
        (star (finiteFixedSourceCoordinate source prime) *
            finiteFixedSourceCoordinate source prime) /
          ((primeLogRate (primeBelowAsPrimeIndex prime) : ℂ) - z)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro prime _
    change (((star (finiteFixedSourceCoordinate source prime) *
        finiteFixedSourceCoordinate source prime) /
      ((primeLogRate (primeBelowAsPrimeIndex prime) : ℂ) - z)).im) = _
    exact fixedSourceResolventTerm_im
      (finiteFixedSourceCoordinate source prime) z
      (primeLogRate (primeBelowAsPrimeIndex prime))
  rw [hsum_im]
  have hfactor :
      (∑ prime : PrimeBelow cutoff,
          Complex.normSq (finiteFixedSourceCoordinate source prime) * z.im /
            Complex.normSq
              ((primeLogRate (primeBelowAsPrimeIndex prime) : ℂ) - z)) =
        (∑ prime : PrimeBelow cutoff,
          Complex.normSq (finiteFixedSourceCoordinate source prime) /
            Complex.normSq
              ((primeLogRate (primeBelowAsPrimeIndex prime) : ℂ) - z)) *
          z.im := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro prime _
    ring
  rw [hfactor]
  ring

/-- The finite Weyl response of the fixed self-adjoint source colligation has
no nonreal zero.  This is proved from the response formula itself, not assumed
as a spectral axiom. -/
theorem finiteFixedSourceWeylDenominator_ne_zero_of_im_ne_zero
    (cutoff : ℕ) (source : InfinitePrimeLogHilbert)
    (anchor : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    finiteFixedSourceWeylDenominator cutoff source anchor z ≠ 0 := by
  intro hzero
  have him :
      (finiteFixedSourceWeylDenominator cutoff source anchor z).im = 0 := by
    rw [hzero]
    exact zero_im
  rw [finiteFixedSourceWeylDenominator_im] at him
  have hmass := finiteFixedSourceWeylMass_pos cutoff source z
  have hprod : finiteFixedSourceWeylMass cutoff source z * z.im = 0 := by
    linarith
  exact hz ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt hmass))

end

end NativeEulerAPFixedSourceWeylResponse
end AnalyticEEP
end HatHull
end EEPRH
