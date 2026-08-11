import EEPRH.AnalyticEEP.NativeEulerAPInfinitePrimeLogCompression
import EEPRH.AnalyticEEP.NativeEulerAPRelativeDeterminantSourceBlock
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Domain classification of the canonical prime source

The canonical prime source `p ↦ p⁻ˢ` is more regular than merely square
summable on the strict centered right half-plane.  Multiplication by
`1 + log p` is still square summable there, so the source lies in the natural
domain of the self-adjoint infinite prime-log generator.

At the centered boundary `re s = 1/2`, however, its squared norm is exactly
the divergent prime harmonic series.  Thus the critical boundary source is
not an ordinary Hilbert vector.  Any source-aware colligation valid on that
boundary must expose it through a boundary/rigged-Hilbert port rather than
insert it as a bounded internal vector.

No zero, critical-line conclusion, or spectral-admission premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPPrimeSourceDomainClassification

open scoped ENNReal lp LinearPMap

open EEPRH.Hat.AnalyticEEP.NativeInfinitePrimeHatTransfer
open NativePositiveRealEuler
open NativeEulerAPRelativeDeterminantSourceBlock
open NativeEulerAPPrimeLogGenerator
open NativeEulerAPInfinitePrimeLogOperator

noncomputable section

-- `PrimeIndex` is an authenticated abbreviation of `Nat.Primes` inherited
-- through two native layers.  The tactic-instance replay linter does not
-- unfold that abbreviation consistently inside real/complex cast rewrites;
-- the kernel checks below are unaffected.
set_option linter.tacticCheckInstances false

/-- A convenient positive exponent available exactly on the strict centered
right half-plane. -/
def primeSourceLogSlack (s : ℂ) : ℝ :=
  (2 * s.re - 1) / 4

theorem primeSourceLogSlack_pos
    {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    0 < primeSourceLogSlack s := by
  unfold primeSourceLogSlack
  linarith

/-- After spending two logarithmic slack factors, a genuine summable
power remains. -/
theorem one_lt_primeSourceWeightedExponent
    {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    1 < 2 * s.re - 2 * primeSourceLogSlack s := by
  unfold primeSourceLogSlack
  linarith

/-- The real logarithmically weighted square of the prime source is
summable throughout the strict centered right half-plane. -/
theorem summable_primeSource_logWeightedSquare
    {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    Summable (fun prime : PrimeIndex =>
      (1 + Real.log prime.1) ^ 2 *
        (prime.1 : ℝ) ^ (-2 * s.re)) := by
  let ε : ℝ := primeSourceLogSlack s
  let C : ℝ := 1 + ε⁻¹
  have hε : 0 < ε := primeSourceLogSlack_pos hs
  have hq :
      -(2 * s.re - 2 * ε) < (-1 : ℝ) := by
    change -(2 * s.re - 2 * primeSourceLogSlack s) < (-1 : ℝ)
    linarith [one_lt_primeSourceWeightedExponent hs]
  have hsum :
      Summable (fun prime : PrimeIndex =>
        (C ^ 2) *
          (prime.1 : ℝ) ^ (-(2 * s.re - 2 * ε))) :=
    (Nat.Primes.summable_rpow.mpr hq).mul_left (C ^ 2)
  refine hsum.of_nonneg_of_le (fun prime => by positivity) ?_
  intro prime
  have hp1 : (1 : ℝ) ≤ prime.1 := by
    exact_mod_cast prime.2.one_le
  have hp0 : (0 : ℝ) ≤ prime.1 := le_trans zero_le_one hp1
  have hpow1 : (1 : ℝ) ≤ (prime.1 : ℝ) ^ ε := by
    simpa using Real.one_rpow ε ▸
      Real.rpow_le_rpow (by norm_num) hp1 hε.le
  have hlog :
      Real.log prime.1 ≤ (prime.1 : ℝ) ^ ε / ε :=
    Real.log_natCast_le_rpow_div prime.1 hε
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hbase :
      0 ≤ 1 + Real.log prime.1 := by
    have hpReal : (1 : ℝ) ≤ (prime.1 : ℝ) := hp1
    exact add_nonneg zero_le_one (Real.log_nonneg hpReal)
  have hlinear :
      1 + Real.log prime.1 ≤ C * (prime.1 : ℝ) ^ ε := by
    dsimp [C]
    calc
      1 + Real.log prime.1
          ≤ (prime.1 : ℝ) ^ ε +
              (prime.1 : ℝ) ^ ε / ε :=
        add_le_add hpow1 hlog
      _ = (1 + ε⁻¹) * (prime.1 : ℝ) ^ ε := by
        field_simp [hε.ne']
  have hsquare :
      (1 + Real.log prime.1) ^ 2 ≤
        C ^ 2 * (prime.1 : ℝ) ^ (2 * ε) := by
    calc
      (1 + Real.log prime.1) ^ 2
          ≤ (C * (prime.1 : ℝ) ^ ε) ^ 2 :=
        pow_le_pow_left₀ hbase hlinear 2
      _ = C ^ 2 * (prime.1 : ℝ) ^ (2 * ε) := by
        rw [mul_pow]
        congr 1
        rw [show (2 : ℝ) * ε = ε * (2 : ℕ) by ring]
        exact (Real.rpow_mul_natCast hp0 ε 2).symm
  have hsource : 0 ≤ (prime.1 : ℝ) ^ (-2 * s.re) := by
    positivity
  calc
    (1 + Real.log prime.1) ^ 2 *
        (prime.1 : ℝ) ^ (-2 * s.re)
        ≤ (C ^ 2 * (prime.1 : ℝ) ^ (2 * ε)) *
            (prime.1 : ℝ) ^ (-2 * s.re) :=
      mul_le_mul_of_nonneg_right hsquare hsource
    _ = C ^ 2 *
        (prime.1 : ℝ) ^ (-(2 * s.re - 2 * ε)) := by
      have hpPos : (0 : ℝ) < prime.1 := by
        exact_mod_cast prime.2.pos
      rw [mul_assoc, ← Real.rpow_add hpPos]
      congr 2
      ring

/-- Multiplying the canonical source by the regularizer denominator remains
square summable. -/
theorem primeSourceRegularizerPreimageSequence_memℓp
    {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    Memℓp
      (fun prime : PrimeIndex =>
        (((1 + primeLogRate prime : ℝ) : ℂ) *
          (prime.1 : ℂ) ^ (-s))) 2 := by
  apply memℓp_gen
  have hsum := summable_primeSource_logWeightedSquare hs
  apply hsum.congr
  intro prime
  simp only [ENNReal.toReal_ofNat, Complex.norm_mul,
    Complex.norm_real]
  rw [Complex.norm_natCast_cpow_of_pos prime.2.pos]
  simp only [Complex.neg_re]
  change
    (1 + Real.log (prime.1 : ℝ)) ^ 2 *
        (prime.1 : ℝ) ^ (-2 * s.re) =
      (|1 + Real.log (prime.1 : ℝ)| *
        (prime.1 : ℝ) ^ (-s.re)) ^ 2
  have hp : (1 : ℝ) ≤ prime.1 := by
    exact_mod_cast prime.2.one_le
  have hbase : 0 ≤ 1 + Real.log (prime.1 : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg hp)
  rw [abs_of_nonneg hbase]
  have hpower :
      (prime.1 : ℝ) ^ (-2 * s.re) =
        ((prime.1 : ℝ) ^ (-s.re)) ^ 2 := by
    calc
      (prime.1 : ℝ) ^ (-2 * s.re) =
          (prime.1 : ℝ) ^ (-s.re * (2 : ℝ)) := by
        exact congrArg (fun exponent : ℝ =>
          (prime.1 : ℝ) ^ exponent) (by ring)
      _ = ((prime.1 : ℝ) ^ (-s.re)) ^ 2 := by
        simpa using
          Real.rpow_mul_natCast
            (Nat.cast_nonneg prime.1) (-s.re) 2
  rw [hpower]
  change
    (1 + Real.log (prime.1 : ℝ)) ^ 2 *
        ((prime.1 : ℝ) ^ (-s.re)) ^ 2 =
      Real.rpow
        ((1 + Real.log (prime.1 : ℝ)) *
          (prime.1 : ℝ) ^ (-s.re)) (2 : ℝ)
  calc
    (1 + Real.log (prime.1 : ℝ)) ^ 2 *
        ((prime.1 : ℝ) ^ (-s.re)) ^ 2 =
        ((1 + Real.log (prime.1 : ℝ)) *
          (prime.1 : ℝ) ^ (-s.re)) ^ 2 :=
      (mul_pow
        (1 + Real.log (prime.1 : ℝ))
        ((prime.1 : ℝ) ^ (-s.re)) 2).symm
    _ = Real.rpow
        ((1 + Real.log (prime.1 : ℝ)) *
          (prime.1 : ℝ) ^ (-s.re)) (2 : ℝ) :=
      (Real.rpow_natCast _ 2).symm

/-- The explicit Hilbert preimage under the prime-log regularizer. -/
def primeSourceRegularizerPreimage
    (s : ℂ) (hs : (1 : ℝ) / 2 < s.re) :
    InfinitePrimeLogHilbert :=
  ⟨fun prime =>
      (((1 + primeLogRate prime : ℝ) : ℂ) *
        (prime.1 : ℂ) ^ (-s)),
    primeSourceRegularizerPreimageSequence_memℓp hs⟩

/-- The regularizer sends the explicit preimage back to the canonical prime
source. -/
theorem primeLogRegularizer_primeSourcePreimage
    (s : ℂ) (hs : (1 : ℝ) / 2 < s.re) :
    primeLogRegularizer (primeSourceRegularizerPreimage s hs) =
      primeRelativeSourceVector s hs := by
  apply lp.ext
  funext prime
  simp [primeSourceRegularizerPreimage,
    primeLogRegularizerCoefficient]
  have hdenom : (1 + primeLogRate prime : ℝ) ≠ 0 := by
    linarith [primeLogRate_pos prime]
  have hdenomC : (1 + (primeLogRate prime : ℂ)) ≠ 0 := by
    exact_mod_cast hdenom
  push_cast
  field_simp [hdenomC]

/-- The canonical source is in the natural domain of the self-adjoint
prime-log generator throughout the strict centered right half-plane. -/
theorem primeRelativeSourceVector_mem_infinitePrimeLogDomain
    (s : ℂ) (hs : (1 : ℝ) / 2 < s.re) :
    primeRelativeSourceVector s hs ∈ infinitePrimeLogDomain := by
  exact ⟨primeSourceRegularizerPreimage s hs,
    primeLogRegularizer_primeSourcePreimage s hs⟩

/-- At centered real part `1/2`, the squared source norm is exactly `1/p`. -/
theorem primeSourceBoundarySquare_eq_one_div
    {s : ℂ} (hs : s.re = (1 : ℝ) / 2)
    (prime : PrimeIndex) :
    ‖(prime.1 : ℂ) ^ (-s)‖ ^ 2 = (1 / prime.1 : ℝ) := by
  rw [Complex.norm_natCast_cpow_of_pos prime.2.pos]
  simp only [Complex.neg_re, hs]
  change ((prime.1 : ℝ) ^ (-((1 : ℝ) / 2))) ^ 2 =
    (1 / prime.1 : ℝ)
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul (Nat.cast_nonneg prime.1)]
  convert Real.rpow_neg_one (prime.1 : ℝ) using 1 <;> try ring

/-- The centered-boundary prime source is not an ordinary `ℓ²` vector. -/
theorem not_memℓp_primeRelativeSourceSequence_on_centered_boundary
    {s : ℂ} (hs : s.re = (1 : ℝ) / 2) :
    ¬ Memℓp (primeRelativeSourceSequence s) 2 := by
  intro hmem
  have hsum :
      Summable (fun prime : PrimeIndex =>
        ‖primeRelativeSourceSequence s prime‖ ^ 2) := by
    simpa using hmem.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hone :
      Summable (fun prime : PrimeIndex => (1 / prime.1 : ℝ)) := by
    apply hsum.congr
    intro prime
    exact primeSourceBoundarySquare_eq_one_div hs prime
  exact Nat.Primes.not_summable_one_div hone

end

end NativeEulerAPPrimeSourceDomainClassification
end AnalyticEEP
end HatHull
end EEPRH
