import EEPRH.AnalyticEEP.NativeEulerAPFixedSourceWeylResponse

/-!
# Infinite Weyl response of the fixed source colligation

The finite Schur calculation is completed here by passing to the genuine
infinite prime carrier.  For every nonreal spectral parameter, the resolvent
series is absolutely summable because the fixed source is square summable
and every real prime-log diagonal stays at least `|im z|` away from `z`.

The infinite response is therefore the limit of its finite prime-packet
compressions.  No Euler zero, critical-line statement, or theta/Xi
identification enters this construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPInfiniteFixedSourceWeylResponse

open scoped BigOperators ENNReal lp

open Complex Filter Topology
open NativeEulerAPFixedSourceWeylResponse
open NativeEulerAPInfinitePrimeLogOperator
open NativeEulerAPInfinitePrimeLogCompression
open NativeEulerAPRelativeDeterminantSourceBlock
open NativeEulerAPPrimeLogGenerator
open EEPRH.Hat

noncomputable section

set_option maxHeartbeats 100000

/-- One diagonal resolvent contribution of the fixed source vector. -/
def infiniteFixedSourceResolventTerm
    (source : InfinitePrimeLogHilbert) (z : ℂ)
    (prime : Nat.Primes) : ℂ :=
  (star (source prime) * source prime) /
    ((primeLogRate prime : ℂ) - z)

/-- A nonreal parameter gives an absolutely summable prime resolvent
series. -/
theorem summable_infiniteFixedSourceResolventTerm
    (source : InfinitePrimeLogHilbert) (z : ℂ)
    (hz : z.im ≠ 0) :
    Summable (infiniteFixedSourceResolventTerm source z) := by
  have hsq :
      Summable (fun prime : Nat.Primes => ‖source prime‖ ^ 2) := by
    simpa using (lp.memℓp source).summable (by norm_num)
  apply Summable.of_norm_bounded (hsq.mul_left |z.im|⁻¹)
  intro prime
  have him : |z.im| ≤ ‖(primeLogRate prime : ℂ) - z‖ := by
    have h := Complex.abs_im_le_norm ((primeLogRate prime : ℂ) - z)
    simpa using h
  have hpos : 0 < |z.im| := abs_pos.mpr hz
  calc
    ‖infiniteFixedSourceResolventTerm source z prime‖ =
        ‖source prime‖ ^ 2 /
          ‖(primeLogRate prime : ℂ) - z‖ := by
      unfold infiniteFixedSourceResolventTerm
      rw [norm_div, norm_mul, norm_star]
      ring
    _ ≤ ‖source prime‖ ^ 2 / |z.im| := by
      exact div_le_div_of_nonneg_left (sq_nonneg _) hpos him
    _ = |z.im|⁻¹ * ‖source prime‖ ^ 2 := by
      rw [div_eq_inv_mul]

/-- Fixed-source Weyl denominator on one arbitrary finite prime packet. -/
def finitePacketFixedSourceWeylDenominator
    (packet : Finset Nat.Primes)
    (source : InfinitePrimeLogHilbert)
    (anchor : ℝ) (z : ℂ) : ℂ :=
  (anchor : ℂ) - z -
    ∑ prime ∈ packet, infiniteFixedSourceResolventTerm source z prime

/-- Infinite Weyl denominator of the fixed self-adjoint source
colligation. -/
def infiniteFixedSourceWeylDenominator
    (source : InfinitePrimeLogHilbert)
  (anchor : ℝ) (z : ℂ) : ℂ :=
  (anchor : ℂ) - z -
    ∑' prime : Nat.Primes,
      infiniteFixedSourceResolventTerm source z prime

/-- Positive infinite Weyl mass. -/
def infiniteFixedSourceWeylMass
    (source : InfinitePrimeLogHilbert) (z : ℂ) : ℝ :=
  1 +
    ∑' prime : Nat.Primes,
      Complex.normSq (source prime) /
        Complex.normSq ((primeLogRate prime : ℂ) - z)

/-- The positive resolvent weights are summable away from the real axis. -/
theorem summable_infiniteFixedSourceWeylWeight
    (source : InfinitePrimeLogHilbert) (z : ℂ)
    (hz : z.im ≠ 0) :
    Summable (fun prime : Nat.Primes =>
      Complex.normSq (source prime) /
        Complex.normSq ((primeLogRate prime : ℂ) - z)) := by
  have him : Summable (fun prime : Nat.Primes =>
      (infiniteFixedSourceResolventTerm source z prime).im) :=
    (summable_infiniteFixedSourceResolventTerm source z hz).map
      Complex.imCLM Complex.imCLM.continuous
  have hscaled := him.mul_left (z.im)⁻¹
  apply hscaled.congr
  intro prime
  unfold infiniteFixedSourceResolventTerm
  rw [fixedSourceResolventTerm_im]
  field_simp [hz]

/-- The infinite Weyl mass is strictly positive. -/
theorem infiniteFixedSourceWeylMass_pos
    (source : InfinitePrimeLogHilbert) (z : ℂ) :
    0 < infiniteFixedSourceWeylMass source z := by
  unfold infiniteFixedSourceWeylMass
  have hnonneg :
      0 ≤ ∑' prime : Nat.Primes,
        Complex.normSq (source prime) /
          Complex.normSq ((primeLogRate prime : ℂ) - z) := by
    apply tsum_nonneg
    intro prime
    exact div_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  linarith

/-- Infinite Herglotz sign identity of the fixed self-adjoint source
colligation. -/
theorem infiniteFixedSourceWeylDenominator_im
    (source : InfinitePrimeLogHilbert)
    (anchor : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    (infiniteFixedSourceWeylDenominator source anchor z).im =
      -infiniteFixedSourceWeylMass source z * z.im := by
  have hterm := summable_infiniteFixedSourceResolventTerm source z hz
  have himap := Complex.imCLM.map_tsum hterm
  change
    (∑' prime : Nat.Primes,
      infiniteFixedSourceResolventTerm source z prime).im =
      ∑' prime : Nat.Primes,
        (infiniteFixedSourceResolventTerm source z prime).im at himap
  have hweighted :
      (∑' prime : Nat.Primes,
          (infiniteFixedSourceResolventTerm source z prime).im) =
        (∑' prime : Nat.Primes,
          Complex.normSq (source prime) /
            Complex.normSq ((primeLogRate prime : ℂ) - z)) * z.im := by
    calc
      (∑' prime : Nat.Primes,
          (infiniteFixedSourceResolventTerm source z prime).im) =
          ∑' prime : Nat.Primes,
            (Complex.normSq (source prime) /
              Complex.normSq ((primeLogRate prime : ℂ) - z)) * z.im := by
        apply tsum_congr
        intro prime
        unfold infiniteFixedSourceResolventTerm
        rw [fixedSourceResolventTerm_im]
        ring
      _ = _ := tsum_mul_right
  unfold infiniteFixedSourceWeylDenominator
  unfold infiniteFixedSourceWeylMass
  simp only [sub_im, ofReal_im, zero_sub]
  rw [himap, hweighted]
  ring

/-- The infinite Weyl response of the fixed self-adjoint colligation cannot
vanish at a nonreal spectral parameter. -/
theorem infiniteFixedSourceWeylDenominator_ne_zero_of_im_ne_zero
    (source : InfinitePrimeLogHilbert)
    (anchor : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    infiniteFixedSourceWeylDenominator source anchor z ≠ 0 := by
  intro hzero
  have him :
      (infiniteFixedSourceWeylDenominator source anchor z).im = 0 := by
    rw [hzero]
    exact zero_im
  rw [infiniteFixedSourceWeylDenominator_im source anchor z hz] at him
  have hmass := infiniteFixedSourceWeylMass_pos source z
  have hprod : infiniteFixedSourceWeylMass source z * z.im = 0 := by
    linarith
  exact hz ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt hmass))

/-- Finite prime packets converge to the infinite Weyl response through the
canonical finite-subset summation filter. -/
theorem tendsto_finitePacketFixedSourceWeylDenominator
    (source : InfinitePrimeLogHilbert)
    (anchor : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    Tendsto
      (fun packet : Finset Nat.Primes =>
        finitePacketFixedSourceWeylDenominator
          packet source anchor z)
      atTop
      (nhds (infiniteFixedSourceWeylDenominator source anchor z)) := by
  have hsum :=
    (summable_infiniteFixedSourceResolventTerm source z hz).hasSum
  have hconst : Tendsto
      (fun _ : Finset Nat.Primes => (anchor : ℂ) - z)
      atTop (nhds ((anchor : ℂ) - z)) := tendsto_const_nhds
  simpa [finitePacketFixedSourceWeylDenominator,
    infiniteFixedSourceWeylDenominator] using hconst.sub hsum

/-- The canonical finite packet containing exactly the primes below a
natural cutoff. -/
def primeBelowPacket (cutoff : ℕ) : Finset Nat.Primes :=
  Finset.univ.map
    ⟨@primeBelowAsPrimeIndex cutoff,
      primeBelowAsPrimeIndex_injective cutoff⟩

/-- The existing cutoff denominator is exactly the finite-packet response
of the same fixed infinite colligation. -/
theorem finiteFixedSourceWeylDenominator_eq_finitePacket
    (cutoff : ℕ) (source : InfinitePrimeLogHilbert)
    (anchor : ℝ) (z : ℂ) :
    finiteFixedSourceWeylDenominator cutoff source anchor z =
      finitePacketFixedSourceWeylDenominator
        (primeBelowPacket cutoff) source anchor z := by
  unfold finiteFixedSourceWeylDenominator
  unfold finitePacketFixedSourceWeylDenominator
  unfold primeBelowPacket
  rw [Finset.sum_map]
  apply congrArg (fun value : ℂ => (anchor : ℂ) - z - value)
  apply Finset.sum_congr rfl
  intro prime _
  rfl

end

end NativeEulerAPInfiniteFixedSourceWeylResponse
end AnalyticEEP
end HatHull
end EEPRH
