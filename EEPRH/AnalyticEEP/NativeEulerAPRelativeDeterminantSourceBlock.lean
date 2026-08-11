import EEPRH.AnalyticEEP.NativeEulerAPDeterminantSynthesis
import EEPRH.AnalyticEEP.NativeSummablePrimeHatTransfer
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Finite source block and relative-determinant threshold

This file is the first non-circular gate of the source-aware relative
determinant construction.  It packages the already authenticated prime-orbit
transfer in a two-port block colligation.  The block architecture is fixed;
the spectral parameter enters only through the canonical prime transfer.

The Schur complement of the source port is exactly `1 - T_J(s)`.  Therefore
its ordinary finite determinant is exactly the finite Euler denominator, and
the completed response is exactly the reversible Euler Fold boundary.

The positive Gram realization is also constructed.  Its determinant is the
absolute square of the Euler denominator.  This records an important design
constraint: positivity alone forgets the complex determinant phase, so the
eventual infinite relative determinant must retain the oriented/source port
and cannot be replaced by the Gram energy.

Finally, the prime eigenvalue family is proved square-summable on
`1/2 < re s`.  This is the exact diagonal Hilbert--Schmidt threshold suggested
by a regularized `det₂` construction.  It is proved without a Xi zero,
critical-line premise, or RH assumption.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPRelativeDeterminantSourceBlock

open scoped BigOperators ENNReal lp
open Complex Matrix Filter Topology
open EEPRH.Hat
open NativeEulerAPDeterminantSynthesis
open EEPRH.Hat.AnalyticEEP.NativePrimeOrbitTransfer
open EEPRH.Hat.AnalyticEEP.NativeSourceCoupledEulerTransfer
open EEPRH.Hat.AnalyticEEP.NativeInfinitePrimeHatTransfer

noncomputable section

/-! ## The fixed two-port Schur architecture -/

/-- The prime denominator carried by the visible port. -/
def primeSourceDenominator
    (cutoff : ℕ) (s : ℂ) :
    Matrix (PrimeBelow cutoff) (PrimeBelow cutoff) ℂ :=
  1 - primeTransferMatrix cutoff s

/--
The source-aware two-port colligation

`[ I  T ]`
`[ I  I ]`.

Eliminating the first port gives the Schur complement `I - T`.  The formula
is structural and does not refer to a zero or to the critical line.
-/
def primeSourceSchurBlock
    (cutoff : ℕ) (s : ℂ) :
    Matrix
      (PrimeBelow cutoff ⊕ PrimeBelow cutoff)
      (PrimeBelow cutoff ⊕ PrimeBelow cutoff) ℂ :=
  Matrix.fromBlocks 1 (primeTransferMatrix cutoff s) 1 1

/-- The exposed Schur complement is exactly the prime denominator. -/
theorem primeSourceSchurComplement_eq_denominator
    (cutoff : ℕ) (s : ℂ) :
    (1 : Matrix (PrimeBelow cutoff) (PrimeBelow cutoff) ℂ) -
        1 * primeTransferMatrix cutoff s =
      primeSourceDenominator cutoff s := by
  simp [primeSourceDenominator]

/-- The determinant of the full source block is the Euler denominator. -/
theorem det_primeSourceSchurBlock
    (cutoff : ℕ) (s : ℂ) :
    (primeSourceSchurBlock cutoff s).det =
      (primeSourceDenominator cutoff s).det := by
  rw [primeSourceSchurBlock, Matrix.det_fromBlocks_one₁₁]
  simp [primeSourceDenominator]

/-- Hence the block determinant is the canonical finite prime product. -/
theorem det_primeSourceSchurBlock_eq_primeProduct
    (cutoff : ℕ) (s : ℂ) :
    (primeSourceSchurBlock cutoff s).det =
      ∏ p : PrimeBelow cutoff, (1 - (p.1 : ℂ) ^ (-s)) := by
  rw [det_primeSourceSchurBlock]
  exact primeTransferDenominator_eq_prod cutoff s

/-- Add the native Archimedean and pole line to the source-block response. -/
def finiteRelativeSourceBlockResponse
    (cutoff : ℕ) (s : ℂ) : ℂ :=
  xiArchimedeanFactor s *
    ((primeSourceSchurBlock cutoff s).det)⁻¹

/-- The block response is exactly the already authenticated finite response. -/
theorem finiteRelativeSourceBlockResponse_eq_finiteEulerTransferResponse
    (cutoff : ℕ) (s : ℂ) :
    finiteRelativeSourceBlockResponse cutoff s =
      finiteEulerTransferResponse cutoff s := by
  rw [finiteRelativeSourceBlockResponse,
    det_primeSourceSchurBlock]
  exact finiteEulerTransferResponse_eq cutoff s |>.symm

/-- Therefore the block response is exactly the reversible Fold boundary. -/
theorem finiteRelativeSourceBlockResponse_eq_reversibleFoldBoundary
    (cutoff : ℕ) (s : ℂ) :
    finiteRelativeSourceBlockResponse cutoff s =
      eulerBoundaryReadout (canonicalFiniteEulerFoldState cutoff s) := by
  rw [finiteRelativeSourceBlockResponse_eq_finiteEulerTransferResponse,
    canonicalFiniteEulerFoldState_boundary_eq_transferResponse]

/-- The source-block responses converge to the completed Euler function on
the unconditional Euler half-plane. -/
theorem finiteRelativeSourceBlockResponse_tendsto_eepXi
    {s : ℂ} (hs : 1 < s.re) :
    Tendsto
      (fun cutoff : ℕ => finiteRelativeSourceBlockResponse cutoff s)
      atTop
      (nhds (EEPRH.Hat.eepXi s)) := by
  simpa only [
    finiteRelativeSourceBlockResponse_eq_finiteEulerTransferResponse] using
    finiteEulerTransferResponse_tendsto_eepXi hs

/-! ## The positive Gram realization and its exact phase loss -/

/-- Positive Gram energy of the exposed source denominator. -/
def primeSourceGramEnergy
    (cutoff : ℕ) (s : ℂ) :
    Matrix (PrimeBelow cutoff) (PrimeBelow cutoff) ℂ :=
  (primeSourceDenominator cutoff s)ᴴ *
    primeSourceDenominator cutoff s

/-- The Gram energy is Hermitian. -/
theorem primeSourceGramEnergy_isHermitian
    (cutoff : ℕ) (s : ℂ) :
    (primeSourceGramEnergy cutoff s).IsHermitian := by
  exact Matrix.isHermitian_conjTranspose_mul_self _

/-- Its determinant is the absolute-square form of the Euler denominator. -/
theorem det_primeSourceGramEnergy
    (cutoff : ℕ) (s : ℂ) :
    (primeSourceGramEnergy cutoff s).det =
      star ((primeSourceDenominator cutoff s).det) *
        (primeSourceDenominator cutoff s).det := by
  simp [primeSourceGramEnergy, Matrix.det_mul, Matrix.det_conjTranspose]

/-! ## The exact Hilbert--Schmidt threshold -/

/--
The squared norms of the nonzero prime eigenvalues are summable as soon as
`re s > 1/2`.  This is the diagonal Hilbert--Schmidt criterion for the native
central Hat determinant sector.
-/
theorem summable_sq_primeHatEigenvalue_norm
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
    Summable
      (fun prime : PrimeIndex =>
        ‖(prime.1 : ℂ) ^ (-s)‖ ^ 2) := by
  have htwo : 1 < 2 * s.re := by
    linarith
  have hsum :
      Summable
        (fun prime : PrimeIndex =>
          NativePositiveRealEuler.realPowerTerm
            (2 * s.re) prime.1) :=
    (NativePositiveRealEuler.realPowerTerm_summable htwo).comp_injective
      Subtype.val_injective
  apply (summable_congr (g := fun prime : PrimeIndex =>
    NativePositiveRealEuler.realPowerTerm (2 * s.re) prime.1) ?_).mpr hsum
  intro prime
  rw [Complex.norm_natCast_cpow_of_pos prime.2.pos]
  simp only [Complex.neg_re]
  rw [Real.rpow_neg (Nat.cast_nonneg prime.1)]
  unfold NativePositiveRealEuler.realPowerTerm
  rw [show 2 * s.re = s.re * (2 : ℕ) by ring]
  rw [Real.rpow_mul_natCast (Nat.cast_nonneg prime.1)]
  simpa using (inv_pow ((prime.1 : ℝ) ^ s.re) 2)

/-- The infinite primitive-prime source Hilbert space.  It retains one
channel per prime and does not collapse the arithmetic source to a scalar. -/
abbrev PrimeRelativeSourceHilbert := ℓ²(PrimeIndex, ℂ)

/-- Raw canonical prime source sequence at parameter `s`. -/
def primeRelativeSourceSequence (s : ℂ) : PrimeIndex → ℂ :=
  fun prime => (prime.1 : ℂ) ^ (-s)

/-- The canonical source sequence belongs to `ℓ²` on the strict centered
right half-plane. -/
theorem primeRelativeSourceSequence_memℓp
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
    Memℓp (primeRelativeSourceSequence s) 2 := by
  apply memℓp_gen
  simpa [primeRelativeSourceSequence] using
    summable_sq_primeHatEigenvalue_norm hs

/-- The canonical infinite source as an actual Hilbert vector. -/
def primeRelativeSourceVector
    (s : ℂ)
    (hs : (1 : ℝ) / 2 < s.re) :
    PrimeRelativeSourceHilbert :=
  ⟨primeRelativeSourceSequence s,
    primeRelativeSourceSequence_memℓp hs⟩

@[simp]
theorem primeRelativeSourceVector_apply
    (s : ℂ)
    (hs : (1 : ℝ) / 2 < s.re)
    (prime : PrimeIndex) :
    primeRelativeSourceVector s hs prime =
      (prime.1 : ℂ) ^ (-s) :=
  rfl

/-! ## The regularized diagonal determinant -/

/-- One `det₂` local factor.  For `t = p⁻s` this is
`(1 - t) exp(t)`; the linear divergence has been removed locally. -/
def regularizedPrimeLocalFactor
    (s : ℂ) (prime : PrimeIndex) : ℂ :=
  let transfer := (prime.1 : ℂ) ^ (-s)
  (1 - transfer) * Complex.exp transfer

/-- Prime transfer weights have norm at most one throughout the strict
centered right half-plane. -/
theorem norm_primeTransferWeight_le_one
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re)
    (prime : PrimeIndex) :
    ‖(prime.1 : ℂ) ^ (-s)‖ ≤ 1 := by
  rw [Complex.norm_natCast_cpow_of_pos prime.2.pos]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast prime.2.one_le)
    (by simp [le_of_lt (by linarith : 0 < s.re)])

/-- The prime transfer is in fact strictly inside the unit disk. -/
theorem norm_primeTransferWeight_lt_one
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re)
    (prime : PrimeIndex) :
    ‖(prime.1 : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos prime.2.pos]
  exact Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast prime.2.one_lt)
    (by simp [show 0 < s.re by linarith])

/-- The local regularized deviation is quadratically small.  This is the
finite-dimensional estimate behind the Hilbert--Schmidt regularization. -/
theorem norm_regularizedPrimeLocalFactor_sub_one_le
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re)
    (prime : PrimeIndex) :
    ‖regularizedPrimeLocalFactor s prime - 1‖ ≤
      3 * ‖(prime.1 : ℂ) ^ (-s)‖ ^ 2 := by
  let transfer : ℂ := (prime.1 : ℂ) ^ (-s)
  have htransfer : ‖transfer‖ ≤ 1 :=
    norm_primeTransferWeight_le_one hs prime
  have hexpSecond :
      ‖Complex.exp transfer - 1 - transfer‖ ≤ ‖transfer‖ ^ 2 :=
    Complex.norm_exp_sub_one_sub_id_le htransfer
  have hexpFirst :
      ‖Complex.exp transfer - 1‖ ≤ 2 * ‖transfer‖ :=
    Complex.norm_exp_sub_one_le htransfer
  have hidentity :
      regularizedPrimeLocalFactor s prime - 1 =
        (Complex.exp transfer - 1 - transfer) -
          transfer * (Complex.exp transfer - 1) := by
    dsimp [regularizedPrimeLocalFactor, transfer]
    ring
  rw [hidentity]
  calc
    ‖(Complex.exp transfer - 1 - transfer) -
        transfer * (Complex.exp transfer - 1)‖ ≤
        ‖Complex.exp transfer - 1 - transfer‖ +
          ‖transfer * (Complex.exp transfer - 1)‖ :=
      norm_sub_le _ _
    _ ≤ ‖transfer‖ ^ 2 + ‖transfer‖ * (2 * ‖transfer‖) := by
      rw [norm_mul]
      exact add_le_add hexpSecond
        (mul_le_mul_of_nonneg_left hexpFirst (norm_nonneg transfer))
    _ = 3 * ‖(prime.1 : ℂ) ^ (-s)‖ ^ 2 := by
      dsimp [transfer]
      ring

/-- The regularized local deviations are absolutely summable on
`re s > 1/2`. -/
theorem summable_regularizedPrimeLocalFactor_sub_one
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
    Summable
      (fun prime : PrimeIndex =>
        regularizedPrimeLocalFactor s prime - 1) := by
  apply Summable.of_norm
  exact
    ((summable_sq_primeHatEigenvalue_norm hs).mul_left 3).of_nonneg_of_le
      (fun _ => norm_nonneg _)
      (fun prime => norm_regularizedPrimeLocalFactor_sub_one_le hs prime)

/-- Consequently the native prime `det₂` product exists throughout the
strict centered right half-plane. -/
theorem multipliable_regularizedPrimeLocalFactor
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
    Multipliable (regularizedPrimeLocalFactor s) := by
  have h := Complex.multipliable_one_add_of_summable
    (summable_regularizedPrimeLocalFactor_sub_one hs)
  simpa only [add_sub_cancel] using h

/-- The diagonal native regularized determinant. -/
def nativePrimeDet₂ (s : ℂ) : ℂ :=
  ∏' prime : PrimeIndex, regularizedPrimeLocalFactor s prime

/-- No local regularized prime block vanishes on the strict centered right
half-plane. -/
theorem regularizedPrimeLocalFactor_ne_zero
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re)
    (prime : PrimeIndex) :
    regularizedPrimeLocalFactor s prime ≠ 0 := by
  unfold regularizedPrimeLocalFactor
  apply mul_ne_zero
  · apply sub_ne_zero.mpr
    intro htransfer
    have hnorm := congrArg (fun z : ℂ => ‖z‖) htransfer
    have hlt := norm_primeTransferWeight_lt_one hs prime
    simp only [norm_one] at hnorm
    linarith
  · exact Complex.exp_ne_zero _

/-- The infinite regularized determinant is nonzero wherever its canonical
Hilbert--Schmidt product converges. -/
theorem nativePrimeDet₂_ne_zero
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
    nativePrimeDet₂ s ≠ 0 := by
  unfold nativePrimeDet₂
  have hsummableNorm :
      Summable
        (fun prime : PrimeIndex =>
          ‖regularizedPrimeLocalFactor s prime - 1‖) :=
    (summable_regularizedPrimeLocalFactor_sub_one hs).norm
  have hnonzero :
      ∀ prime : PrimeIndex,
        1 + (regularizedPrimeLocalFactor s prime - 1) ≠ 0 := by
    intro prime
    simpa only [add_sub_cancel] using
      regularizedPrimeLocalFactor_ne_zero hs prime
  simpa only [add_sub_cancel] using
    tprod_one_add_ne_zero_of_summable hnonzero hsummableNorm

/-! ## Exact finite `det₂` factorization -/

/-- Forget the cutoff proof while retaining primality. -/
def primeBelowAsPrimeIndex
    {cutoff : ℕ} (prime : PrimeBelow cutoff) : PrimeIndex :=
  ⟨prime.1, Nat.prime_of_mem_primesBelow prime.2⟩

/-- Ordinary finite truncation of the native regularized determinant. -/
def finitePrimeDet₂ (cutoff : ℕ) (s : ℂ) : ℂ :=
  ∏ prime : PrimeBelow cutoff,
    regularizedPrimeLocalFactor s (primeBelowAsPrimeIndex prime)

/-- The finite `det₂` is exactly denominator times exponential trace. -/
theorem finitePrimeDet₂_eq_denominator_mul_exp_trace
    (cutoff : ℕ) (s : ℂ) :
    finitePrimeDet₂ cutoff s =
      primeTransferDenominator cutoff s *
        Complex.exp (primeOrbitTrace cutoff 1 s) := by
  rw [finitePrimeDet₂]
  simp_rw [regularizedPrimeLocalFactor]
  rw [Finset.prod_mul_distrib]
  rw [primeTransferDenominator_eq_prod]
  congr 1
  rw [← Complex.exp_sum]
  rw [primeOrbitTrace_one]
  congr 1

/-- Reinsert the removed linear trace and the native Gamma/pole factor. -/
def finiteDet₂SourceBlockResponse
    (cutoff : ℕ) (s : ℂ) : ℂ :=
  xiArchimedeanFactor s *
    Complex.exp (primeOrbitTrace cutoff 1 s) *
      (finitePrimeDet₂ cutoff s)⁻¹

/-- At every finite cutoff, regularization changes no arithmetic response. -/
theorem finiteDet₂SourceBlockResponse_eq_finiteRelativeSourceBlockResponse
    (cutoff : ℕ) (s : ℂ) :
    finiteDet₂SourceBlockResponse cutoff s =
      finiteRelativeSourceBlockResponse cutoff s := by
  rw [finiteDet₂SourceBlockResponse,
    finitePrimeDet₂_eq_denominator_mul_exp_trace,
    finiteRelativeSourceBlockResponse,
    det_primeSourceSchurBlock]
  simp only [primeSourceDenominator, primeTransferDenominator]
  rw [_root_.mul_inv_rev]
  simp [Complex.exp_ne_zero, mul_assoc]

/-- Thus the regularized finite response remains exactly the reversible Fold
boundary, including its complex phase and all five arithmetic roles. -/
theorem finiteDet₂SourceBlockResponse_eq_reversibleFoldBoundary
    (cutoff : ℕ) (s : ℂ) :
    finiteDet₂SourceBlockResponse cutoff s =
      eulerBoundaryReadout (canonicalFiniteEulerFoldState cutoff s) := by
  rw [finiteDet₂SourceBlockResponse_eq_finiteRelativeSourceBlockResponse,
    finiteRelativeSourceBlockResponse_eq_reversibleFoldBoundary]

/-- Regularizing the prime block does not conceal the already authenticated
global-completion obstruction at the removed point `s = 0`: after the linear
trace is reinserted, every finite response is still the old reversible Fold
response, and those responses do not converge to `eepXi 0`. -/
theorem not_tendsto_finiteDet₂SourceBlockResponse_eepXi_at_zero :
    ¬ Tendsto
      (fun cutoff : ℕ => finiteDet₂SourceBlockResponse cutoff 0)
      atTop
      (nhds (eepXi 0)) := by
  simpa only [finiteDet₂SourceBlockResponse_eq_finiteRelativeSourceBlockResponse,
    finiteRelativeSourceBlockResponse_eq_finiteEulerTransferResponse] using
      not_tendsto_finiteEulerTransferResponse_eepXi_at_zero

/-! ## Canonical cutoff convergence of the regularized determinant -/

/-- Extend the regularized prime factor by the neutral factor on nonprimes. -/
def regularizedPrimeNatFactor (s : ℂ) (value : ℕ) : ℂ :=
  if hprime : value.Prime then
    regularizedPrimeLocalFactor s ⟨value, hprime⟩
  else 1

/-- Squared prime weights are exactly the native positive-real majorant. -/
theorem norm_primeTransferWeight_sq_eq_realPowerTerm
    (s : ℂ) (prime : PrimeIndex) :
    ‖(prime.1 : ℂ) ^ (-s)‖ ^ 2 =
      NativePositiveRealEuler.realPowerTerm (2 * s.re) prime.1 := by
  rw [Complex.norm_natCast_cpow_of_pos prime.2.pos]
  simp only [Complex.neg_re]
  rw [Real.rpow_neg (Nat.cast_nonneg prime.1)]
  unfold NativePositiveRealEuler.realPowerTerm
  rw [show 2 * s.re = s.re * (2 : ℕ) by ring]
  rw [Real.rpow_mul_natCast (Nat.cast_nonneg prime.1)]
  simpa using (inv_pow ((prime.1 : ℝ) ^ s.re) 2)

/-- The neutral extension still has absolutely summable deviations. -/
theorem summable_regularizedPrimeNatFactor_sub_one
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
    Summable (fun value : ℕ => regularizedPrimeNatFactor s value - 1) := by
  have htwo : 1 < 2 * s.re := by linarith
  have hmajorant :=
    (NativePositiveRealEuler.realPowerTerm_summable htwo).mul_left 3
  apply Summable.of_norm
  refine hmajorant.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro value
  by_cases hprime : value.Prime
  · have hbound :=
      norm_regularizedPrimeLocalFactor_sub_one_le hs
        (⟨value, hprime⟩ : PrimeIndex)
    have hmajorant :
        ‖regularizedPrimeLocalFactor s
            (⟨value, hprime⟩ : PrimeIndex) - 1‖ ≤
          3 * NativePositiveRealEuler.realPowerTerm
            (2 * s.re) value := by
      calc
        _ ≤ 3 * ‖(value : ℂ) ^ (-s)‖ ^ 2 := hbound
        _ = 3 * NativePositiveRealEuler.realPowerTerm
            (2 * s.re) value := by
          have hweight :=
            norm_primeTransferWeight_sq_eq_realPowerTerm
              s (⟨value, hprime⟩ : PrimeIndex)
          change
            ‖(value : ℂ) ^ (-s)‖ ^ 2 =
              NativePositiveRealEuler.realPowerTerm
                (2 * s.re) value at hweight
          rw [hweight]
    simpa [regularizedPrimeNatFactor, hprime] using hmajorant
  · simp [regularizedPrimeNatFactor, hprime,
      NativePositiveRealEuler.realPowerTerm_nonneg]

/-- The neutral extension is multipliable on the natural cutoff clock. -/
theorem multipliable_regularizedPrimeNatFactor
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
    Multipliable (regularizedPrimeNatFactor s) := by
  have h := Complex.multipliable_one_add_of_summable
    (summable_regularizedPrimeNatFactor_sub_one hs)
  simpa only [add_sub_cancel] using h

/-- Regularized determinant using the canonical natural-number cutoff. -/
def nativePrimeDet₂ByNatCutoff (s : ℂ) : ℂ :=
  ∏' value : ℕ, regularizedPrimeNatFactor s value

/-- Canonical finite cutoffs converge to the regularized determinant on the
whole strict centered right half-plane. -/
theorem finiteNatCutoffDet₂_tendsto
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
    Tendsto
      (fun cutoff : ℕ =>
        ∏ value ∈ Finset.range cutoff,
          regularizedPrimeNatFactor s value)
      atTop
      (nhds (nativePrimeDet₂ByNatCutoff s)) := by
  exact (multipliable_regularizedPrimeNatFactor hs).hasProd.tendsto_prod_nat

/-- The natural cutoff is the same finite prime `det₂` already used in the
source-block factorization. -/
theorem finiteNatCutoffDet₂_eq_finitePrimeDet₂
    (cutoff : ℕ) (s : ℂ) :
    (∏ value ∈ Finset.range cutoff,
        regularizedPrimeNatFactor s value) =
      finitePrimeDet₂ cutoff s := by
  classical
  have hcoe :
      finitePrimeDet₂ cutoff s =
        ∏ value ∈ Nat.primesBelow cutoff,
          regularizedPrimeNatFactor s value := by
    unfold finitePrimeDet₂
    calc
      (∏ prime : PrimeBelow cutoff,
          regularizedPrimeLocalFactor s
            (primeBelowAsPrimeIndex prime)) =
          ∏ prime : PrimeBelow cutoff,
            regularizedPrimeNatFactor s prime.1 := by
        apply Finset.prod_congr rfl
        intro prime _
        have hprime := Nat.prime_of_mem_primesBelow prime.2
        simp [regularizedPrimeNatFactor, hprime,
          primeBelowAsPrimeIndex]
      _ = ∏ value ∈ Nat.primesBelow cutoff,
          regularizedPrimeNatFactor s value :=
        Finset.prod_coe_sort
          (s := Nat.primesBelow cutoff)
          (f := regularizedPrimeNatFactor s)
  rw [hcoe]
  rw [Nat.primesBelow, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro value _
  by_cases hprime : value.Prime <;>
    simp [regularizedPrimeNatFactor, hprime]

/-- Therefore the exact source-block `det₂` cutoffs themselves converge. -/
theorem finitePrimeDet₂_tendsto
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
    Tendsto
      (fun cutoff : ℕ => finitePrimeDet₂ cutoff s)
      atTop
      (nhds (nativePrimeDet₂ByNatCutoff s)) := by
  simpa only [← finiteNatCutoffDet₂_eq_finitePrimeDet₂] using
    finiteNatCutoffDet₂_tendsto hs

/-- The first-order prime trace removed by `det₂` is genuinely divergent at
the trace-class boundary `s = 1`.  This is the exact coefficient that a full
CAP/Archimedean relative determinant must renormalize; the convergent
quadratic determinant cannot do that work by itself. -/
theorem not_summable_primeHatEigenvalue_norm_at_one :
    ¬ Summable
      (fun prime : PrimeIndex =>
        ‖(prime.1 : ℂ) ^ (-(1 : ℂ))‖) := by
  have hterm :
      (fun prime : PrimeIndex =>
          ‖(prime.1 : ℂ) ^ (-(1 : ℂ))‖) =
        (fun prime : PrimeIndex => (1 / prime.1 : ℝ)) := by
    funext prime
    rw [Complex.norm_natCast_cpow_of_pos prime.2.pos]
    simp only [Complex.neg_re, Complex.one_re]
    rw [Real.rpow_neg_one]
    norm_num [one_div]
  rw [hterm]
  exact Nat.Primes.not_summable_one_div

/-- On the trace-class Euler half-plane the older absolute-summability datum
is recovered, hence the Hilbert--Schmidt threshold is a genuine extension of
the available determinant range. -/
theorem summable_primeHatEigenvalue_norm_of_one_lt
    {s : ℂ}
    (hs : 1 < s.re) :
    Summable
      (fun prime : PrimeIndex =>
        ‖(prime.1 : ℂ) ^ (-s)‖) :=
  EEPRH.Hat.AnalyticEEP.NativeSummablePrimeHatTransfer.summable_primeHatEigenvalue_norm hs

end

end NativeEulerAPRelativeDeterminantSourceBlock
end AnalyticEEP
end HatHull
end EEPRH
