import EEPRH.EEPPrimeOperator
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Prime powers as return-orbit data of the EEP transfer operator

The finite Euler transfer matrix already has one primitive channel for every
prime below a cutoff.  This file makes the dynamical interpretation exact:
the `k`-th power of that matrix records the `k`-fold returns of the primitive
prime channels, and its trace is the finite prime-power sum

`sum_{p < cutoff, p prime} p^(-k s)`.

Thus prime powers are not introduced as independent eigenvalues.  They arise
as repeated periodic-orbit data of one source-coupled transfer operator.  The
finite dynamical determinant is exactly the Euler denominator already proved
in `EEPPrimeOperator`.

This is the correct finite arithmetic half of a trace-formula construction.
It does not assert that the completed infinite determinant is `Xi`, nor that
the transfer operator is the missing self-adjoint Hilbert--Polya operator.
-/

namespace EEPRH
namespace Hat
namespace AnalyticEEP
namespace NativePrimeOrbitTransfer

open scoped BigOperators
open Complex Matrix Nat

noncomputable section

/-- The trace of the `return`-fold iterate of the finite prime transfer. -/
def primeOrbitTrace
    (cutoff iterate : ℕ)
    (s : ℂ) : ℂ :=
  Matrix.trace ((primeTransferMatrix cutoff s) ^ iterate)

/-- Powers of the diagonal prime transfer remain diagonal. -/
theorem primeTransferMatrix_pow
    (cutoff iterate : ℕ)
    (s : ℂ) :
    (primeTransferMatrix cutoff s) ^ iterate =
      diagonal
        (fun p : PrimeBelow cutoff =>
          ((p.1 : ℂ) ^ (-s)) ^ iterate) := by
  induction iterate with
  | zero =>
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij]
  | succ iterate ih =>
      rw [pow_succ, ih]
      rw [primeTransferMatrix]
      simpa only [Pi.mul_apply, pow_succ] using
        (Matrix.diagonal_mul_diagonal
          (fun p : PrimeBelow cutoff =>
            ((p.1 : ℂ) ^ (-s)) ^ iterate)
          (fun p : PrimeBelow cutoff =>
            (p.1 : ℂ) ^ (-s)))

/--
The return trace is exactly the finite sum over prime-power orbit weights.
-/
theorem primeOrbitTrace_eq_sum
    (cutoff iterate : ℕ)
    (s : ℂ) :
    primeOrbitTrace cutoff iterate s =
      ∑ p : PrimeBelow cutoff,
        ((p.1 : ℂ) ^ (-s)) ^ iterate := by
  rw [primeOrbitTrace, primeTransferMatrix_pow,
    Matrix.trace_diagonal]

/-- One return recovers the primitive-prime source sum. -/
theorem primeOrbitTrace_one
    (cutoff : ℕ)
    (s : ℂ) :
    primeOrbitTrace cutoff 1 s =
      ∑ p : PrimeBelow cutoff,
        (p.1 : ℂ) ^ (-s) := by
  simp [primeOrbitTrace_eq_sum]

/--
The `k`-fold return is the same weight as the `k`-th prime power.  This is the
finite periodic-orbit identity that was absent from the earlier scalar-first
CAP program.
-/
theorem primeOrbitTrace_eq_primePower_sum
    (cutoff iterate : ℕ)
    (s : ℂ) :
    primeOrbitTrace cutoff iterate s =
      ∑ p : PrimeBelow cutoff,
        Complex.exp
          (-(iterate : ℂ) * s *
            (Real.log p.1 : ℂ)) := by
  rw [primeOrbitTrace_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hp : p.1 ≠ 0 :=
    (prime_of_mem_primesBelow p.2).ne_zero
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp)]
  rw [← Complex.natCast_log]
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/--
The determinant computed from the primitive prime channels is exactly the
finite Euler denominator.  Together with `primeOrbitTrace_eq_primePower_sum`,
this identifies the determinant's repeated-orbit data without introducing a
separate prime-power spectrum.
-/
theorem primeOrbitDeterminant_eq_eulerDenominator
    (cutoff : ℕ)
    (s : ℂ) :
    (1 - primeTransferMatrix cutoff s).det =
      ∏ p : PrimeBelow cutoff,
        (1 - (p.1 : ℂ) ^ (-s)) := by
  exact primeTransferDenominator_eq_prod cutoff s

end

end NativePrimeOrbitTransfer
end AnalyticEEP
end Hat
end EEPRH
