import EEPRH.AnalyticEEP.NativeEulerAPThetaRelativeDeterminantCompletion
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The fixed logarithmic generator behind the prime transfer

The finite prime transfer was originally presented directly as the
parameter-dependent diagonal matrix `diag(p⁻ˢ)`.  This file extracts the
parameter-independent arithmetic generator hidden in that notation:

`L_J = diag(log p)`.

`L_J` is Hermitian and strictly positive.  Its complex-time diagonal
semigroup is exactly the authenticated prime transfer, and applying the
canonical second-order determinant regularization to that semigroup gives
the already proved finite `det₂`.

Thus the spectral parameter is not built into the arithmetic operator.  It
enters only as the time/functional-calculus parameter of a fixed real
logarithmic generator.  This is the finite arithmetic half required for a
future direct coupling with the already constructed continuous
self-adjoint theta/CAP scale generator.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPPrimeLogGenerator

open Matrix
open EEPRH.Hat
open EEPRH.Hat.AnalyticEEP.NativePrimeOrbitTransfer
open NativeEulerAPRelativeDeterminantSourceBlock

noncomputable section

/-- The real logarithmic frequency carried by one primitive prime orbit. -/
def primeLogRate (prime : Nat.Primes) : ℝ :=
  Real.log prime.1

/-- Every primitive prime has strictly positive logarithmic frequency. -/
theorem primeLogRate_pos (prime : Nat.Primes) :
    0 < primeLogRate prime := by
  unfold primeLogRate
  exact Real.log_pos (by exact_mod_cast prime.2.one_lt)

/-- Fixed finite logarithmic generator.  It depends on the cutoff but not on
the spectral parameter. -/
def primeLogGeneratorMatrix (cutoff : ℕ) :
    Matrix (PrimeBelow cutoff) (PrimeBelow cutoff) ℂ :=
  diagonal (fun prime => (primeLogRate
    (primeBelowAsPrimeIndex prime) : ℂ))

/-- The fixed finite prime generator is Hermitian. -/
theorem primeLogGeneratorMatrix_isHermitian (cutoff : ℕ) :
    (primeLogGeneratorMatrix cutoff).IsHermitian := by
  rw [primeLogGeneratorMatrix, isHermitian_diagonal_iff]
  intro prime
  change star ((primeLogRate (primeBelowAsPrimeIndex prime) : ℂ)) =
    (primeLogRate (primeBelowAsPrimeIndex prime) : ℂ)
  apply Complex.ext <;> simp

/-- Its diagonal frequencies are strictly positive real numbers. -/
theorem primeLogGeneratorMatrix_diagonal_pos
    {cutoff : ℕ} (prime : PrimeBelow cutoff) :
    0 < (primeLogGeneratorMatrix cutoff prime prime).re := by
  simp [primeLogGeneratorMatrix]
  exact primeLogRate_pos (primeBelowAsPrimeIndex prime)

/-- Complex-time semigroup of the fixed logarithmic generator, written
entrywise because the generator is diagonal. -/
def primeLogSemigroupMatrix
    (cutoff : ℕ) (s : ℂ) :
    Matrix (PrimeBelow cutoff) (PrimeBelow cutoff) ℂ :=
  diagonal (fun prime =>
    Complex.exp
      (-s * (primeLogRate (primeBelowAsPrimeIndex prime) : ℂ)))

/-- One semigroup eigenvalue is exactly the original prime transfer weight. -/
theorem primeLogSemigroup_eigenvalue_eq_cpow
    {cutoff : ℕ} (s : ℂ) (prime : PrimeBelow cutoff) :
    Complex.exp
        (-s * (primeLogRate (primeBelowAsPrimeIndex prime) : ℂ)) =
      (prime.1 : ℂ) ^ (-s) := by
  have hprime : prime.1.Prime := Nat.prime_of_mem_primesBelow prime.2
  have hne : (prime.1 : ℂ) ≠ 0 := by
    exact_mod_cast hprime.ne_zero
  rw [Complex.cpow_def_of_ne_zero hne]
  rw [← Complex.natCast_log]
  unfold primeLogRate primeBelowAsPrimeIndex
  congr 1
  ring

/-- The semigroup of the fixed logarithmic generator is exactly the
authenticated finite prime transfer matrix. -/
theorem primeLogSemigroupMatrix_eq_primeTransferMatrix
    (cutoff : ℕ) (s : ℂ) :
    primeLogSemigroupMatrix cutoff s =
      EEPRH.Hat.primeTransferMatrix cutoff s := by
  rw [primeLogSemigroupMatrix, EEPRH.Hat.primeTransferMatrix]
  apply congrArg diagonal
  funext prime
  exact primeLogSemigroup_eigenvalue_eq_cpow s prime

/-- Apply the canonical `det₂` local functional calculus to the fixed
generator's semigroup eigenvalues. -/
def primeLogRegularizedMatrix
    (cutoff : ℕ) (s : ℂ) :
    Matrix (PrimeBelow cutoff) (PrimeBelow cutoff) ℂ :=
  diagonal (fun prime =>
    let transfer :=
      Complex.exp
        (-s * (primeLogRate (primeBelowAsPrimeIndex prime) : ℂ))
    (1 - transfer) * Complex.exp transfer)

/-- The determinant of the fixed-generator regularized block is precisely
the finite prime `det₂`. -/
theorem det_primeLogRegularizedMatrix
    (cutoff : ℕ) (s : ℂ) :
    (primeLogRegularizedMatrix cutoff s).det =
      finitePrimeDet₂ cutoff s := by
  rw [primeLogRegularizedMatrix, Matrix.det_diagonal]
  unfold finitePrimeDet₂
  apply Finset.prod_congr rfl
  intro prime _
  rw [primeLogSemigroup_eigenvalue_eq_cpow]
  rfl

/-- The ordinary source block is likewise a Schur block of the semigroup of
the same fixed generator; no parameter-dependent arithmetic operator has
been introduced. -/
theorem primeSourceSchurBlock_eq_logSemigroupBlock
    (cutoff : ℕ) (s : ℂ) :
    primeSourceSchurBlock cutoff s =
      Matrix.fromBlocks
        (1 : Matrix (PrimeBelow cutoff) (PrimeBelow cutoff) ℂ)
        (primeLogSemigroupMatrix cutoff s)
        (1 : Matrix (PrimeBelow cutoff) (PrimeBelow cutoff) ℂ)
        (1 : Matrix (PrimeBelow cutoff) (PrimeBelow cutoff) ℂ) := by
  rw [primeSourceSchurBlock,
    primeLogSemigroupMatrix_eq_primeTransferMatrix]

end

end NativeEulerAPPrimeLogGenerator
end AnalyticEEP
end HatHull
end EEPRH
