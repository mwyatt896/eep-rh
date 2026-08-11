import EEPRH.AnalyticEEP.NativeEulerAPInfinitePrimeLogOperator
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Finite compressions of the infinite prime-log operator

This file proves that the pre-existing finite logarithmic matrices are not a
second arithmetic construction.  They are exactly the coordinate
compressions of the self-adjoint infinite prime-log generator to the finite
packet of primes below a cutoff.

The proof uses the canonical inclusion of finite prime packets into the
natural unbounded-operator domain and the matching coordinate restriction.
No limiting, spectral, or RH-strength premise occurs.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPInfinitePrimeLogCompression

open scoped BigOperators ENNReal lp LinearPMap

open Matrix
open EEPRH.Hat
open NativeEulerAPRelativeDeterminantSourceBlock
open NativeEulerAPPrimeLogGenerator
open NativeEulerAPInfinitePrimeLogOperator

noncomputable section

/-- Forgetting the cutoff proof is injective. -/
theorem primeBelowAsPrimeIndex_injective (cutoff : ℕ) :
    Function.Injective
      (@primeBelowAsPrimeIndex cutoff) := by
  intro left right heq
  apply Subtype.ext
  change left.1 = right.1
  exact congrArg (fun prime => prime.1) heq

/-- Embed a finite prime vector into the natural unbounded-operator domain. -/
def finitePrimeLogDomainEmbedding (cutoff : ℕ) :
    (PrimeBelow cutoff → ℂ) →ₗ[ℂ]
      infinitePrimeLogCoreOperator.domain where
  toFun state :=
    ∑ prime : PrimeBelow cutoff,
      state prime •
        infinitePrimeLogCoreSingleDomainState
          (primeBelowAsPrimeIndex prime) 1
  map_add' left right := by
    simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' scalar state := by
    simp [Pi.smul_apply, smul_smul, Finset.smul_sum]

/-- Restrict an infinite prime vector to the finite cutoff coordinates. -/
def finitePrimeLogRestriction (cutoff : ℕ) :
    InfinitePrimeLogHilbert →ₗ[ℂ] (PrimeBelow cutoff → ℂ) where
  toFun state := fun prime => state (primeBelowAsPrimeIndex prime)
  map_add' left right := by
    ext prime
    rfl
  map_smul' scalar state := by
    ext prime
    rfl

/-- Coordinate compression of the infinite unbounded generator. -/
def finitePrimeLogCompression (cutoff : ℕ) :
    (PrimeBelow cutoff → ℂ) →ₗ[ℂ] (PrimeBelow cutoff → ℂ) :=
  (finitePrimeLogRestriction cutoff).comp
    (infinitePrimeLogCoreOperator.toFun.comp
      (finitePrimeLogDomainEmbedding cutoff))

/-- Exact diagonal action of the finite compression. -/
theorem finitePrimeLogCompression_apply
    (cutoff : ℕ) (state : PrimeBelow cutoff → ℂ)
    (prime : PrimeBelow cutoff) :
    finitePrimeLogCompression cutoff state prime =
      (primeLogRate (primeBelowAsPrimeIndex prime) : ℂ) * state prime := by
  rw [finitePrimeLogCompression]
  change
    infinitePrimeLogCoreOperator
      (finitePrimeLogDomainEmbedding cutoff state)
        (primeBelowAsPrimeIndex prime) = _
  change
    infinitePrimeLogCoreOperator.toFun
      (∑ other : PrimeBelow cutoff,
        state other •
          infinitePrimeLogCoreSingleDomainState
            (primeBelowAsPrimeIndex other) 1)
        (primeBelowAsPrimeIndex prime) = _
  have hvector :
      infinitePrimeLogCoreOperator.toFun
        (∑ other : PrimeBelow cutoff,
          state other •
            infinitePrimeLogCoreSingleDomainState
              (primeBelowAsPrimeIndex other) 1) =
        ∑ other : PrimeBelow cutoff,
          lp.single 2 (primeBelowAsPrimeIndex other)
            ((primeLogRate (primeBelowAsPrimeIndex other) : ℂ) *
              state other) := by
    rw [map_sum infinitePrimeLogCoreOperator.toFun]
    apply Finset.sum_congr rfl
    intro other _
    rw [map_smul]
    change state other •
        infinitePrimeLogCoreOperator
          (infinitePrimeLogCoreSingleDomainState
            (primeBelowAsPrimeIndex other) 1) = _
    rw [infinitePrimeLogCoreOperator_apply_core_single]
    rw [← lp.single_smul]
    congr 1
    ring
  rw [hvector]
  rw [lp.coeFn_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single prime]
  · simp
  · intro other _ hne
    apply lp.single_apply_ne
    intro heq
    apply hne
    exact (primeBelowAsPrimeIndex_injective cutoff) heq.symm
  · simp

/-- The compression is exactly multiplication by the already authenticated
finite prime-log matrix. -/
theorem finitePrimeLogCompression_eq_matrixMulVec
    (cutoff : ℕ) (state : PrimeBelow cutoff → ℂ) :
    finitePrimeLogCompression cutoff state =
      primeLogGeneratorMatrix cutoff *ᵥ state := by
  funext prime
  rw [finitePrimeLogCompression_apply]
  rw [primeLogGeneratorMatrix, Matrix.mulVec_diagonal]

/-- Equality of the bundled finite linear maps. -/
theorem finitePrimeLogCompression_eq_primeLogGeneratorMatrix_toLin
    (cutoff : ℕ) :
    finitePrimeLogCompression cutoff =
      Matrix.mulVecLin (primeLogGeneratorMatrix cutoff) := by
  apply LinearMap.ext
  intro state
  exact finitePrimeLogCompression_eq_matrixMulVec cutoff state

end

end NativeEulerAPInfinitePrimeLogCompression
end AnalyticEEP
end HatHull
end EEPRH
