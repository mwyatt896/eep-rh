import EEPRH.AnalyticEEP.NativeSourceCoupledEulerTransfer
import EEPRH.AnalyticEEP.NativeFormalEulerCompletion
import EEPRH.AnalyticEEP.NativeIntrinsicEulerCAPCurrent
import EEPRH.EEPHatEulerOperator

/-!
# Crosswalk for the already-constructed Euler/CAP source coupling

The project contains two different objects which must not be conflated.

* The **source-coupled Euler/CAP construction** is the all-prime native Fold:
  adjoining a prime is Cauchy multiplication in the formal Euler completion,
  finite evaluation is the source-coupled transfer determinant, and the
  completed outer boundary and Mellin mode are projections of one CAP current.
* The later **finite Hermitian Hat--prime candidate** is prime-separable: its
  matrix entries vanish between distinct prime blocks.  It is useful as a
  critical-line finite model, but it is not the spectral realization of the
  earlier source-coupled Fold.

This file packages the first construction and proves the separation from the
second.  It prevents a future analytic-completion pass from treating the
prime-separable Kronecker sum as though it had already realized the global
Fold/CAP coupling.
-/

namespace EEPRH
namespace Hat
namespace AnalyticEEP
namespace NativeExistingEulerCouplingCrosswalk

open Complex Finset
open NativeSourceCoupledEulerTransfer

noncomputable section

abbrev FormalPrimeIndex :=
  EEPRH.HatHull.AnalyticEEP.NativeEuler.PrimeIndex

/--
The existing global source coupling, expressed by four exact interfaces:

1. finite source response equals the decoded native Hat Fold;
2. adjoining a prime is native formal Fold, not an unrelated scalar append;
3. the completed Xi boundary is projected from the CAP current; and
4. the paired Mellin amplitude is projected from that same current.
-/
structure ExistingEulerCAPSourceCoupling : Prop where
  finiteResponseIsHatFold :
    ∀ cutoff : ℕ, ∀ s : ℂ,
      finiteEulerTransferResponse cutoff s =
        (xiPrimeFold cutoff s).coeff.re
  primeInsertionIsNativeFold :
    ∀ (primes : Finset FormalPrimeIndex)
      (prime : FormalPrimeIndex),
      prime ∉ primes →
        EEPRH.HatHull.AnalyticEEP.NativeFormalEuler.finiteEulerPatch
            (insert prime primes) =
          EEPRH.HatHull.AnalyticEEP.NativeFormalEuler.formalFold
            (EEPRH.HatHull.AnalyticEEP.NativeFormalEuler.primeFormalFactor
              prime)
            (EEPRH.HatHull.AnalyticEEP.NativeFormalEuler.finiteEulerPatch
              primes)
  capBoundaryIsXi :
    ∀ sigma tau : ℝ,
      EEPRH.HatHull.AnalyticEEP.NativeIntrinsicEulerCAPCurrent.intrinsicCAPOuterBoundary
          sigma tau =
        EEPRH.HatHull.AnalyticEEP.NativeCompletedXiEEP.nativeXiEEP
          sigma tau
  capMellinIsPairedMellin :
    ∀ sigma tau : ℝ,
      EEPRH.HatHull.AnalyticEEP.NativeIntrinsicEulerCAPCurrent.intrinsicCAPMellinAmplitude
          sigma tau =
        EEPRH.HatHull.AnalyticEEP.NativeCompletedXiEEP.pairedMellinIntegral
          sigma tau

/-- The already-proved modules construct the full source-coupling crosswalk. -/
theorem existingEulerCAPSourceCoupling :
    ExistingEulerCAPSourceCoupling where
  finiteResponseIsHatFold :=
    finiteEulerTransferResponse_eq_xiPrimeFold
  primeInsertionIsNativeFold := by
    intro primes prime hprime
    exact
      EEPRH.HatHull.AnalyticEEP.NativeFormalEuler.finiteEulerPatch_insert_formalFold
        hprime
  capBoundaryIsXi :=
    EEPRH.HatHull.AnalyticEEP.NativeIntrinsicEulerCAPCurrent.intrinsicCAPOuterBoundary_eq_nativeXiEEP
  capMellinIsPairedMellin :=
    EEPRH.HatHull.AnalyticEEP.NativeIntrinsicEulerCAPCurrent.intrinsicCAPMellinAmplitude_eq

/-! ## Separation from the later finite Hermitian candidate -/

/--
The later Hermitian Hat--prime matrix has no entry between distinct prime
blocks.  Hence it does not implement the all-prime Cauchy/Fold interaction
certified above.
-/
theorem hatEulerCoupledOperator_offPrime_eq_zero
    (cutoff : ℕ)
    (left right : EEPRH.Hat.HatPrimeIndex cutoff)
    (hprime : left.2 ≠ right.2) :
    EEPRH.Hat.hatEulerCoupledOperator cutoff left right = 0 := by
  simp [EEPRH.Hat.hatEulerCoupledOperator, hprime]

/-- The chiral extension remains separated between distinct prime blocks. -/
theorem chiralHatEulerOperator_offPrime_eq_zero
    (cutoff : ℕ)
    (left right : EEPRH.Hat.ChiralHatPrimeIndex cutoff)
    (hprime : left.2.2 ≠ right.2.2) :
    EEPRH.Hat.chiralHatEulerOperator cutoff left right = 0 := by
  by_cases hchirality : left.1 = right.1
  · simp [EEPRH.Hat.chiralHatEulerOperator, hchirality,
      hatEulerCoupledOperator_offPrime_eq_zero _ left.2 right.2 hprime]
  · simp [EEPRH.Hat.chiralHatEulerOperator, hchirality]

end

end NativeExistingEulerCouplingCrosswalk
end AnalyticEEP
end Hat
end EEPRH
