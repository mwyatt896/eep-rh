import EEPRH.AnalyticEEP.NativeInfinitePrimeHatTransfer
import EEPRH.AnalyticEEP.NativePositiveRealEulerEEP
import EEPRH.AnalyticEEP.NativeSelfDualThetaKernel

/-!
# A summable prime transfer on one canonical Hat scale sector

The bounded transfer on `PrimeIndex × TwoSidedHierarchy` repeats each prime
weight at every Hat scale and therefore has infinite spectral multiplicity.
That operator is the correct ambient carrier, but not the determinant
operator.

This file defines the determinant sector intrinsically: for every primitive
prime, retain the central marked Hat hierarchy and kill its orthogonal
coordinate fibres.  The resulting diagonal family has exactly one nonzero
weight `p^(-s)` per prime.  On `1 < re s`, Lean proves absolute summability of
those nonzero eigenvalues.  This is the diagonal nuclearity datum required by
the Euler determinant, without duplicating it over infinitely many scales.

Mathlib currently has no trace-class/Fredholm determinant API, so the file
proves the full summable diagonal datum rather than asserting an unavailable
bundled trace-class instance.
-/

namespace EEPRH
namespace Hat
namespace AnalyticEEP
namespace NativeSummablePrimeHatTransfer

open scoped ENNReal lp
open NativeInfinitePrimeHatTransfer

noncomputable section

local instance primeHatOrbitDecidableEq :
    DecidableEq (PrimeIndex × TwoSidedHierarchy) :=
  Classical.decEq _

local instance twoSidedHierarchyDecidableEq :
    DecidableEq TwoSidedHierarchy :=
  Classical.decEq _

/-- The canonical central marked Hat hierarchy used by the determinant line. -/
def centralHatHierarchy : TwoSidedHierarchy :=
  EEPRH.HatHull.AnalyticEEP.markedScaleHierarchy 0

/--
One fibre multiplier for the summable determinant sector.  Only the canonical
central Hat hierarchy carries the prime eigenvalue.
-/
def summablePrimeFibreMultiplier
    (s : ℂ)
    (index : PrimeIndex × TwoSidedHierarchy) :
    ℂ →L[ℂ] ℂ :=
  if index.2 = centralHatHierarchy then
    ContinuousLinearMap.lsmul ℂ ℂ
      ((index.1.1 : ℂ) ^ (-s))
  else 0

/-- The determinant-sector fibre multipliers are uniformly contractive. -/
theorem norm_summablePrimeFibreMultiplier_le_one
    {s : ℂ}
    (hs : 0 ≤ s.re)
    (index : PrimeIndex × TwoSidedHierarchy) :
    ‖summablePrimeFibreMultiplier s index‖ ≤ 1 := by
  unfold summablePrimeFibreMultiplier
  split_ifs
  · rw [ContinuousLinearMap.opNorm_lsmul_apply]
    rw [Complex.norm_natCast_cpow_of_pos index.1.2.pos]
    exact
      Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast index.1.2.one_le)
        (by simp [hs])
  · simp

/-- The bounded determinant-sector operator on the full prime/Hat carrier. -/
def summablePrimeHatTransfer
    (s : ℂ)
    (hs : 0 ≤ s.re) :
    PrimeHatOrbitHilbert →L[ℂ]
      PrimeHatOrbitHilbert :=
  lp.mapCLM 2
    (summablePrimeFibreMultiplier s)
    zero_le_one
    (norm_summablePrimeFibreMultiplier_le_one hs)

/-- The determinant-sector operator has norm at most one. -/
theorem norm_summablePrimeHatTransfer_le_one
    (s : ℂ)
    (hs : 0 ≤ s.re) :
    ‖summablePrimeHatTransfer s hs‖ ≤ 1 := by
  exact lp.norm_mapCLM_le 2
    (summablePrimeFibreMultiplier s)
    zero_le_one
    (norm_summablePrimeFibreMultiplier_le_one hs)

/-- Exact coordinate action on the canonical Hat determinant sector. -/
@[simp]
theorem summablePrimeHatTransfer_apply_central
    (s : ℂ)
    (hs : 0 ≤ s.re)
    (state : PrimeHatOrbitHilbert)
    (prime : PrimeIndex) :
    summablePrimeHatTransfer s hs state
        (prime, centralHatHierarchy) =
      (prime.1 : ℂ) ^ (-s) *
        state (prime, centralHatHierarchy) := by
  change
    (summablePrimeFibreMultiplier s
      (prime, centralHatHierarchy))
        (state (prime, centralHatHierarchy)) = _
  simp [summablePrimeFibreMultiplier]

/-- All noncentral Hat hierarchy coordinates are annihilated. -/
@[simp]
theorem summablePrimeHatTransfer_apply_off_central
    (s : ℂ)
    (hs : 0 ≤ s.re)
    (state : PrimeHatOrbitHilbert)
    (prime : PrimeIndex)
    (hierarchy : TwoSidedHierarchy)
    (hoff : hierarchy ≠ centralHatHierarchy) :
    summablePrimeHatTransfer s hs state
        (prime, hierarchy) = 0 := by
  change
    (summablePrimeFibreMultiplier s (prime, hierarchy))
        (state (prime, hierarchy)) = 0
  simp [summablePrimeFibreMultiplier, hoff]

/--
The nonzero diagonal eigenvalue norms are summable in the Euler half-plane.
This is the exact diagonal trace-class criterion for the canonical Hat
determinant sector.
-/
theorem summable_primeHatEigenvalue_norm
    {s : ℂ}
    (hs : 1 < s.re) :
    Summable
      (fun prime : PrimeIndex =>
        ‖(prime.1 : ℂ) ^ (-s)‖) := by
  have hsum :
      Summable
        (fun prime : PrimeIndex =>
          EEPRH.HatHull.AnalyticEEP.NativePositiveRealEuler.realPowerTerm
            s.re prime.1) :=
    (EEPRH.HatHull.AnalyticEEP.NativePositiveRealEuler.realPowerTerm_summable
      hs).comp_injective Subtype.val_injective
  apply (summable_congr (g := fun prime : PrimeIndex =>
    EEPRH.HatHull.AnalyticEEP.NativePositiveRealEuler.realPowerTerm
      s.re prime.1) ?_).mpr hsum
  intro prime
  rw [Complex.norm_natCast_cpow_of_pos prime.2.pos]
  simp only [Complex.neg_re]
  rw [Real.rpow_neg (Nat.cast_nonneg prime.1)]
  rfl

end

end NativeSummablePrimeHatTransfer
end AnalyticEEP
end Hat
end EEPRH
