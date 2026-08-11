import EEPRH.AnalyticEEP.NativePrimeHatClockObstruction
import EEPRH.AnalyticEEP.NativeEulerProduct
import EEPRH.AnalyticEEP.TwoSidedScaleFlow
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# The infinite prime-indexed Hat orbit carrier

The one-clock obstruction forces the arithmetic source to retain one
primitive channel per prime.  This file constructs that carrier directly:

`l² (PrimeIndex × TwoSidedHierarchy, ℂ)`.

The first coordinate is the primitive arithmetic orbit; the second is the
legal two-sided Hat inflation hierarchy.  On the closed right half-plane the
prime transfer is a bounded diagonal operator, constant along each Hat
hierarchy fibre.  This is an actual infinite operator, not a finite cutoff or
an arbitrary scalar serializer.

Mathlib does not currently provide the trace-class ideal or Fredholm
determinant required to assign this operator the completed determinant.  The
construction below therefore stops at the bounded source-coupled carrier and
its exact coordinate action.
-/

namespace EEPRH
namespace Hat
namespace AnalyticEEP
namespace NativeInfinitePrimeHatTransfer

open scoped ENNReal lp
open NativePrimeHatClockObstruction

noncomputable section

/-- The native prime index constructed in the tile-first Euler layer. -/
abbrev PrimeIndex :=
  EEPRH.HatHull.AnalyticEEP.NativeEuler.PrimeIndex

/-- The authenticated two-sided Hat inflation hierarchy. -/
abbrev TwoSidedHierarchy :=
  EEPRH.HatHull.AnalyticEEP.TwoSidedHierarchy

/-- Independently indexed primitive-prime channels over every Hat scale. -/
abbrev PrimeHatOrbitHilbert :=
  ℓ²(PrimeIndex × TwoSidedHierarchy, ℂ)

/-- Singleton orbit states use classical equality on the infinite index set. -/
local instance primeHatOrbitDecidableEq :
    DecidableEq (PrimeIndex × TwoSidedHierarchy) :=
  Classical.decEq _

/-- Scalar action of one prime transfer weight on one fibre. -/
def primeFibreMultiplier
    (s : ℂ)
    (index : PrimeIndex × TwoSidedHierarchy) :
    ℂ →L[ℂ] ℂ :=
  ContinuousLinearMap.lsmul ℂ ℂ
    ((index.1.1 : ℂ) ^ (-s))

/-- Every prime-fibre multiplier has norm at most one on `0 ≤ re s`. -/
theorem norm_primeFibreMultiplier_le_one
    {s : ℂ}
    (hs : 0 ≤ s.re)
    (index : PrimeIndex × TwoSidedHierarchy) :
    ‖primeFibreMultiplier s index‖ ≤ 1 := by
  rw [primeFibreMultiplier,
    ContinuousLinearMap.opNorm_lsmul_apply]
  rw [Complex.norm_natCast_cpow_of_pos index.1.2.pos]
  exact
    Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast index.1.2.one_le)
      (by simp [hs])

/--
The bounded infinite prime transfer on the prime-indexed Hat carrier.
-/
def infinitePrimeHatTransfer
    (s : ℂ)
    (hs : 0 ≤ s.re) :
    PrimeHatOrbitHilbert →L[ℂ]
      PrimeHatOrbitHilbert :=
  lp.mapCLM 2
    (primeFibreMultiplier s)
    zero_le_one
    (norm_primeFibreMultiplier_le_one hs)

/-- The infinite transfer has operator norm at most one. -/
theorem norm_infinitePrimeHatTransfer_le_one
    (s : ℂ)
    (hs : 0 ≤ s.re) :
    ‖infinitePrimeHatTransfer s hs‖ ≤ 1 := by
  exact lp.norm_mapCLM_le 2
    (primeFibreMultiplier s)
    zero_le_one
    (norm_primeFibreMultiplier_le_one hs)

/-- Coordinate action is exactly multiplication by the prime orbit weight. -/
@[simp]
theorem infinitePrimeHatTransfer_apply
    (s : ℂ)
    (hs : 0 ≤ s.re)
    (state : PrimeHatOrbitHilbert)
    (index : PrimeIndex × TwoSidedHierarchy) :
    infinitePrimeHatTransfer s hs state index =
      (index.1.1 : ℂ) ^ (-s) * state index := by
  rfl

/--
One primitive prime/scale basis vector remains in its own channel.  Repeated
application therefore produces the prime-power return weights.
-/
theorem infinitePrimeHatTransfer_single
    (s : ℂ)
    (hs : 0 ≤ s.re)
    (index : PrimeIndex × TwoSidedHierarchy)
    (value : ℂ) :
    infinitePrimeHatTransfer s hs
        (lp.single 2 index value) =
      lp.single 2 index
        (((index.1.1 : ℂ) ^ (-s)) * value) := by
  classical
  apply lp.ext
  funext other
  by_cases hother : other = index
  · subst other
    simp
  · simp [hother]

/--
The arithmetic multiplier is independent of the Hat hierarchy coordinate.
This is the exact fibrewise compatibility needed before adding a nontrivial
CAP interaction or determinant renormalization.
-/
theorem primeFibreMultiplier_scale_independent
    (s : ℂ)
    (prime : PrimeIndex)
    (left right : TwoSidedHierarchy) :
    primeFibreMultiplier s (prime, left) =
      primeFibreMultiplier s (prime, right) :=
  rfl

end

end NativeInfinitePrimeHatTransfer
end AnalyticEEP
end Hat
end EEPRH
