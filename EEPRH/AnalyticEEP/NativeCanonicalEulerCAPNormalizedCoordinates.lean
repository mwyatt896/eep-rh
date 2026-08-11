import EEPRH.AnalyticEEP.NativeCanonicalEulerCAPCoordinates

/-!
# Normalized reciprocal coordinates for the canonical Euler CAP carrier

The closed-coordinate substitution is linear, while the corrected canonical
Euler junction contains both multiplication and addition.  This file isolates
the exact linear fact needed to compare those two structures: the semantic
decoder diagonalizes every closed-coordinate pair, not only pairs in the
image of the root encoder.  Multiplication by the opposite Hat root then
trivializes both reciprocal channels at every finite depth.

No analytic source, zero condition, passivity condition, Green identity,
spectral admission, critical-line statement, or RH premise is used here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCAPNormalizedCoordinates

open scoped QuadraticAlgebra
open NativeCanonicalEulerCAPCoordinates
open NativeEulerCAPTileFirst
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Diagonal decoder/refinement intertwining -/

/-- The two diagonal reciprocal refinement multipliers. -/
def canonicalReciprocalRefinement
    (value : Fin 2 → PhaseScalar) : Fin 2 → PhaseScalar :=
  ![
    phaseRealScale etaReal * value 0,
    phaseRealScale etaConjReal * value 1
  ]

/-- The contracting Hat root satisfies the same reciprocal polynomial as the
expanding root. -/
theorem etaConjReal_relation :
    etaConjReal ^ 2 - 3 * etaConjReal + 1 = 0 := by
  have hsqrt : (Real.sqrt 5) ^ 2 = 5 := by
    norm_num
  rw [etaConjReal]
  nlinarith

set_option maxHeartbeats 1000000 in
/--
The semantic decoder intertwines occurrence-derived refinement with the two
diagonal Hat scales for every ambient closed-coordinate pair.  In particular,
this theorem has no encoded-image premise.
-/
theorem closedCAPCoordinatesToReciprocal_refine
    (closed : Fin 2 → AP.XiCoeff PhaseScalar) :
    closedCAPCoordinatesToReciprocal
        (refineClosedCoordinates closed) =
      canonicalReciprocalRefinement
        (closedCAPCoordinatesToReciprocal closed) := by
  have heta :
      phaseRealScale etaReal ^ 2 =
        3 * phaseRealScale etaReal - 1 := by
    have hreal : etaReal ^ 2 = 3 * etaReal - 1 := by
      nlinarith [etaReal_relation]
    change
      realToPhaseHom etaReal ^ 2 =
        3 * realToPhaseHom etaReal - 1
    simpa only [map_pow, map_sub, map_ofNat, map_mul, map_one] using
      congrArg realToPhaseHom hreal
  have hetaConj :
      phaseRealScale etaConjReal ^ 2 =
        3 * phaseRealScale etaConjReal - 1 := by
    have hreal : etaConjReal ^ 2 = 3 * etaConjReal - 1 := by
      nlinarith [etaConjReal_relation]
    change
      realToPhaseHom etaConjReal ^ 2 =
        3 * realToPhaseHom etaConjReal - 1
    simpa only [map_pow, map_sub, map_ofNat, map_mul, map_one] using
      congrArg realToPhaseHom hreal
  funext channel
  fin_cases channel
  · simp [closedCAPCoordinatesToReciprocal,
      refineClosedCoordinates, canonicalReciprocalRefinement,
      QuadraticAlgebra.re_mul]
    linear_combination -(closed 0).re * heta
  · simp [closedCAPCoordinatesToReciprocal,
      refineClosedCoordinates, canonicalReciprocalRefinement,
      QuadraticAlgebra.re_mul]
    linear_combination -(closed 0).re * hetaConj

/-! ## Opposite-root normalization -/

/-- Raw semantic decoding of one concrete closed-coordinate pair. -/
def rawClosedCAPDecoder
    (closed : Fin 2 → AP.XiCoeff PhaseScalar) :
    Fin 2 → PhaseScalar :=
  closedCAPCoordinatesToReciprocal closed

/-- Opposite-root trivialization of the two reciprocal channels. -/
def normalizedClosedCAPDecoder
    (depth : ℕ)
    (closed : Fin 2 → AP.XiCoeff PhaseScalar) :
    Fin 2 → PhaseScalar :=
  ![
    phaseRealScale (etaConjReal ^ depth) *
      closedCAPCoordinatesToReciprocal closed 0,
    phaseRealScale (etaReal ^ depth) *
      closedCAPCoordinatesToReciprocal closed 1
  ]

/-- Normalize one expanding step by the contracting Hat root. -/
theorem phaseRealScale_etaConj_pow_succ_mul_etaReal
    (depth : ℕ) (value : PhaseScalar) :
    phaseRealScale (etaConjReal ^ (depth + 1)) *
        (phaseRealScale etaReal * value) =
      phaseRealScale (etaConjReal ^ depth) * value := by
  have hpow :
      phaseRealScale (etaConjReal ^ (depth + 1)) =
        phaseRealScale (etaConjReal ^ depth) *
          phaseRealScale etaConjReal := by
    rw [pow_succ, phaseRealScale, phaseRealScale, phaseRealScale, map_mul]
  have hunit :
      phaseRealScale etaConjReal * phaseRealScale etaReal = 1 := by
    rw [phaseRealScale, phaseRealScale, ← map_mul,
      mul_comm, etaReal_mul_etaConjReal, map_one]
  rw [hpow]
  calc
    (phaseRealScale (etaConjReal ^ depth) * phaseRealScale etaConjReal) *
          (phaseRealScale etaReal * value) =
        phaseRealScale (etaConjReal ^ depth) *
          ((phaseRealScale etaConjReal * phaseRealScale etaReal) * value) := by
            ring
    _ = phaseRealScale (etaConjReal ^ depth) * value := by
      rw [hunit, one_mul]

/-- Normalize one contracting step by the expanding Hat root. -/
theorem phaseRealScale_etaReal_pow_succ_mul_etaConj
    (depth : ℕ) (value : PhaseScalar) :
    phaseRealScale (etaReal ^ (depth + 1)) *
        (phaseRealScale etaConjReal * value) =
      phaseRealScale (etaReal ^ depth) * value := by
  have hpow :
      phaseRealScale (etaReal ^ (depth + 1)) =
        phaseRealScale (etaReal ^ depth) * phaseRealScale etaReal := by
    rw [pow_succ, phaseRealScale, phaseRealScale, phaseRealScale, map_mul]
  have hunit :
      phaseRealScale etaReal * phaseRealScale etaConjReal = 1 := by
    rw [phaseRealScale, phaseRealScale, ← map_mul,
      etaReal_mul_etaConjReal, map_one]
  rw [hpow]
  calc
    (phaseRealScale (etaReal ^ depth) * phaseRealScale etaReal) *
          (phaseRealScale etaConjReal * value) =
        phaseRealScale (etaReal ^ depth) *
          ((phaseRealScale etaReal * phaseRealScale etaConjReal) * value) := by
            ring
    _ = phaseRealScale (etaReal ^ depth) * value := by
      rw [hunit, one_mul]

/-- Normalize-after-refine equals normalization at the preceding depth. -/
theorem normalizedClosedCAPDecoder_refine
    (depth : ℕ)
    (closed : Fin 2 → AP.XiCoeff PhaseScalar) :
    normalizedClosedCAPDecoder (depth + 1)
        (refineClosedCoordinates closed) =
      normalizedClosedCAPDecoder depth closed := by
  funext channel
  fin_cases channel
  · rw [normalizedClosedCAPDecoder, normalizedClosedCAPDecoder,
      closedCAPCoordinatesToReciprocal_refine]
    change
      phaseRealScale (etaConjReal ^ (depth + 1)) *
          (phaseRealScale etaReal *
            closedCAPCoordinatesToReciprocal closed 0) =
        phaseRealScale (etaConjReal ^ depth) *
          closedCAPCoordinatesToReciprocal closed 0
    exact phaseRealScale_etaConj_pow_succ_mul_etaReal _ _
  · rw [normalizedClosedCAPDecoder, normalizedClosedCAPDecoder,
      closedCAPCoordinatesToReciprocal_refine]
    change
      phaseRealScale (etaReal ^ (depth + 1)) *
          (phaseRealScale etaConjReal *
            closedCAPCoordinatesToReciprocal closed 1) =
        phaseRealScale (etaReal ^ depth) *
          closedCAPCoordinatesToReciprocal closed 1
    exact phaseRealScale_etaReal_pow_succ_mul_etaConj _ _

/-- Exact raw reciprocal scale formula after any number of refinements. -/
theorem closedCAPCoordinatesToReciprocal_refine_iterate
    (depth : ℕ)
    (closed : Fin 2 → AP.XiCoeff PhaseScalar) :
    closedCAPCoordinatesToReciprocal
        ((refineClosedCoordinates^[depth]) closed) =
      ![
        phaseRealScale (etaReal ^ depth) *
          closedCAPCoordinatesToReciprocal closed 0,
        phaseRealScale (etaConjReal ^ depth) *
          closedCAPCoordinatesToReciprocal closed 1
      ] := by
  induction depth with
  | zero =>
      funext channel
      fin_cases channel <;>
        simp [phaseRealScale]
  | succ depth ih =>
      rw [Function.iterate_succ_apply',
        closedCAPCoordinatesToReciprocal_refine, ih]
      funext channel
      fin_cases channel
      · simp [canonicalReciprocalRefinement,
          pow_succ, phaseRealScale, map_mul]
        rw [← mul_assoc, phaseMk_mul]
        simp [mul_comm]
      · simp [canonicalReciprocalRefinement,
          pow_succ, phaseRealScale, map_mul]
        rw [← mul_assoc, phaseMk_mul]
        simp [mul_comm]

/-- Iterated normalized decoding is exactly the root decoder. -/
theorem normalizedClosedCAPDecoder_refine_iterate
    (depth : ℕ)
    (closed : Fin 2 → AP.XiCoeff PhaseScalar) :
    normalizedClosedCAPDecoder depth
        ((refineClosedCoordinates^[depth]) closed) =
      closedCAPCoordinatesToReciprocal closed := by
  induction depth with
  | zero =>
      funext channel
      fin_cases channel <;>
        simp [normalizedClosedCAPDecoder, phaseRealScale]
  | succ depth ih =>
      rw [Function.iterate_succ_apply',
        normalizedClosedCAPDecoder_refine, ih]

end

end NativeCanonicalEulerCAPNormalizedCoordinates
end AnalyticEEP
end HatHull
end EEPRH
