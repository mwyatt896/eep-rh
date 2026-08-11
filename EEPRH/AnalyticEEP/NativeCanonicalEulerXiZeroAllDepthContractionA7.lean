import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroAugmentedCommutingSquareA6
import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroCrossClockIncidence

/-!
# Gate A7: finite incidence energy and the all-depth contraction test

The A5 promotion already lands in the project's certified occurrence
`PiLp 2` Hilbert space.  Consequently the finite augmented energy is pulled
back from that norm; no second inner-product instance or coordinatewise
`Finset.sum` is introduced here.

There are two logically different estimates:

* the stationary-`H` promotion has operator norm at most one; and
* the horizontal analytic-radius cocycle would have to decay under vertical
  collared refinement in order to close the requested telescope.

The first statement is true.  The second fails at the first radius step for
every strict, depth-independent contraction factor.  Indeed the compiled
affine-orbit law makes the horizontal cocycle exactly independent of
collared depth, while the cross-clock feasibility gate proves that its
radius-zero value is outside a linear range and hence nonzero.

Thus this file is a certified Gate-A7 stop result.  It does not assert an
all-depth contraction, an oriented-coboundary identity, asymptotic Stokes
closure, or an RH conclusion.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroAllDepthContractionA7

open CAPDirectedEdgeCollarAmbiguity
open NativeCanonicalEulerXiZeroAffineSourceOrbit
open NativeCanonicalEulerXiZeroCrossClockIncidence
open NativeCanonicalEulerXiZeroAugmentedAffinePathTransportA4
open NativeCanonicalEulerXiZeroAugmentedAffineContinuousPromotionA5
open NativeCanonicalEulerXiZeroAugmentedCommutingSquareA6

noncomputable section

/-! ## The finite pulled-back PiLp energy -/

/-- The finite incidence energy of an augmented face state.  The state first
passes through the literal A6 augmented collared boundary and then through
the bounded A5 promotion into the existing occurrence `PiLp 2` Hilbert
space. -/
def a7AugmentedAffineIncidenceEnergy
    (phase : HMiddleReversePhase)
    (state : A6AugmentedFaceState) : ℝ :=
  2 * ‖stationaryHAffineContinuousPromotion phase
    (a6AugmentedCollaredBoundaryLinear state)‖ ^ 2

theorem a7AugmentedAffineIncidenceEnergy_nonnegative
    (phase : HMiddleReversePhase)
    (state : A6AugmentedFaceState) :
    0 ≤ a7AugmentedAffineIncidenceEnergy phase state := by
  unfold a7AugmentedAffineIncidenceEnergy
  positivity

/-- Exact projection formula.  The A6 square carries the affine source fibre
unchanged, and the A5 promotion is isometric on precisely that fibre. -/
theorem a7AugmentedAffineIncidenceEnergy_source
    (phase : HMiddleReversePhase)
    (state : A6AugmentedFaceState) :
    a7AugmentedAffineIncidenceEnergy phase state = 2 * ‖state.2‖ ^ 2 := by
  unfold a7AugmentedAffineIncidenceEnergy
  rw [norm_stationaryHAffineContinuousPromotion,
    a6AugmentedCollaredBoundaryLinear_source]

/-- The uniform operator estimate imported from the actual A5 promotion.
It is independent of the analytic radius and collared depth. -/
theorem a7Promotion_uniform_norm_le_one
    (phase : HMiddleReversePhase) :
    ‖stationaryHAffineContinuousPromotion phase‖ ≤ 1 :=
  stationaryHAffineContinuousPromotion_norm_le_one phase

/-! ## Horizontal analytic-radius energy -/

/-- The energy of the genuine horizontal affine radius increment, measured
in the same certified occurrence Hilbert space. -/
def a7HorizontalRadiusIncrementEnergy
    (sigma tau : ℝ) (radius depth : ℕ) : ℝ :=
  2 * ‖canonicalSourceAwareAffineRadiusCocycle
    sigma tau radius depth‖ ^ 2

theorem a7HorizontalRadiusIncrementEnergy_nonnegative
    (sigma tau : ℝ) (radius depth : ℕ) :
    0 ≤ a7HorizontalRadiusIncrementEnergy sigma tau radius depth := by
  unfold a7HorizontalRadiusIncrementEnergy
  positivity

/-- The energy inherits exact vertical-depth invariance from the compiled
two-clock affine carrier. -/
theorem a7HorizontalRadiusIncrementEnergy_depth_independent
    (sigma tau : ℝ) (radius leftDepth rightDepth : ℕ) :
    a7HorizontalRadiusIncrementEnergy sigma tau radius leftDepth =
      a7HorizontalRadiusIncrementEnergy sigma tau radius rightDepth := by
  unfold a7HorizontalRadiusIncrementEnergy
  rw [canonicalSourceAwareAffineRadiusCocycle_depth_independent
    sigma tau radius leftDepth rightDepth]

theorem a7HorizontalRadiusIncrementEnergy_vertical_step
    (sigma tau : ℝ) (radius depth : ℕ) :
    a7HorizontalRadiusIncrementEnergy sigma tau radius (depth + 1) =
      a7HorizontalRadiusIncrementEnergy sigma tau radius depth :=
  a7HorizontalRadiusIncrementEnergy_depth_independent
    sigma tau radius (depth + 1) depth

/-! ## Radius 0 -> 1 feasibility test -/

/-- The first horizontal cocycle is nonzero.  Otherwise it would be the
image of zero under the coherent synthesis, contradicting the certified
non-membership result. -/
theorem a7FirstHorizontalRadiusCocycle_ne_zero
    (sigma tau : ℝ) (depth : ℕ) :
    canonicalSourceAwareAffineRadiusCocycle sigma tau 0 depth ≠ 0 := by
  intro hzero
  apply
    canonicalSourceAwareAffineRadiusCocycle_zero_not_mem_coherentRange
      sigma tau depth
  refine ⟨0, ?_⟩
  simp [hzero]

theorem a7FirstHorizontalRadiusIncrementEnergy_pos
    (sigma tau : ℝ) (depth : ℕ) :
    0 < a7HorizontalRadiusIncrementEnergy sigma tau 0 depth := by
  unfold a7HorizontalRadiusIncrementEnergy
  have hnorm :
      0 < ‖canonicalSourceAwareAffineRadiusCocycle sigma tau 0 depth‖ :=
    norm_pos_iff.mpr (a7FirstHorizontalRadiusCocycle_ne_zero sigma tau depth)
  positivity

/-- Exact Gate-A7 stop theorem.  No strict constant `q < 1`, independent of
depth, can contract the first horizontal radius energy along the vertical
collared hierarchy.  The obstruction is mathematical rather than an
elaboration or type-class failure. -/
theorem no_strict_allDepth_horizontalRadiusContraction
    (sigma tau : ℝ) :
    ¬ ∃ q : ℝ,
        0 ≤ q ∧ q < 1 ∧
          ∀ depth : ℕ,
            a7HorizontalRadiusIncrementEnergy sigma tau 0 (depth + 1) ≤
              q * a7HorizontalRadiusIncrementEnergy sigma tau 0 depth := by
  rintro ⟨q, _hq_nonnegative, hq_strict, hcontract⟩
  have hstep := hcontract 0
  rw [a7HorizontalRadiusIncrementEnergy_vertical_step] at hstep
  have hpositive :=
    a7FirstHorizontalRadiusIncrementEnergy_pos sigma tau 0
  nlinarith

/-- In particular, even the requested local radius `0 -> 1` test has exact
vertical contraction factor one, not a strict factor. -/
theorem a7FirstRadius_local_strict_contraction_fails
    (sigma tau q : ℝ) (hq : q < 1) (depth : ℕ) :
    ¬ a7HorizontalRadiusIncrementEnergy sigma tau 0 (depth + 1) ≤
        q * a7HorizontalRadiusIncrementEnergy sigma tau 0 depth := by
  intro hcontract
  rw [a7HorizontalRadiusIncrementEnergy_vertical_step] at hcontract
  have hpositive :=
    a7FirstHorizontalRadiusIncrementEnergy_pos sigma tau depth
  nlinarith

end

end NativeCanonicalEulerXiZeroAllDepthContractionA7
end AnalyticEEP
end HatHull
end EEPRH
