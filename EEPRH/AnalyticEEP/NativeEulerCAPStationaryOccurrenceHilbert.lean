import EEPRH.AnalyticEEP.AnalyticDirectLimit
import EEPRH.AnalyticEEP.NativeEulerCAPOccurrencePorts

/-!
# Stationary Hilbert colligation of one legal Hat refinement

The published Hat substitution and its exact Perron--Frobenius slot
probabilities already define a genuine finite Hilbert-space isometry
`towerRefineL2Isometry`.  This file packages that map as the lossless
occurrence lift `Wₙ` and constructs its Hilbert adjoint `Pₙ`.

Thus `Pₙ Wₙ = I`, `Pₙ` is contractive, and the component discarded by `Pₙ`
is orthogonal to the range of `Wₙ`.  All statements are consequences of the
primitive legal Hat child slots and their PF normalization.  No Euler
parameter, Xi zero, passivity premise, or RH statement occurs here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPStationaryOccurrenceHilbert

open scoped RealInnerProductSpace

noncomputable section

/-- Parent-cylinder Hilbert carrier at one nonempty Hat depth. -/
abbrev StationaryParentCAPHilbert (depth : ℕ) :=
  CylinderL2 depth.succ

/-- Fully refined child-occurrence Hilbert carrier. -/
abbrev StationaryOccurrenceCAPHilbert (depth : ℕ) :=
  CylinderL2 depth.succ.succ

/--
`Wₙ`: the primitive PF-normalized legal Hat refinement, retaining the full
child occurrence address.
-/
def stationaryOccurrenceW
    (depth : ℕ) :
    StationaryParentCAPHilbert depth →ₗᵢ[ℝ]
      StationaryOccurrenceCAPHilbert depth :=
  towerRefineL2Isometry depth

/-- Continuous-linear form of the lossless occurrence lift. -/
def stationaryOccurrenceWCLM
    (depth : ℕ) :
    StationaryParentCAPHilbert depth →L[ℝ]
      StationaryOccurrenceCAPHilbert depth :=
  (stationaryOccurrenceW depth).toContinuousLinearMap

/--
`Pₙ`: conditional expectation/coarsening obtained as the Hilbert adjoint of
the PF-normalized occurrence lift.
-/
def stationaryOccurrenceP
    (depth : ℕ) :
    StationaryOccurrenceCAPHilbert depth →L[ℝ]
      StationaryParentCAPHilbert depth :=
  ContinuousLinearMap.adjoint (stationaryOccurrenceWCLM depth)

/-- `Pₙ Wₙ = I`: averaging a legal normalized refinement recovers its parent. -/
@[simp]
theorem stationaryOccurrenceP_W
    (depth : ℕ)
    (state : StationaryParentCAPHilbert depth) :
    stationaryOccurrenceP depth
        (stationaryOccurrenceW depth state) =
      state := by
  change
    (ContinuousLinearMap.adjoint
          (stationaryOccurrenceW depth).toContinuousLinearMap ∘L
        (stationaryOccurrenceW depth).toContinuousLinearMap)
        state =
      state
  rw [(stationaryOccurrenceW depth).adjoint_comp_self]
  rfl

/-- The occurrence lift is exactly norm preserving. -/
theorem norm_stationaryOccurrenceW
    (depth : ℕ)
    (state : StationaryParentCAPHilbert depth) :
    ‖stationaryOccurrenceW depth state‖ = ‖state‖ :=
  (stationaryOccurrenceW depth).norm_map state

/-- The primitive conditional expectation never increases Hilbert norm. -/
theorem norm_stationaryOccurrenceP_le
    (depth : ℕ)
    (state : StationaryOccurrenceCAPHilbert depth) :
    ‖stationaryOccurrenceP depth state‖ ≤ ‖state‖ := by
  calc
    ‖stationaryOccurrenceP depth state‖ ≤
        ‖stationaryOccurrenceP depth‖ * ‖state‖ :=
      (stationaryOccurrenceP depth).le_opNorm state
    _ = ‖stationaryOccurrenceWCLM depth‖ * ‖state‖ := by
      unfold stationaryOccurrenceP
      rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ 1 * ‖state‖ := by
      exact mul_le_mul_of_nonneg_right
        (stationaryOccurrenceW depth).norm_toContinuousLinearMap_le
        (norm_nonneg state)
    _ = ‖state‖ := one_mul _

/-- Orthogonal projection onto the visible legal-refinement range. -/
def stationaryOccurrenceVisibleProjection
    (depth : ℕ) :
    StationaryOccurrenceCAPHilbert depth →L[ℝ]
      StationaryOccurrenceCAPHilbert depth :=
  (stationaryOccurrenceWCLM depth).comp
    (stationaryOccurrenceP depth)

/-- Explicit detail/seam channel complementary to the visible projection. -/
def stationaryOccurrenceDetail
    (depth : ℕ)
    (state : StationaryOccurrenceCAPHilbert depth) :
    StationaryOccurrenceCAPHilbert depth :=
  state - stationaryOccurrenceVisibleProjection depth state

/-- Visible plus detail channels reconstruct the complete occurrence state. -/
theorem stationaryOccurrence_visible_add_detail
    (depth : ℕ)
    (state : StationaryOccurrenceCAPHilbert depth) :
    stationaryOccurrenceVisibleProjection depth state +
        stationaryOccurrenceDetail depth state =
      state := by
  unfold stationaryOccurrenceDetail
  abel

/-- The visible projection is contractive. -/
theorem norm_stationaryOccurrenceVisibleProjection_le
    (depth : ℕ)
    (state : StationaryOccurrenceCAPHilbert depth) :
    ‖stationaryOccurrenceVisibleProjection depth state‖ ≤
      ‖state‖ := by
  unfold stationaryOccurrenceVisibleProjection
  rw [ContinuousLinearMap.comp_apply]
  change
    ‖stationaryOccurrenceW depth
        (stationaryOccurrenceP depth state)‖ ≤ ‖state‖
  rw [norm_stationaryOccurrenceW]
  exact norm_stationaryOccurrenceP_le depth state

/-- The visible component is orthogonal to the retained detail channel. -/
theorem stationaryOccurrence_visible_orthogonal_detail
    (depth : ℕ)
    (state : StationaryOccurrenceCAPHilbert depth) :
    inner ℝ
        (stationaryOccurrenceVisibleProjection depth state)
        (stationaryOccurrenceDetail depth state) = 0 := by
  unfold stationaryOccurrenceVisibleProjection
    stationaryOccurrenceDetail
  rw [ContinuousLinearMap.comp_apply, inner_sub_right]
  have hadjoint :
      inner ℝ
          (stationaryOccurrenceWCLM depth
            (stationaryOccurrenceP depth state))
          state =
        inner ℝ
          (stationaryOccurrenceP depth state)
          (stationaryOccurrenceP depth state) := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hadjoint]
  have hisometry :=
    (stationaryOccurrenceW depth).inner_map_map
      (stationaryOccurrenceP depth state)
      (stationaryOccurrenceP depth state)
  change
    inner ℝ
        (stationaryOccurrenceP depth state)
        (stationaryOccurrenceP depth state) -
      inner ℝ
        (stationaryOccurrenceW depth
          (stationaryOccurrenceP depth state))
        (stationaryOccurrenceW depth
          (stationaryOccurrenceP depth state)) = 0
  rw [hisometry]
  exact sub_self _

set_option maxHeartbeats 800000 in
/-- Exact positive Pythagorean ledger for visible and detail occurrence ports. -/
theorem stationaryOccurrence_energy
    (depth : ℕ)
    (state : StationaryOccurrenceCAPHilbert depth) :
    ‖state‖ ^ 2 =
      ‖stationaryOccurrenceVisibleProjection depth state‖ ^ 2 +
      ‖stationaryOccurrenceDetail depth state‖ ^ 2 := by
  calc
    ‖state‖ ^ 2 =
        ‖stationaryOccurrenceVisibleProjection depth state +
          stationaryOccurrenceDetail depth state‖ ^ 2 := by
      rw [stationaryOccurrence_visible_add_detail]
    _ =
        ‖stationaryOccurrenceVisibleProjection depth state‖ ^ 2 +
          ‖stationaryOccurrenceDetail depth state‖ ^ 2 := by
      simpa only [pow_two] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (stationaryOccurrenceVisibleProjection depth state)
          (stationaryOccurrenceDetail depth state)
          (stationaryOccurrence_visible_orthogonal_detail depth state)

end

end NativeEulerCAPStationaryOccurrenceHilbert
end AnalyticEEP
end HatHull
end EEPRH
