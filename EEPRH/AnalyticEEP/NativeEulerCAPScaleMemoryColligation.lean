import EEPRH.AnalyticEEP.NativeEulerCAPStationaryOccurrenceHilbert

/-!
# The incidence-derived Hat scale-memory colligation

One PF-normalized legal Hat refinement is an isometry `W`, and its Hilbert
adjoint `P = W*` is the canonical coarsening.  Hence

`Q = W P`

is the visible orthogonal projection and

`D = I - Q`

is the authenticated occurrence-detail projection.  This file packages the
two complementary projections as the fixed non-swap colligation

`U (x,y) = (Q x + D y, D x - Q y)`.

The second coordinate is genuine scale memory: it consists only of legal
child-occurrence information erased by coarsening.  The complete visible plus
memory energy is preserved exactly.  No Euler parameter, Xi value, zero
predicate, passivity premise, or RH statement occurs in the construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPScaleMemoryColligation

open scoped RealInnerProductSpace
open NativeEulerCAPStationaryOccurrenceHilbert

noncomputable section

/-- The authenticated detail projection `D = I - W P`. -/
def stationaryOccurrenceDetailCLM
    (depth : ℕ) :
    StationaryOccurrenceCAPHilbert depth →L[ℝ]
      StationaryOccurrenceCAPHilbert depth :=
  ContinuousLinearMap.id ℝ _ -
    stationaryOccurrenceVisibleProjection depth

@[simp]
theorem stationaryOccurrenceDetailCLM_apply
    (depth : ℕ)
    (state : StationaryOccurrenceCAPHilbert depth) :
    stationaryOccurrenceDetailCLM depth state =
      stationaryOccurrenceDetail depth state := by
  rfl

/-- Visible and detail projections are orthogonal even when evaluated on
different occurrence states. -/
theorem stationaryOccurrence_visible_orthogonal_detail_cross
    (depth : ℕ)
    (left right : StationaryOccurrenceCAPHilbert depth) :
    inner ℝ
        (stationaryOccurrenceVisibleProjection depth left)
        (stationaryOccurrenceDetail depth right) = 0 := by
  unfold stationaryOccurrenceVisibleProjection
    stationaryOccurrenceDetail
  rw [ContinuousLinearMap.comp_apply, inner_sub_right]
  have hadjoint :
      inner ℝ
          (stationaryOccurrenceWCLM depth
            (stationaryOccurrenceP depth left))
          right =
        inner ℝ
          (stationaryOccurrenceP depth left)
          (stationaryOccurrenceP depth right) := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hadjoint]
  have hisometry :=
    (stationaryOccurrenceW depth).inner_map_map
      (stationaryOccurrenceP depth left)
      (stationaryOccurrenceP depth right)
  change
    inner ℝ
        (stationaryOccurrenceP depth left)
        (stationaryOccurrenceP depth right) -
      inner ℝ
        (stationaryOccurrenceW depth
          (stationaryOccurrenceP depth left))
        (stationaryOccurrenceW depth
          (stationaryOccurrenceP depth right)) = 0
  rw [hisometry]
  exact sub_self _

/-- Detail is orthogonal to visible range in the opposite order as well. -/
theorem stationaryOccurrence_detail_orthogonal_visible_cross
    (depth : ℕ)
    (left right : StationaryOccurrenceCAPHilbert depth) :
    inner ℝ
        (stationaryOccurrenceDetail depth left)
        (stationaryOccurrenceVisibleProjection depth right) = 0 := by
  rw [real_inner_comm]
  exact stationaryOccurrence_visible_orthogonal_detail_cross
    depth right left

/-- A visible occurrence is fixed by the visible projection. -/
@[simp]
theorem stationaryOccurrenceVisibleProjection_idempotent
    (depth : ℕ)
    (state : StationaryOccurrenceCAPHilbert depth) :
    stationaryOccurrenceVisibleProjection depth
        (stationaryOccurrenceVisibleProjection depth state) =
      stationaryOccurrenceVisibleProjection depth state := by
  unfold stationaryOccurrenceVisibleProjection
  simp only [ContinuousLinearMap.comp_apply]
  change
    stationaryOccurrenceW depth
        (stationaryOccurrenceP depth
          (stationaryOccurrenceW depth
            (stationaryOccurrenceP depth state))) =
      stationaryOccurrenceW depth
        (stationaryOccurrenceP depth state)
  rw [stationaryOccurrenceP_W]

/-- The detail projection kills visible occurrence data. -/
@[simp]
theorem stationaryOccurrenceDetail_visibleProjection
    (depth : ℕ)
    (state : StationaryOccurrenceCAPHilbert depth) :
    stationaryOccurrenceDetail depth
        (stationaryOccurrenceVisibleProjection depth state) = 0 := by
  unfold stationaryOccurrenceDetail
  rw [stationaryOccurrenceVisibleProjection_idempotent]
  exact sub_self _

/-- Coarsening kills authenticated detail. -/
@[simp]
theorem stationaryOccurrenceP_detail
    (depth : ℕ)
    (state : StationaryOccurrenceCAPHilbert depth) :
    stationaryOccurrenceP depth
      (stationaryOccurrenceDetail depth state) = 0 := by
  unfold stationaryOccurrenceDetail
  rw [map_sub]
  change
    stationaryOccurrenceP depth state -
        stationaryOccurrenceP depth
          (stationaryOccurrenceW depth
            (stationaryOccurrenceP depth state)) = 0
  rw [stationaryOccurrenceP_W]
  exact sub_self _

/-- Visible projection kills authenticated detail. -/
@[simp]
theorem stationaryOccurrenceVisibleProjection_detail
    (depth : ℕ)
    (state : StationaryOccurrenceCAPHilbert depth) :
    stationaryOccurrenceVisibleProjection depth
        (stationaryOccurrenceDetail depth state) =
      0 := by
  unfold stationaryOccurrenceVisibleProjection
  rw [ContinuousLinearMap.comp_apply, stationaryOccurrenceP_detail]
  simp

/-- Detail is fixed by the detail projection. -/
@[simp]
theorem stationaryOccurrenceDetail_idempotent
    (depth : ℕ)
    (state : StationaryOccurrenceCAPHilbert depth) :
    stationaryOccurrenceDetail depth
        (stationaryOccurrenceDetail depth state) =
      stationaryOccurrenceDetail depth state := by
  change
    stationaryOccurrenceDetail depth state -
        stationaryOccurrenceVisibleProjection depth
          (stationaryOccurrenceDetail depth state) =
      stationaryOccurrenceDetail depth state
  rw [stationaryOccurrenceVisibleProjection_detail]
  simp

@[simp]
theorem stationaryOccurrenceDetail_zero
    (depth : ℕ) :
    stationaryOccurrenceDetail depth 0 = 0 := by
  unfold stationaryOccurrenceDetail
  simp

@[simp]
theorem stationaryOccurrenceDetail_add
    (depth : ℕ)
    (left right : StationaryOccurrenceCAPHilbert depth) :
    stationaryOccurrenceDetail depth (left + right) =
      stationaryOccurrenceDetail depth left +
        stationaryOccurrenceDetail depth right := by
  unfold stationaryOccurrenceDetail
  simp
  module

@[simp]
theorem stationaryOccurrenceDetail_sub
    (depth : ℕ)
    (left right : StationaryOccurrenceCAPHilbert depth) :
    stationaryOccurrenceDetail depth (left - right) =
      stationaryOccurrenceDetail depth left -
        stationaryOccurrenceDetail depth right := by
  unfold stationaryOccurrenceDetail
  simp
  module

/-- One finite visible-plus-memory state. -/
structure StationaryScaleMemoryState (depth : ℕ) where
  visible : StationaryOccurrenceCAPHilbert depth
  memory : StationaryOccurrenceCAPHilbert depth

namespace StationaryScaleMemoryState

variable {depth : ℕ}

instance : Zero (StationaryScaleMemoryState depth) :=
  ⟨⟨0, 0⟩⟩

instance : Add (StationaryScaleMemoryState depth) :=
  ⟨fun left right =>
    ⟨left.visible + right.visible, left.memory + right.memory⟩⟩

instance : SMul ℝ (StationaryScaleMemoryState depth) :=
  ⟨fun scalar state =>
    ⟨scalar • state.visible, scalar • state.memory⟩⟩

@[ext]
theorem ext
    {left right : StationaryScaleMemoryState depth}
    (hvisible : left.visible = right.visible)
    (hmemory : left.memory = right.memory) :
    left = right := by
  cases left
  cases right
  simp_all

/-- Positive direct-sum energy of visible occurrence data and scale memory. -/
def energy
    (state : StationaryScaleMemoryState depth) : ℝ :=
  ‖state.visible‖ ^ 2 + ‖state.memory‖ ^ 2

end StationaryScaleMemoryState

/-- The fixed non-swap colligation built from the complementary occurrence
projections `Q` and `D`. -/
def stationaryScaleMemoryColligation
    (depth : ℕ)
    (state : StationaryScaleMemoryState depth) :
    StationaryScaleMemoryState depth where
  visible :=
    stationaryOccurrenceVisibleProjection depth state.visible +
      stationaryOccurrenceDetail depth state.memory
  memory :=
    stationaryOccurrenceDetail depth state.visible -
      stationaryOccurrenceVisibleProjection depth state.memory

/-- The visible output is the visible part of the input plus detail returned
from scale memory. -/
@[simp]
theorem stationaryScaleMemoryColligation_visible
    (depth : ℕ)
    (state : StationaryScaleMemoryState depth) :
    (stationaryScaleMemoryColligation depth state).visible =
      stationaryOccurrenceVisibleProjection depth state.visible +
        stationaryOccurrenceDetail depth state.memory :=
  rfl

/-- The memory output stores discarded visible detail and advances the old
memory with the opposite visible orientation. -/
@[simp]
theorem stationaryScaleMemoryColligation_memory
    (depth : ℕ)
    (state : StationaryScaleMemoryState depth) :
    (stationaryScaleMemoryColligation depth state).memory =
      stationaryOccurrenceDetail depth state.visible -
        stationaryOccurrenceVisibleProjection depth state.memory :=
  rfl

/-- The incidence-derived colligation is an involution. -/
theorem stationaryScaleMemoryColligation_involutive
    (depth : ℕ)
    (state : StationaryScaleMemoryState depth) :
    stationaryScaleMemoryColligation depth
        (stationaryScaleMemoryColligation depth state) =
      state := by
  apply StationaryScaleMemoryState.ext
  · simp [stationaryScaleMemoryColligation,
      map_add, map_sub]
    exact stationaryOccurrence_visible_add_detail depth state.visible
  · simp [stationaryScaleMemoryColligation,
      map_add, map_sub]
    simpa [add_comm] using
      stationaryOccurrence_visible_add_detail depth state.memory

/-- Exact positive losslessness of the authenticated scale-memory
colligation. -/
theorem stationaryScaleMemoryColligation_energy
    (depth : ℕ)
    (state : StationaryScaleMemoryState depth) :
    StationaryScaleMemoryState.energy
        (stationaryScaleMemoryColligation depth state) =
      StationaryScaleMemoryState.energy state := by
  have hvisMem :
      inner ℝ
          (stationaryOccurrenceVisibleProjection depth state.visible)
          (stationaryOccurrenceDetail depth state.memory) = 0 :=
    stationaryOccurrence_visible_orthogonal_detail_cross
      depth state.visible state.memory
  have hdetVis :
      inner ℝ
          (stationaryOccurrenceDetail depth state.visible)
          (-stationaryOccurrenceVisibleProjection depth state.memory) = 0 := by
    rw [inner_neg_right]
    simp [stationaryOccurrence_detail_orthogonal_visible_cross]
  have hfirst :
      ‖stationaryOccurrenceVisibleProjection depth state.visible +
          stationaryOccurrenceDetail depth state.memory‖ ^ 2 =
        ‖stationaryOccurrenceVisibleProjection depth state.visible‖ ^ 2 +
          ‖stationaryOccurrenceDetail depth state.memory‖ ^ 2 := by
    simpa only [pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (stationaryOccurrenceVisibleProjection depth state.visible)
        (stationaryOccurrenceDetail depth state.memory)
        hvisMem
  have hsecond :
      ‖stationaryOccurrenceDetail depth state.visible -
          stationaryOccurrenceVisibleProjection depth state.memory‖ ^ 2 =
        ‖stationaryOccurrenceDetail depth state.visible‖ ^ 2 +
          ‖stationaryOccurrenceVisibleProjection depth state.memory‖ ^ 2 := by
    change
      ‖stationaryOccurrenceDetail depth state.visible +
          (-stationaryOccurrenceVisibleProjection depth state.memory)‖ ^ 2 = _
    simpa only [pow_two, norm_neg] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (stationaryOccurrenceDetail depth state.visible)
        (-stationaryOccurrenceVisibleProjection depth state.memory)
        hdetVis
  rw [StationaryScaleMemoryState.energy,
    stationaryScaleMemoryColligation_visible,
    stationaryScaleMemoryColligation_memory,
    hfirst, hsecond]
  have hvis := stationaryOccurrence_energy depth state.visible
  have hmem := stationaryOccurrence_energy depth state.memory
  rw [StationaryScaleMemoryState.energy]
  nlinarith

/-- Injecting a complete occurrence state with empty memory produces its
visible and authenticated detail parts. -/
theorem stationaryScaleMemoryColligation_emptyMemory
    (depth : ℕ)
    (state : StationaryOccurrenceCAPHilbert depth) :
    stationaryScaleMemoryColligation depth ⟨state, 0⟩ =
      ⟨stationaryOccurrenceVisibleProjection depth state,
        stationaryOccurrenceDetail depth state⟩ := by
  apply StationaryScaleMemoryState.ext <;>
    simp [stationaryScaleMemoryColligation]

/-- Conversely, visible plus detail memory reconstructs the complete
occurrence state and empties the memory channel. -/
theorem stationaryScaleMemoryColligation_visibleDetail
    (depth : ℕ)
    (state : StationaryOccurrenceCAPHilbert depth) :
    stationaryScaleMemoryColligation depth
        ⟨stationaryOccurrenceVisibleProjection depth state,
          stationaryOccurrenceDetail depth state⟩ =
      ⟨state, 0⟩ := by
  rw [← stationaryScaleMemoryColligation_emptyMemory]
  exact stationaryScaleMemoryColligation_involutive depth ⟨state, 0⟩

end

end NativeEulerCAPScaleMemoryColligation
end AnalyticEEP
end HatHull
end EEPRH
