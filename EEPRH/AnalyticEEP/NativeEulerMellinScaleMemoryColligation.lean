import EEPRH.AnalyticEEP.NativeEulerCAPRoleSeparatedOccurrenceCandidate
import EEPRH.AnalyticEEP.NativeEulerMellinFiniteHatModeFactorization

/-!
# The Euler--Mellin current in the authenticated scale-memory colligation

This file lifts the stationary Hat scale-memory construction to the actual
Mellin/Hat occurrence carrier.  At every depth, `Q = W W*` is the visible
legal-refinement projection and `D = I - Q` is the occurrence detail erased
by coarsening.  They define the fixed colligation

`U (x,y) = (Q x + D y, D x - Q y)`.

The canonical role-separated Euler source is then placed in this colligation.
Its memory output is proved to be exactly the already authenticated ten-slot
source detail, while its visible output coarsens to the parameter-weighted
Mellin transfer.  No zero or critical-line premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerMellinScaleMemoryColligation

open scoped RealInnerProductSpace Topology
open NativeEulerCAPSourceOccurrenceBlock
open NativeEulerCAPPrimitiveSourceOccurrenceCandidate
open NativeEulerCAPRoleSeparatedOccurrenceCandidate
open NativeEulerMellinCellwiseEmbedding
open NativeEulerMellinFiniteHatModeFactorization
open NativeCriticalStripDependency
open NativeSpectralHatCoupling
open NativeXiMellinEnergy
open NativeXiMellinSelectionBoundary

noncomputable section

/-! ## Complementary Mellin occurrence projections -/

/-- Visible and detail occurrence projections are orthogonal across arbitrary
states, not only on the diagonal. -/
theorem mellinOccurrence_visible_orthogonal_detail_cross
    (depth : ℕ)
    (left right : MellinCAPHilbert depth.succ) :
    inner ℝ (mellinOccurrenceVisible depth left)
        (mellinOccurrenceDetail depth right) = 0 := by
  unfold mellinOccurrenceVisible mellinOccurrenceDetail
  rw [ContinuousLinearMap.comp_apply, inner_sub_right]
  have hadjoint :
      inner ℝ
          ((mellinCAPPureRefineIsometry depth).toContinuousLinearMap
            (mellinOccurrenceP depth left)) right =
        inner ℝ (mellinOccurrenceP depth left)
          (mellinOccurrenceP depth right) := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hadjoint]
  have hisometry :=
    (mellinCAPPureRefineIsometry depth).inner_map_map
      (mellinOccurrenceP depth left)
      (mellinOccurrenceP depth right)
  change
    inner ℝ (mellinOccurrenceP depth left)
          (mellinOccurrenceP depth right) -
        inner ℝ
          (mellinCAPPureRefineIsometry depth
            (mellinOccurrenceP depth left))
          (mellinCAPPureRefineIsometry depth
            (mellinOccurrenceP depth right)) = 0
  rw [hisometry]
  exact sub_self _

theorem mellinOccurrence_detail_orthogonal_visible_cross
    (depth : ℕ)
    (left right : MellinCAPHilbert depth.succ) :
    inner ℝ (mellinOccurrenceDetail depth left)
        (mellinOccurrenceVisible depth right) = 0 := by
  rw [real_inner_comm]
  exact mellinOccurrence_visible_orthogonal_detail_cross depth right left

@[simp]
theorem mellinOccurrenceVisible_idempotent
    (depth : ℕ) (state : MellinCAPHilbert depth.succ) :
    mellinOccurrenceVisible depth
        (mellinOccurrenceVisible depth state) =
      mellinOccurrenceVisible depth state := by
  unfold mellinOccurrenceVisible
  simp only [ContinuousLinearMap.comp_apply]
  change
    mellinCAPPureRefineIsometry depth
        (mellinOccurrenceP depth
          (mellinCAPPureRefineIsometry depth
            (mellinOccurrenceP depth state))) =
      mellinCAPPureRefineIsometry depth
        (mellinOccurrenceP depth state)
  rw [mellinOccurrenceP_W]

@[simp]
theorem mellinOccurrenceVisible_detail
    (depth : ℕ) (state : MellinCAPHilbert depth.succ) :
    mellinOccurrenceVisible depth
        (mellinOccurrenceDetail depth state) = 0 := by
  unfold mellinOccurrenceVisible
  rw [ContinuousLinearMap.comp_apply, mellinOccurrenceP_detail]
  simp

@[simp]
theorem mellinOccurrenceDetail_visible
    (depth : ℕ) (state : MellinCAPHilbert depth.succ) :
    mellinOccurrenceDetail depth
        (mellinOccurrenceVisible depth state) = 0 := by
  unfold mellinOccurrenceDetail
  rw [mellinOccurrenceVisible_idempotent]
  exact sub_self _

@[simp]
theorem mellinOccurrenceDetail_idempotent
    (depth : ℕ) (state : MellinCAPHilbert depth.succ) :
    mellinOccurrenceDetail depth
        (mellinOccurrenceDetail depth state) =
      mellinOccurrenceDetail depth state := by
  change
    mellinOccurrenceDetail depth state -
        mellinOccurrenceVisible depth
          (mellinOccurrenceDetail depth state) =
      mellinOccurrenceDetail depth state
  rw [mellinOccurrenceVisible_detail]
  simp

@[simp]
theorem mellinOccurrenceDetail_zero (depth : ℕ) :
    mellinOccurrenceDetail depth 0 = 0 := by
  unfold mellinOccurrenceDetail
  simp

@[simp]
theorem mellinOccurrenceDetail_add
    (depth : ℕ)
    (left right : MellinCAPHilbert depth.succ) :
    mellinOccurrenceDetail depth (left + right) =
      mellinOccurrenceDetail depth left +
        mellinOccurrenceDetail depth right := by
  unfold mellinOccurrenceDetail
  simp
  module

@[simp]
theorem mellinOccurrenceDetail_sub
    (depth : ℕ)
    (left right : MellinCAPHilbert depth.succ) :
    mellinOccurrenceDetail depth (left - right) =
      mellinOccurrenceDetail depth left -
        mellinOccurrenceDetail depth right := by
  unfold mellinOccurrenceDetail
  simp
  module

/-! ## The fixed positive colligation -/

structure MellinScaleMemoryState (depth : ℕ) where
  visible : MellinCAPHilbert depth.succ
  memory : MellinCAPHilbert depth.succ

namespace MellinScaleMemoryState

variable {depth : ℕ}

instance : Zero (MellinScaleMemoryState depth) := ⟨⟨0, 0⟩⟩

@[ext]
theorem ext
    {left right : MellinScaleMemoryState depth}
    (hvisible : left.visible = right.visible)
    (hmemory : left.memory = right.memory) :
    left = right := by
  cases left
  cases right
  simp_all

def energy (state : MellinScaleMemoryState depth) : ℝ :=
  ‖state.visible‖ ^ 2 + ‖state.memory‖ ^ 2

end MellinScaleMemoryState

/-- The parameter-independent occurrence-detail colligation. -/
def mellinScaleMemoryColligation
    (depth : ℕ) (state : MellinScaleMemoryState depth) :
    MellinScaleMemoryState depth where
  visible :=
    mellinOccurrenceVisible depth state.visible +
      mellinOccurrenceDetail depth state.memory
  memory :=
    mellinOccurrenceDetail depth state.visible -
      mellinOccurrenceVisible depth state.memory

@[simp]
theorem mellinScaleMemoryColligation_visible
    (depth : ℕ) (state : MellinScaleMemoryState depth) :
    (mellinScaleMemoryColligation depth state).visible =
      mellinOccurrenceVisible depth state.visible +
        mellinOccurrenceDetail depth state.memory := rfl

@[simp]
theorem mellinScaleMemoryColligation_memory
    (depth : ℕ) (state : MellinScaleMemoryState depth) :
    (mellinScaleMemoryColligation depth state).memory =
      mellinOccurrenceDetail depth state.visible -
        mellinOccurrenceVisible depth state.memory := rfl

theorem mellinScaleMemoryColligation_involutive
    (depth : ℕ) (state : MellinScaleMemoryState depth) :
    mellinScaleMemoryColligation depth
        (mellinScaleMemoryColligation depth state) = state := by
  apply MellinScaleMemoryState.ext
  · simp [mellinScaleMemoryColligation, map_add, map_sub]
    exact mellinOccurrence_visible_add_detail depth state.visible
  · simp [mellinScaleMemoryColligation, map_add, map_sub]
    simpa [add_comm] using
      mellinOccurrence_visible_add_detail depth state.memory

theorem mellinScaleMemoryColligation_energy
    (depth : ℕ) (state : MellinScaleMemoryState depth) :
    MellinScaleMemoryState.energy
        (mellinScaleMemoryColligation depth state) =
      MellinScaleMemoryState.energy state := by
  have hvisMem :
      inner ℝ (mellinOccurrenceVisible depth state.visible)
        (mellinOccurrenceDetail depth state.memory) = 0 :=
    mellinOccurrence_visible_orthogonal_detail_cross
      depth state.visible state.memory
  have hdetVis :
      inner ℝ (mellinOccurrenceDetail depth state.visible)
        (-mellinOccurrenceVisible depth state.memory) = 0 := by
    rw [inner_neg_right]
    simp [mellinOccurrence_detail_orthogonal_visible_cross]
  have hfirst :
      ‖mellinOccurrenceVisible depth state.visible +
          mellinOccurrenceDetail depth state.memory‖ ^ 2 =
        ‖mellinOccurrenceVisible depth state.visible‖ ^ 2 +
          ‖mellinOccurrenceDetail depth state.memory‖ ^ 2 := by
    simpa only [pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (mellinOccurrenceVisible depth state.visible)
        (mellinOccurrenceDetail depth state.memory) hvisMem
  have hsecond :
      ‖mellinOccurrenceDetail depth state.visible -
          mellinOccurrenceVisible depth state.memory‖ ^ 2 =
        ‖mellinOccurrenceDetail depth state.visible‖ ^ 2 +
          ‖mellinOccurrenceVisible depth state.memory‖ ^ 2 := by
    change
      ‖mellinOccurrenceDetail depth state.visible +
          (-mellinOccurrenceVisible depth state.memory)‖ ^ 2 = _
    simpa only [pow_two, norm_neg] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (mellinOccurrenceDetail depth state.visible)
        (-mellinOccurrenceVisible depth state.memory) hdetVis
  rw [MellinScaleMemoryState.energy,
    mellinScaleMemoryColligation_visible,
    mellinScaleMemoryColligation_memory,
    hfirst, hsecond]
  have hvis := mellinOccurrence_energy depth state.visible
  have hmem := mellinOccurrence_energy depth state.memory
  rw [MellinScaleMemoryState.energy]
  nlinarith

theorem mellinScaleMemoryColligation_emptyMemory
    (depth : ℕ) (state : MellinCAPHilbert depth.succ) :
    mellinScaleMemoryColligation depth ⟨state, 0⟩ =
      ⟨mellinOccurrenceVisible depth state,
        mellinOccurrenceDetail depth state⟩ := by
  apply MellinScaleMemoryState.ext <;>
    simp [mellinScaleMemoryColligation]

theorem mellinScaleMemoryColligation_visibleDetail
    (depth : ℕ) (state : MellinCAPHilbert depth.succ) :
    mellinScaleMemoryColligation depth
        ⟨mellinOccurrenceVisible depth state,
          mellinOccurrenceDetail depth state⟩ =
      ⟨state, 0⟩ := by
  rw [← mellinScaleMemoryColligation_emptyMemory]
  exact mellinScaleMemoryColligation_involutive depth ⟨state, 0⟩

/-! ## Canonical Euler occurrence state and its memory -/

/-- The canonical role-separated Euler occurrence state with empty incoming
scale memory. -/
def canonicalEulerScaleMemoryInput
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) : MellinScaleMemoryState 0 :=
  ⟨roleSeparatedEulerOccurrenceCandidate cutoff point state, 0⟩

/-- The incidence colligation applied to the canonical Euler occurrence. -/
def canonicalEulerScaleMemoryOutput
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) : MellinScaleMemoryState 0 :=
  mellinScaleMemoryColligation 0
    (canonicalEulerScaleMemoryInput cutoff point state)

/-- The canonical output's memory is exactly the authenticated ten-role
source detail. -/
theorem canonicalEulerScaleMemoryOutput_memory
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    (canonicalEulerScaleMemoryOutput cutoff point state).memory =
      roleSeparatedEulerSourceDetail cutoff point := by
  rw [canonicalEulerScaleMemoryOutput,
    canonicalEulerScaleMemoryInput,
    mellinScaleMemoryColligation_emptyMemory]
  exact roleSeparatedEulerOccurrenceCandidate_detail cutoff point state

/-- The canonical visible output coarsens to the weighted Mellin transfer. -/
theorem canonicalEulerScaleMemoryOutput_visible_coarsening
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    mellinOccurrenceP 0
        (canonicalEulerScaleMemoryOutput cutoff point state).visible =
      mellinCAPJ 0 (spectralForwardHierarchyTransfer point state) := by
  rw [canonicalEulerScaleMemoryOutput,
    canonicalEulerScaleMemoryInput,
    mellinScaleMemoryColligation_emptyMemory]
  change
    mellinOccurrenceP 0
        ((mellinCAPPureRefineIsometry 0).toContinuousLinearMap
          (mellinOccurrenceP 0
            (roleSeparatedEulerOccurrenceCandidate cutoff point state))) = _
  have hprojection :
      mellinOccurrenceP 0
          ((mellinCAPPureRefineIsometry 0).toContinuousLinearMap
            (mellinOccurrenceP 0
              (roleSeparatedEulerOccurrenceCandidate cutoff point state))) =
        mellinOccurrenceP 0
          (roleSeparatedEulerOccurrenceCandidate cutoff point state) := by
    change
      mellinOccurrenceP 0
          (mellinCAPPureRefineIsometry 0
            (mellinOccurrenceP 0
              (roleSeparatedEulerOccurrenceCandidate cutoff point state))) = _
    exact mellinOccurrenceP_W 0 _
  rw [hprojection]
  exact roleSeparatedEulerOccurrenceCandidate_coarsening
    cutoff point state

/-- The full canonical Euler occurrence energy is exactly redistributed
between the visible transfer and authenticated scale memory. -/
theorem canonicalEulerScaleMemoryOutput_energy
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    MellinScaleMemoryState.energy
        (canonicalEulerScaleMemoryOutput cutoff point state) =
      ‖roleSeparatedEulerOccurrenceCandidate cutoff point state‖ ^ 2 := by
  rw [canonicalEulerScaleMemoryOutput]
  have h := mellinScaleMemoryColligation_energy 0
    (canonicalEulerScaleMemoryInput cutoff point state)
  rw [h]
  simp [canonicalEulerScaleMemoryInput, MellinScaleMemoryState.energy]

/-- Fully expanded canonical positive ledger: weighted Mellin transport and
authenticated role detail are the two orthogonal outputs. -/
theorem canonicalEulerScaleMemoryOutput_energy_explicit
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    MellinScaleMemoryState.energy
        (canonicalEulerScaleMemoryOutput cutoff point state) =
      ‖spectralForwardHierarchyTransfer point state‖ ^ 2 +
        ‖roleSeparatedEulerSourceDetail cutoff point‖ ^ 2 := by
  rw [canonicalEulerScaleMemoryOutput_energy,
    roleSeparatedEulerOccurrenceCandidate_energy]

end

end NativeEulerMellinScaleMemoryColligation
end AnalyticEEP
end HatHull
end EEPRH
