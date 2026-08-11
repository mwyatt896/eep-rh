import EEPRH.AnalyticEEP.NativeFaithfulHatCylinderSynthesis
import EEPRH.AnalyticEEP.NativeEulerMellinScaleMemoryColligation

/-!
# Visible/detail scale memory in faithful Hat-cylinder coordinates

The faithful cylinder synthesis is an exact change of coordinates.  This file
conjugates the authenticated CAP coarsening, visible projection, detail
projection, and lossless scale-memory colligation through that change of
coordinates.  Hence every operation retains the complete legal Hat address.

Nothing is read through the old one-dimensional phase observable.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeFaithfulHatCylinderProjections

open NativeFaithfulHatCylinderSynthesis
open NativeEulerMellinCellwiseEmbedding
open NativeEulerCAPSourceOccurrenceBlock
open NativeEulerMellinScaleMemoryColligation

noncomputable section

/-- Weighted conditional expectation from child cylinders to parent
cylinders, expressed intrinsically by conjugating authenticated CAP
coarsening through the faithful coordinate chart. -/
def hatCylinderCoarsen
    (depth : ℕ)
    (density : HatCylinderDensity depth.succ) :
    HatCylinderDensity depth :=
  hatCylinderSynthesis depth
    (mellinOccurrenceP depth
      (hatCylinderAnalysis depth.succ density))

/-- The child-cylinder component visible from its parent scale. -/
def hatCylinderVisible
    (depth : ℕ)
    (density : HatCylinderDensity depth.succ) :
    HatCylinderDensity depth.succ :=
  hatCylinderSynthesis depth.succ
    (mellinOccurrenceVisible depth
      (hatCylinderAnalysis depth.succ density))

/-- The orthogonal child detail invisible from the parent scale. -/
def hatCylinderDetail
    (depth : ℕ)
    (density : HatCylinderDensity depth.succ) :
    HatCylinderDensity depth.succ :=
  hatCylinderSynthesis depth.succ
    (mellinOccurrenceDetail depth
      (hatCylinderAnalysis depth.succ density))

/-- Coarsening commutes exactly with the faithful synthesis. -/
theorem hatCylinderSynthesis_coarsen
    (depth : ℕ)
    (state : MellinCAPHilbert depth.succ) :
    hatCylinderSynthesis depth
        (mellinOccurrenceP depth state) =
      hatCylinderCoarsen depth
        (hatCylinderSynthesis depth.succ state) := by
  simp [hatCylinderCoarsen]

/-- The visible CAP projection commutes exactly with faithful synthesis. -/
theorem hatCylinderSynthesis_visible
    (depth : ℕ)
    (state : MellinCAPHilbert depth.succ) :
    hatCylinderSynthesis depth.succ
        (mellinOccurrenceVisible depth state) =
      hatCylinderVisible depth
        (hatCylinderSynthesis depth.succ state) := by
  simp [hatCylinderVisible]

/-- The CAP detail projection commutes exactly with faithful synthesis. -/
theorem hatCylinderSynthesis_detail
    (depth : ℕ)
    (state : MellinCAPHilbert depth.succ) :
    hatCylinderSynthesis depth.succ
        (mellinOccurrenceDetail depth state) =
      hatCylinderDetail depth
        (hatCylinderSynthesis depth.succ state) := by
  simp [hatCylinderDetail]

/-- The faithful density splits into its parent-visible and detail parts. -/
theorem hatCylinder_visible_add_detail
    (depth : ℕ)
    (density : HatCylinderDensity depth.succ) :
    hatCylinderVisible depth density +
        hatCylinderDetail depth density = density := by
  unfold hatCylinderVisible hatCylinderDetail
  rw [← hatCylinderSynthesis_add,
    mellinOccurrence_visible_add_detail,
    hatCylinderSynthesis_analysis]

/-- Two-port scale-memory state in faithful cylinder coordinates. -/
structure HatCylinderScaleMemoryState (depth : ℕ) where
  visible : HatCylinderDensity depth.succ
  memory : HatCylinderDensity depth.succ

namespace HatCylinderScaleMemoryState

variable {depth : ℕ}

@[ext]
theorem ext
    {left right : HatCylinderScaleMemoryState depth}
    (hvisible : left.visible = right.visible)
    (hmemory : left.memory = right.memory) :
    left = right := by
  cases left
  cases right
  simp_all

/-- Intrinsic weighted cylinder energy of the two ports. -/
def energy (state : HatCylinderScaleMemoryState depth) : ℝ :=
  hatCylinderEnergy depth.succ state.visible +
    hatCylinderEnergy depth.succ state.memory

end HatCylinderScaleMemoryState

/-- Analyze both faithful cylinder ports back into PF amplitude coordinates. -/
def analyzeHatCylinderScaleMemory
    (depth : ℕ)
    (state : HatCylinderScaleMemoryState depth) :
    MellinScaleMemoryState depth :=
  ⟨hatCylinderAnalysis depth.succ state.visible,
    hatCylinderAnalysis depth.succ state.memory⟩

/-- Synthesize both PF amplitude ports as faithful cylinder functions. -/
def synthesizeHatCylinderScaleMemory
    (depth : ℕ)
    (state : MellinScaleMemoryState depth) :
    HatCylinderScaleMemoryState depth :=
  ⟨hatCylinderSynthesis depth.succ state.visible,
    hatCylinderSynthesis depth.succ state.memory⟩

@[simp]
theorem analyze_synthesizeHatCylinderScaleMemory
    (depth : ℕ)
    (state : MellinScaleMemoryState depth) :
    analyzeHatCylinderScaleMemory depth
        (synthesizeHatCylinderScaleMemory depth state) = state := by
  ext <;> simp [analyzeHatCylinderScaleMemory,
    synthesizeHatCylinderScaleMemory]

@[simp]
theorem synthesize_analyzeHatCylinderScaleMemory
    (depth : ℕ)
    (state : HatCylinderScaleMemoryState depth) :
    synthesizeHatCylinderScaleMemory depth
        (analyzeHatCylinderScaleMemory depth state) = state := by
  ext <;> simp [analyzeHatCylinderScaleMemory,
    synthesizeHatCylinderScaleMemory]

/-- The authenticated lossless colligation in faithful cylinder coordinates. -/
def hatCylinderScaleMemoryColligation
    (depth : ℕ)
    (state : HatCylinderScaleMemoryState depth) :
    HatCylinderScaleMemoryState depth :=
  synthesizeHatCylinderScaleMemory depth
    (mellinScaleMemoryColligation depth
      (analyzeHatCylinderScaleMemory depth state))

/-- The faithful colligation is involutive. -/
theorem hatCylinderScaleMemoryColligation_involutive
    (depth : ℕ)
    (state : HatCylinderScaleMemoryState depth) :
    hatCylinderScaleMemoryColligation depth
        (hatCylinderScaleMemoryColligation depth state) = state := by
  unfold hatCylinderScaleMemoryColligation
  rw [analyze_synthesizeHatCylinderScaleMemory,
    mellinScaleMemoryColligation_involutive,
    synthesize_analyzeHatCylinderScaleMemory]

/-- Synthesis intertwines the old PF-amplitude colligation and the faithful
Hat-cylinder colligation exactly. -/
theorem synthesizeHatCylinderScaleMemory_colligation
    (depth : ℕ)
    (state : MellinScaleMemoryState depth) :
    synthesizeHatCylinderScaleMemory depth
        (mellinScaleMemoryColligation depth state) =
      hatCylinderScaleMemoryColligation depth
        (synthesizeHatCylinderScaleMemory depth state) := by
  simp [hatCylinderScaleMemoryColligation]

/-- Two-port synthesis identifies intrinsic weighted cylinder energy with the
ordinary PF-amplitude Hilbert energy. -/
theorem synthesizeHatCylinderScaleMemory_energy
    (depth : ℕ)
    (state : MellinScaleMemoryState depth) :
    HatCylinderScaleMemoryState.energy
        (synthesizeHatCylinderScaleMemory depth state) =
      MellinScaleMemoryState.energy state := by
  simp [HatCylinderScaleMemoryState.energy,
    MellinScaleMemoryState.energy,
    synthesizeHatCylinderScaleMemory,
    hatCylinderEnergy_synthesis]

/-- The faithful colligation preserves the intrinsic weighted cylinder
energy. -/
theorem hatCylinderScaleMemoryColligation_energy
    (depth : ℕ)
    (state : HatCylinderScaleMemoryState depth) :
    HatCylinderScaleMemoryState.energy
        (hatCylinderScaleMemoryColligation depth state) =
      HatCylinderScaleMemoryState.energy state := by
  calc
    HatCylinderScaleMemoryState.energy
        (hatCylinderScaleMemoryColligation depth state) =
      HatCylinderScaleMemoryState.energy
        (synthesizeHatCylinderScaleMemory depth
          (mellinScaleMemoryColligation depth
            (analyzeHatCylinderScaleMemory depth state))) := rfl
    _ = MellinScaleMemoryState.energy
        (mellinScaleMemoryColligation depth
          (analyzeHatCylinderScaleMemory depth state)) :=
      synthesizeHatCylinderScaleMemory_energy depth _
    _ = MellinScaleMemoryState.energy
        (analyzeHatCylinderScaleMemory depth state) :=
      mellinScaleMemoryColligation_energy depth _
    _ = HatCylinderScaleMemoryState.energy
        (synthesizeHatCylinderScaleMemory depth
          (analyzeHatCylinderScaleMemory depth state)) :=
      (synthesizeHatCylinderScaleMemory_energy depth _).symm
    _ = HatCylinderScaleMemoryState.energy state := by
      rw [synthesize_analyzeHatCylinderScaleMemory]

end

end NativeFaithfulHatCylinderProjections
end AnalyticEEP
end HatHull
end EEPRH
