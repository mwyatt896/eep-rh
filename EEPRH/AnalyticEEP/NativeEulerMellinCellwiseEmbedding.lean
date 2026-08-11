import EEPRH.AnalyticEEP.AnalyticDirectLimit
import EEPRH.AnalyticEEP.NativeXiMellinSelectionBoundary

/-!
# Cellwise isometric embedding of the Mellin/Hat carrier

This file forms the genuine Hilbert carrier whose coordinates are legal Hat
hierarchy patches and whose coefficient at every patch is the already
constructed two-channel spectral Hat Hilbert space.  Perron--Frobenius
refinement acts only on the legal patch address and is an exact isometry for
every coefficient Hilbert space.

Starting from a single authenticated legal root patch and iterating this
refinement gives `Jₙ`, an isometric embedding of the Mellin/Hat carrier into
the full cellwise CAP hierarchy.  The construction uses no spectral
parameter, zero condition, passivity premise, or pulled-back norm.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerMellinCellwiseEmbedding

open scoped RealInnerProductSpace
open NativeSpectralHatCoupling

noncomputable section

local instance legalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-- Legal Hat cylinders carrying a complete Mellin/Hat state at each cell. -/
abbrev MellinCAPHilbert (depth : ℕ) :=
  PiLp 2
    (fun _ : hierarchySystem.LegalPatch depth.succ =>
      SpectralHatHilbert)

/-- One primitive PF-normalized legal refinement on the cellwise carrier. -/
def mellinCAPPureRefine
    (depth : ℕ) :
    MellinCAPHilbert depth →ₗ[ℝ]
      MellinCAPHilbert depth.succ where
  toFun state :=
    WithLp.toLp 2 fun next =>
      Real.sqrt
          (slotProbability
            (terminalParent
              (legalPatchSuccEquiv depth next).1.1)
            (legalPatchSuccEquiv depth next).2) •
        state (legalPatchSuccEquiv depth next).1
  map_add' left right := by
    apply PiLp.ext
    intro next
    let parent := (legalPatchSuccEquiv depth next).1
    let coefficient : ℝ :=
      Real.sqrt
        (slotProbability
          (terminalParent parent.1)
          (legalPatchSuccEquiv depth next).2)
    change
      coefficient •
          ((left parent : SpectralHatHilbert) + right parent) =
        coefficient • left parent + coefficient • right parent
    exact smul_add coefficient (left parent) (right parent)
  map_smul' scalar state := by
    apply PiLp.ext
    intro next
    let parent := (legalPatchSuccEquiv depth next).1
    let coefficient : ℝ :=
      Real.sqrt
        (slotProbability
          (terminalParent parent.1)
          (legalPatchSuccEquiv depth next).2)
    change
      coefficient •
          (scalar • (state parent : SpectralHatHilbert)) =
        scalar • (coefficient • state parent)
    exact smul_comm coefficient scalar (state parent)

@[simp]
theorem mellinCAPPureRefine_apply
    (depth : ℕ)
    (state : MellinCAPHilbert depth)
    (next : hierarchySystem.LegalPatch depth.succ.succ) :
    mellinCAPPureRefine depth state next =
      Real.sqrt
          (slotProbability
            (terminalParent
              (legalPatchSuccEquiv depth next).1.1)
            (legalPatchSuccEquiv depth next).2) •
        state (legalPatchSuccEquiv depth next).1 :=
  rfl

set_option maxHeartbeats 1000000 in
/-- The primitive cellwise PF refinement preserves the Hilbert norm. -/
theorem norm_mellinCAPPureRefine
    (depth : ℕ)
    (state : MellinCAPHilbert depth) :
    ‖mellinCAPPureRefine depth state‖ = ‖state‖ := by
  have hsquare :
      ‖mellinCAPPureRefine depth state‖ ^ 2 =
        ‖state‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    calc
      (∑ next : hierarchySystem.LegalPatch depth.succ.succ,
          ‖mellinCAPPureRefine depth state next‖ ^ 2) =
        ∑ address : OneStepAddress depth,
          ‖Real.sqrt
                (slotProbability
                  (terminalParent address.1.1) address.2) •
              state address.1‖ ^ 2 := by
        simpa only [mellinCAPPureRefine_apply] using
          (legalPatchSuccEquiv depth).sum_comp
            (fun address : OneStepAddress depth =>
              ‖Real.sqrt
                    (slotProbability
                      (terminalParent address.1.1) address.2) •
                  state address.1‖ ^ 2)
      _ =
        ∑ parent : hierarchySystem.LegalPatch depth.succ,
          ∑ slot : ChildSlot (terminalParent parent.1),
            ‖Real.sqrt
                  (slotProbability
                    (terminalParent parent.1) slot) •
                state parent‖ ^ 2 := by
          rw [Fintype.sum_sigma]
      _ =
        ∑ parent : hierarchySystem.LegalPatch depth.succ,
          ‖state parent‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro parent _
        calc
          (∑ slot : ChildSlot (terminalParent parent.1),
              ‖Real.sqrt
                    (slotProbability
                      (terminalParent parent.1) slot) •
                  state parent‖ ^ 2) =
            ∑ slot : ChildSlot (terminalParent parent.1),
              slotProbability
                  (terminalParent parent.1) slot *
                ‖state parent‖ ^ 2 := by
              apply Finset.sum_congr rfl
              intro slot _
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (Real.sqrt_nonneg _),
                mul_pow]
              rw [Real.sq_sqrt
                (slotProbability_pos _ _).le]
          _ =
            (∑ slot : ChildSlot (terminalParent parent.1),
                slotProbability
                  (terminalParent parent.1) slot) *
              ‖state parent‖ ^ 2 := by
                rw [Finset.sum_mul]
          _ = ‖state parent‖ ^ 2 := by
            rw [sum_slotProbability, one_mul]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · nlinarith [norm_nonneg (mellinCAPPureRefine depth state),
      norm_nonneg state]

/-- Cellwise PF refinement bundled as a real-linear isometry. -/
def mellinCAPPureRefineIsometry
    (depth : ℕ) :
    MellinCAPHilbert depth →ₗᵢ[ℝ]
      MellinCAPHilbert depth.succ :=
  LinearIsometry.mk
    (mellinCAPPureRefine depth)
    (norm_mellinCAPPureRefine depth)

/-- The authenticated stationary root patch carrying the initial mode. -/
def mellinCAPRootPatch : hierarchySystem.LegalPatch 1 :=
  ⟨stationaryHPrefix 1, stationaryHPrefix_legal 1⟩

/-- Put one Mellin/Hat state on the authenticated root cell. -/
def mellinCAPRootEmbeddingLinear :
    SpectralHatHilbert →ₗ[ℝ] MellinCAPHilbert 0 where
  toFun state := PiLp.single 2 mellinCAPRootPatch state
  map_add' left right := by
    apply PiLp.ext
    intro patch
    by_cases hpatch : patch = mellinCAPRootPatch
    · subst patch
      simp
    · simp [hpatch]
  map_smul' scalar state := by
    apply PiLp.ext
    intro patch
    by_cases hpatch : patch = mellinCAPRootPatch
    · subst patch
      simp
    · simp [hpatch]

/-- The root-cell insertion is an exact Hilbert isometry. -/
def mellinCAPRootEmbedding :
    SpectralHatHilbert →ₗᵢ[ℝ] MellinCAPHilbert 0 :=
  LinearIsometry.mk mellinCAPRootEmbeddingLinear
    (fun state => by
      simpa [mellinCAPRootEmbeddingLinear] using
        (PiLp.norm_single 2 mellinCAPRootPatch state))

/--
`Jₙ`: iterate only primitive legal PF refinements from the authenticated root.
-/
def mellinCAPJ :
    (depth : ℕ) →
      SpectralHatHilbert →ₗᵢ[ℝ] MellinCAPHilbert depth
  | 0 => mellinCAPRootEmbedding
  | depth + 1 =>
      (mellinCAPPureRefineIsometry depth).comp
        (mellinCAPJ depth)

/-- Every cellwise Euler--Mellin embedding is isometric. -/
theorem norm_mellinCAPJ
    (depth : ℕ)
    (state : SpectralHatHilbert) :
    ‖mellinCAPJ depth state‖ = ‖state‖ :=
  (mellinCAPJ depth).norm_map state

/-- The cellwise embeddings commute exactly with one legal PF refinement. -/
theorem mellinCAPPureRefine_J
    (depth : ℕ)
    (state : SpectralHatHilbert) :
    mellinCAPPureRefineIsometry depth
        (mellinCAPJ depth state) =
      mellinCAPJ depth.succ state :=
  rfl

end

end NativeEulerMellinCellwiseEmbedding
end AnalyticEEP
end HatHull
end EEPRH
