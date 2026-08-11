import EEPRH.AnalyticEEP.NativeHatCylinderMeasure

/-!
# Faithful synthesis on finite Hat cylinders

The existing PF refinement stores a vector at every legal hierarchy cylinder
with the square root of the cylinder probability built into its coefficient.
This file removes precisely that density factor, without forgetting the
cylinder address.  The result is a genuine function on legal Hat cylinders.

The synthesis has an explicit inverse, preserves the naturally weighted
energy, and commutes pointwise with legal refinement.  It therefore repairs
the information loss proved for the old phase-only synthesis.  No spectral
parameter, Xi value, zero condition, or admission predicate occurs here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeFaithfulHatCylinderSynthesis

open scoped RealInnerProductSpace
open NativeSpectralHatCoupling
open NativeEulerMellinCellwiseEmbedding
open NativeHatCylinderMeasure

noncomputable section

/-- A finite cylinder function retaining the full legal Hat address. -/
abbrev HatCylinderDensity (depth : ℕ) :=
  hierarchySystem.LegalPatch depth.succ → SpectralHatHilbert

/-- Remove the PF square-root density from every legal cylinder coefficient. -/
def hatCylinderSynthesis
    (depth : ℕ)
    (state : MellinCAPHilbert depth) :
    HatCylinderDensity depth :=
  fun patch =>
    (Real.sqrt (hatCylinderWeight depth patch))⁻¹ • state patch

/-- Restore the PF square-root density. -/
def hatCylinderAnalysis
    (depth : ℕ)
    (density : HatCylinderDensity depth) :
    MellinCAPHilbert depth :=
  WithLp.toLp 2 fun patch =>
    Real.sqrt (hatCylinderWeight depth patch) • density patch

@[simp]
theorem hatCylinderSynthesis_add
    (depth : ℕ)
    (left right : MellinCAPHilbert depth) :
    hatCylinderSynthesis depth (left + right) =
      hatCylinderSynthesis depth left +
        hatCylinderSynthesis depth right := by
  funext patch
  simp [hatCylinderSynthesis, smul_add]

@[simp]
theorem hatCylinderSynthesis_sub
    (depth : ℕ)
    (left right : MellinCAPHilbert depth) :
    hatCylinderSynthesis depth (left - right) =
      hatCylinderSynthesis depth left -
        hatCylinderSynthesis depth right := by
  funext patch
  simp [hatCylinderSynthesis, smul_sub]

@[simp]
theorem hatCylinderAnalysis_synthesis
    (depth : ℕ)
    (state : MellinCAPHilbert depth) :
    hatCylinderAnalysis depth (hatCylinderSynthesis depth state) = state := by
  apply PiLp.ext
  intro patch
  simp only [hatCylinderAnalysis, hatCylinderSynthesis,
    WithLp.ofLp_toLp]
  rw [smul_smul]
  field_simp [sqrt_hatCylinderWeight_ne_zero depth patch]
  simp

@[simp]
theorem hatCylinderSynthesis_analysis
    (depth : ℕ)
    (density : HatCylinderDensity depth) :
    hatCylinderSynthesis depth (hatCylinderAnalysis depth density) =
      density := by
  funext patch
  change
    (Real.sqrt (hatCylinderWeight depth patch))⁻¹ •
        (Real.sqrt (hatCylinderWeight depth patch) • density patch) =
      density patch
  rw [smul_smul]
  field_simp [sqrt_hatCylinderWeight_ne_zero depth patch]
  simp

/-- The faithful synthesis is injective because analysis is an explicit left
inverse. -/
theorem hatCylinderSynthesis_injective
    (depth : ℕ) :
    Function.Injective (hatCylinderSynthesis depth) := by
  intro left right h
  have := congrArg (hatCylinderAnalysis depth) h
  simpa using this

/-- The intrinsic finite-cylinder energy.  The PF cylinder measure belongs in
the norm rather than being discarded by a scalar phase readout. -/
def hatCylinderEnergy
    (depth : ℕ)
    (density : HatCylinderDensity depth) : ℝ :=
  ∑ patch : hierarchySystem.LegalPatch depth.succ,
    hatCylinderWeight depth patch * ‖density patch‖ ^ 2

/-- Removing the square-root density is exactly an isometry for the weighted
cylinder energy. -/
theorem hatCylinderEnergy_synthesis
    (depth : ℕ)
    (state : MellinCAPHilbert depth) :
    hatCylinderEnergy depth (hatCylinderSynthesis depth state) =
      ‖state‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold hatCylinderEnergy hatCylinderSynthesis
  apply Finset.sum_congr rfl
  intro patch _
  have hpos := hatCylinderWeight_pos depth patch
  have hsqrtPos : 0 < Real.sqrt (hatCylinderWeight depth patch) :=
    Real.sqrt_pos.2 hpos
  have hsqrtNe : Real.sqrt (hatCylinderWeight depth patch) ≠ 0 :=
    ne_of_gt hsqrtPos
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsqrtPos),
    mul_pow]
  have hratio :
      hatCylinderWeight depth patch *
          (Real.sqrt (hatCylinderWeight depth patch))⁻¹ ^ 2 = 1 := by
    nth_rewrite 1 [← Real.sq_sqrt hpos.le]
    field_simp
  rw [← mul_assoc, hratio, one_mul]

/-- Pull a cylinder density to the next hierarchy level without changing its
value: the finer cylinder remembers its unique parent. -/
def hatCylinderDensityRefine
    (depth : ℕ)
    (density : HatCylinderDensity depth) :
    HatCylinderDensity depth.succ :=
  fun next => density (legalPatchSuccEquiv depth next).1

/-- The faithful synthesis commutes exactly with authenticated PF refinement.
The child square-root introduced by `mellinCAPPureRefine` cancels the same
factor in the child cylinder measure, leaving the parent's density. -/
theorem hatCylinderSynthesis_refine
    (depth : ℕ)
    (state : MellinCAPHilbert depth) :
    hatCylinderSynthesis depth.succ
        (mellinCAPPureRefine depth state) =
      hatCylinderDensityRefine depth
        (hatCylinderSynthesis depth state) := by
  funext next
  let parent := (legalPatchSuccEquiv depth next).1
  let slot := (legalPatchSuccEquiv depth next).2
  let weight := hatCylinderWeight depth parent
  let probability :=
    slotProbability (terminalParent parent.1) slot
  have hweight : 0 < weight := hatCylinderWeight_pos depth parent
  have hprobability : 0 < probability :=
    slotProbability_pos (terminalParent parent.1) slot
  have hsqrtWeight : Real.sqrt weight ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hweight)
  have hsqrtProbability : Real.sqrt probability ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hprobability)
  change
    (Real.sqrt (weight * probability))⁻¹ •
        (Real.sqrt probability • state parent) =
      (Real.sqrt weight)⁻¹ • state parent
  rw [Real.sqrt_mul hweight.le, smul_smul]
  congr 1
  field_simp

/-- Refinement preserves the weighted cylinder energy as a direct consequence
of pointwise commutation and conservation of child mass. -/
theorem hatCylinderEnergy_densityRefine
    (depth : ℕ)
    (density : HatCylinderDensity depth) :
    hatCylinderEnergy depth.succ
        (hatCylinderDensityRefine depth density) =
      hatCylinderEnergy depth density := by
  unfold hatCylinderEnergy hatCylinderDensityRefine
  calc
    (∑ next : hierarchySystem.LegalPatch depth.succ.succ,
        hatCylinderWeight depth.succ next *
          ‖density (legalPatchSuccEquiv depth next).1‖ ^ 2) =
      ∑ address : OneStepAddress depth,
        (hatCylinderWeight depth address.1 *
            slotProbability
              (terminalParent address.1.1) address.2) *
          ‖density address.1‖ ^ 2 := by
        simpa only [hatCylinderWeight_succ] using
          (legalPatchSuccEquiv depth).sum_comp
            (fun address : OneStepAddress depth =>
              (hatCylinderWeight depth address.1 *
                  slotProbability
                    (terminalParent address.1.1) address.2) *
                ‖density address.1‖ ^ 2)
    _ =
      ∑ parent : hierarchySystem.LegalPatch depth.succ,
        ∑ slot : ChildSlot (terminalParent parent.1),
          (hatCylinderWeight depth parent *
              slotProbability (terminalParent parent.1) slot) *
            ‖density parent‖ ^ 2 := by
        rw [Fintype.sum_sigma]
    _ =
      ∑ parent : hierarchySystem.LegalPatch depth.succ,
        hatCylinderWeight depth parent * ‖density parent‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro parent _
        calc
          (∑ slot : ChildSlot (terminalParent parent.1),
              (hatCylinderWeight depth parent *
                  slotProbability (terminalParent parent.1) slot) *
                ‖density parent‖ ^ 2) =
            hatCylinderWeight depth parent *
              ((∑ slot : ChildSlot (terminalParent parent.1),
                  slotProbability (terminalParent parent.1) slot) *
                ‖density parent‖ ^ 2) := by
                  simp_rw [mul_assoc]
                  rw [← Finset.mul_sum, Finset.sum_mul]
          _ = hatCylinderWeight depth parent *
              ‖density parent‖ ^ 2 := by
                rw [sum_slotProbability, one_mul]

end

end NativeFaithfulHatCylinderSynthesis
end AnalyticEEP
end HatHull
end EEPRH
