import EEPRH.AnalyticEEP.NativeFaithfulHatCylinderProjections

/-!
# The faithful cylinder synthesis retains the native two-sided scale flow

No additional artificial scale coordinate is required: every coefficient of
`SpectralHatHilbert` already lives on the genuine legal two-sided Hat
hierarchy.  This file lifts its unitary inflation/deflation shift pointwise to
every legal cylinder and conjugates it through the faithful cylinder chart.

The resulting scale flow is invertible, energy preserving, and commutes with
PF refinement.  Thus the repaired synthesis retains both pieces of data:

* the finite cylinder address; and
* the bilateral logarithmic hierarchy position inside each coefficient.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeFaithfulHatCylinderScaleFlow

open scoped RealInnerProductSpace
open NativeSpectralHatCoupling
open NativeEulerMellinCellwiseEmbedding
open NativeFaithfulHatCylinderSynthesis
open NativeFaithfulHatCylinderProjections

noncomputable section

/-- The already constructed coupled two-sided Hat shift, bundled as a linear
isometry. -/
def coupledHatScaleShiftIsometry :
    SpectralHatHilbert →ₗᵢ[ℝ] SpectralHatHilbert :=
  LinearIsometry.mk coupledHatScaleShiftLinear
    norm_coupledHatScaleShiftAction

/-- Diagonal native deflation on both spectral channels. -/
def coupledHatScaleUnshiftAction
    (state : SpectralHatHilbert) : SpectralHatHilbert :=
  spectralHatMk
    (scaleUnshiftCLM (spectralHatRe state))
    (scaleUnshiftCLM (spectralHatIm state))

theorem coupledHatScaleUnshift_shift
    (state : SpectralHatHilbert) :
    coupledHatScaleUnshiftAction
        (coupledHatScaleShiftAction state) = state := by
  apply spectralHat_ext <;>
    simp [coupledHatScaleUnshiftAction,
      coupledHatScaleShiftAction, scaleUnshiftCLM_apply,
      scaleShiftCLM_apply]

theorem coupledHatScaleShift_unshift
    (state : SpectralHatHilbert) :
    coupledHatScaleShiftAction
        (coupledHatScaleUnshiftAction state) = state := by
  apply spectralHat_ext <;>
    simp [coupledHatScaleUnshiftAction,
      coupledHatScaleShiftAction, scaleUnshiftCLM_apply,
      scaleShiftCLM_apply]

/-- Apply one native bilateral inflation step independently at every finite
Hat cylinder. -/
def mellinCAPScaleShiftLinear
    (depth : ℕ) :
    MellinCAPHilbert depth →ₗ[ℝ] MellinCAPHilbert depth where
  toFun state := WithLp.toLp 2 fun patch =>
    coupledHatScaleShiftAction (state patch)
  map_add' left right := by
    apply PiLp.ext
    intro patch
    exact
      coupledHatScaleShiftLinear.map_add
        (left patch) (right patch)
  map_smul' scalar state := by
    apply PiLp.ext
    intro patch
    exact
      coupledHatScaleShiftLinear.map_smul
        scalar (state patch)

@[simp]
theorem mellinCAPScaleShiftLinear_apply
    (depth : ℕ)
    (state : MellinCAPHilbert depth)
    (patch : hierarchySystem.LegalPatch depth.succ) :
    mellinCAPScaleShiftLinear depth state patch =
      coupledHatScaleShiftAction (state patch) := rfl

theorem norm_mellinCAPScaleShiftLinear
    (depth : ℕ)
    (state : MellinCAPHilbert depth) :
    ‖mellinCAPScaleShiftLinear depth state‖ = ‖state‖ := by
  have hsquare :
      ‖mellinCAPScaleShiftLinear depth state‖ ^ 2 =
        ‖state‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro patch _
    rw [mellinCAPScaleShiftLinear_apply,
      norm_coupledHatScaleShiftAction]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · nlinarith [norm_nonneg (mellinCAPScaleShiftLinear depth state),
      norm_nonneg state]

/-- The cylinderwise bilateral inflation is an exact Hilbert isometry. -/
def mellinCAPScaleShift
    (depth : ℕ) :
    MellinCAPHilbert depth →ₗᵢ[ℝ] MellinCAPHilbert depth :=
  LinearIsometry.mk
    (mellinCAPScaleShiftLinear depth)
    (norm_mellinCAPScaleShiftLinear depth)

/-- Cylinderwise deflation, the inverse operation. -/
def mellinCAPScaleUnshift
    (depth : ℕ)
    (state : MellinCAPHilbert depth) : MellinCAPHilbert depth :=
  WithLp.toLp 2 fun patch =>
    coupledHatScaleUnshiftAction (state patch)

@[simp]
theorem mellinCAPScaleUnshift_shift
    (depth : ℕ)
    (state : MellinCAPHilbert depth) :
    mellinCAPScaleUnshift depth (mellinCAPScaleShift depth state) =
      state := by
  apply PiLp.ext
  intro patch
  exact coupledHatScaleUnshift_shift (state patch)

@[simp]
theorem mellinCAPScaleShift_unshift
    (depth : ℕ)
    (state : MellinCAPHilbert depth) :
    mellinCAPScaleShift depth (mellinCAPScaleUnshift depth state) =
      state := by
  apply PiLp.ext
  intro patch
  exact coupledHatScaleShift_unshift (state patch)

/-- Native scale shift commutes with legal PF refinement because the shift
acts on the bilateral coefficient while refinement acts on the cylinder
address. -/
theorem mellinCAPScaleShift_refine
    (depth : ℕ)
    (state : MellinCAPHilbert depth) :
    mellinCAPScaleShift depth.succ
        (mellinCAPPureRefine depth state) =
      mellinCAPPureRefine depth
        (mellinCAPScaleShift depth state) := by
  apply PiLp.ext
  intro next
  simp only [mellinCAPScaleShift,
    mellinCAPScaleShiftLinear_apply,
    mellinCAPPureRefine_apply]
  apply spectralHat_ext <;>
    simp [coupledHatScaleShiftAction]

/-- Native scale shift in faithful cylinder coordinates. -/
def hatCylinderScaleShift
    (depth : ℕ)
    (density : HatCylinderDensity depth) :
    HatCylinderDensity depth :=
  hatCylinderSynthesis depth
    (mellinCAPScaleShift depth
      (hatCylinderAnalysis depth density))

/-- Native inverse scale shift in faithful cylinder coordinates. -/
def hatCylinderScaleUnshift
    (depth : ℕ)
    (density : HatCylinderDensity depth) :
    HatCylinderDensity depth :=
  hatCylinderSynthesis depth
    (mellinCAPScaleUnshift depth
      (hatCylinderAnalysis depth density))

@[simp]
theorem hatCylinderScaleUnshift_shift
    (depth : ℕ)
    (density : HatCylinderDensity depth) :
    hatCylinderScaleUnshift depth
        (hatCylinderScaleShift depth density) = density := by
  simp [hatCylinderScaleUnshift, hatCylinderScaleShift]

@[simp]
theorem hatCylinderScaleShift_unshift
    (depth : ℕ)
    (density : HatCylinderDensity depth) :
    hatCylinderScaleShift depth
        (hatCylinderScaleUnshift depth density) = density := by
  simp [hatCylinderScaleUnshift, hatCylinderScaleShift]

/-- Faithful cylinder scale transport preserves intrinsic weighted energy. -/
theorem hatCylinderScaleShift_energy
    (depth : ℕ)
    (density : HatCylinderDensity depth) :
    hatCylinderEnergy depth
        (hatCylinderScaleShift depth density) =
      hatCylinderEnergy depth density := by
  rw [hatCylinderScaleShift,
    hatCylinderEnergy_synthesis,
    (mellinCAPScaleShift depth).norm_map]
  rw [← hatCylinderEnergy_synthesis depth
    (hatCylinderAnalysis depth density)]
  rw [hatCylinderSynthesis_analysis]

/-- Analysis also commutes with density refinement. -/
theorem hatCylinderAnalysis_densityRefine
    (depth : ℕ)
    (density : HatCylinderDensity depth) :
    hatCylinderAnalysis depth.succ
        (hatCylinderDensityRefine depth density) =
      mellinCAPPureRefine depth
        (hatCylinderAnalysis depth density) := by
  rw [← hatCylinderSynthesis_analysis depth density]
  rw [← hatCylinderSynthesis_refine]
  simp

/-- The faithful scale flow and geometric refinement commute exactly. -/
theorem hatCylinderScaleShift_refine
    (depth : ℕ)
    (density : HatCylinderDensity depth) :
    hatCylinderScaleShift depth.succ
        (hatCylinderDensityRefine depth density) =
      hatCylinderDensityRefine depth
        (hatCylinderScaleShift depth density) := by
  unfold hatCylinderScaleShift
  rw [hatCylinderAnalysis_densityRefine,
    mellinCAPScaleShift_refine,
    hatCylinderSynthesis_refine]

end

end NativeFaithfulHatCylinderScaleFlow
end AnalyticEEP
end HatHull
end EEPRH
