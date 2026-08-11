import EEPRH.AnalyticEEP.NativeEEPConditionalGreenEulerMellinFiniteBridge
import EEPRH.AnalyticEEP.NativeEulerMellinFiniteHatModeFactorization

/-!
# The common Euler/Hat/Mellin source and its exact finite residual

This file packages, without identifying, the three already constructed faces
of the canonical Euler current:

* the ten source-addressed Hat/CAP values and their positive occurrence seed;
* the weighted theta--Mellin Hilbert state;
* the completed paired Mellin Hat mode and its finite collar/tail split.

The package proves that these faces use the same spectral parameter and that
the analytic synthesis reconstructs the completed Hat mode exactly.  It then
defines the finite arithmetic--geometric identification residual.  Vanishing
of this residual is proved equivalent to the previously isolated finite
identification predicate.

The last theorem is a non-circularity audit.  The occurrence-side energy is
independent of the visible Hilbert input.  Consequently it cannot identify
with the parameter-weighted Mellin defect for every input away from the
center line: simultaneous identification for zero and one nonzero input
already forces the hierarchy multiplier to be one.  Thus the missing theorem
must be a canonical Euler-current intertwining, not a generic consequence of
the Hat occurrence norm alone.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPEulerHatMellinCommonSourceResidual

open scoped RealInnerProductSpace
open MeasureTheory
open MetaTile
open NativeCriticalStripDependency
open NativeEEPConditionalGreenEulerMellinFiniteBridge
open NativeEEPConditionalGreenPFNormalizationBoundary
open NativeEEPSourceAddressedTwoCarrierIntertwiner
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPBoundaryGreenIdentity
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPRoleSeparatedOccurrenceCandidate
open NativeEulerCAPSourceFacingColligation
open NativeEulerMellinCellwiseEmbedding
open NativeEulerMellinCrossCarrierFactorization
open NativeEulerMellinFiniteHatModeFactorization
open NativePhaseHolomorphy
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiMellinBoundedSynthesis
open NativeXiMellinEnergy
open NativeXiHatOperator
open NativeXiMellinSelectionBoundary
open NativeXiMellinWeightedReadout

noncomputable section

/-! ## One typed package for the already constructed faces -/

/--
The finite source-addressed and analytic faces of one canonical Euler state.

The equality fields are deliberately explicit.  They show exactly what is
already intertwined and prevent the package itself from postulating the
remaining energy identification.
-/
structure FiniteEulerHatMellinCommonSource
    (cutoff depth : ℕ) (point : SpectralPoint) where
  twoCarrierSeed : SourceAddressedEulerTwoCarrierSeed cutoff point
  weightedState :
    Lp EuclideanPhase 2 weightedLargeTimeMeasure
  completedMode : SpectralHatHilbert
  finiteVisibleMode : SpectralHatHilbert
  finiteBoundaryMode : SpectralHatHilbert
  weightedState_eq :
    weightedState = weightedPairedMellinL2State point.1 point.2
  completedMode_eq :
    completedMode = pairedMellinHatMode point.1 point.2
  synthesis :
    weightedMellinHatSynthesis weightedState = completedMode
  finiteSplit :
    finiteVisibleMode + finiteBoundaryMode = completedMode

/-- Canonical common-source package at every cutoff, depth, and parameter. -/
def canonicalFiniteEulerHatMellinCommonSource
    (cutoff depth : ℕ) (point : SpectralPoint) :
    FiniteEulerHatMellinCommonSource cutoff depth point where
  twoCarrierSeed :=
    canonicalSourceAddressedEulerTwoCarrierSeed cutoff point
  weightedState :=
    weightedPairedMellinL2State point.1 point.2
  completedMode := pairedMellinHatMode point.1 point.2
  finiteVisibleMode :=
    finiteVisibleMellinHatMode point.1 point.2 depth
  finiteBoundaryMode :=
    finiteBoundaryMellinHatMode point.1 point.2 depth
  weightedState_eq := rfl
  completedMode_eq := rfl
  synthesis :=
    weightedMellinHatSynthesis_weightedState point.1 point.2
  finiteSplit :=
    finiteVisibleMellinHatMode_add_boundary point.1 point.2 depth

/-- The common package retains the authenticated value/Hilbert parent
intertwining proved before any Mellin identification is requested. -/
theorem commonSource_parentIntertwining
    (cutoff depth : ℕ) (point : SpectralPoint) :
    phaseToSpectralHatTestCLM
        (hilbertSlotCoarsening H
          (canonicalFiniteEulerHatMellinCommonSource
            cutoff depth point).twoCarrierSeed.values) =
      roleSeparatedEulerParentMode cutoff point := by
  exact
    (canonicalFiniteEulerHatMellinCommonSource
      cutoff depth point).twoCarrierSeed.parentIntertwining

/-! ## The exact finite identification residual -/

/--
Geometric PF/conditional-Green energy minus the independently constructed
Euler--Mellin source-facing radicand.
-/
def finiteConditionalGreenEulerMellinResidual
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) : ℝ :=
  (20 * sourceConditionalGreenEnergy cutoff point +
      conditionalPFNormalizationSeam cutoff point) -
    sourceFacingDetailRadicand cutoff point state

/-- Residual zero is exactly the finite identification target. -/
theorem finiteResidual_eq_zero_iff_identification
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    finiteConditionalGreenEulerMellinResidual cutoff point state = 0 ↔
      HasFiniteConditionalGreenEulerMellinIdentification
        cutoff point state := by
  unfold finiteConditionalGreenEulerMellinResidual
    HasFiniteConditionalGreenEulerMellinIdentification
  exact sub_eq_zero

/-- The residual is the genuine ten-occurrence PF detail energy minus the
Euler--Mellin radicand. -/
theorem finiteResidual_eq_sourceDetail_sub_radicand
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    finiteConditionalGreenEulerMellinResidual cutoff point state =
      ‖roleSeparatedEulerSourceDetail cutoff point‖ ^ 2 -
        sourceFacingDetailRadicand cutoff point state := by
  unfold finiteConditionalGreenEulerMellinResidual
  rw [roleSeparatedEulerSourceDetail_energy_eq_conditionalGreen_add_seam]

/-- At a closed finite boundary, the residual is exactly PF detail energy
minus the parameter-weighted Mellin energy defect. -/
theorem finiteResidual_eq_sourceDetail_sub_weightedDefect_of_boundary_zero
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    finiteConditionalGreenEulerMellinResidual cutoff point state =
      ‖roleSeparatedEulerSourceDetail cutoff point‖ ^ 2 -
        weightedMellinEnergyDefect point state := by
  rw [finiteResidual_eq_sourceDetail_sub_radicand,
    sourceFacingDetailRadicand_eq_weightedDefect_of_boundary_zero
      state hzero]

/-- The canonical residual uses the full, nonzero paired Mellin Hat mode. -/
def canonicalFiniteEulerHatMellinResidual
    (cutoff : ℕ) (point : SpectralPoint) : ℝ :=
  finiteConditionalGreenEulerMellinResidual cutoff point
    (pairedMellinHatMode point.1 point.2)

/-- Vanishing of the canonical residual is exactly finite identification on
the completed paired Mellin Hat mode. -/
theorem canonicalFiniteResidual_eq_zero_iff
    (cutoff : ℕ) (point : SpectralPoint) :
    canonicalFiniteEulerHatMellinResidual cutoff point = 0 ↔
      HasFiniteConditionalGreenEulerMellinIdentification cutoff point
        (pairedMellinHatMode point.1 point.2) := by
  exact finiteResidual_eq_zero_iff_identification cutoff point _

/-! ## Why the missing law cannot be a generic state-independent identity -/

/-- If the same occurrence energy identifies both the zero input and an
arbitrary input, that input has zero weighted Mellin defect. -/
theorem weightedDefect_eq_zero_of_identification_zero_and_state
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hzeroInput :
      HasFiniteConditionalGreenEulerMellinIdentification
        cutoff point 0)
    (hstateInput :
      HasFiniteConditionalGreenEulerMellinIdentification
        cutoff point state) :
    weightedMellinEnergyDefect point state = 0 := by
  unfold HasFiniteConditionalGreenEulerMellinIdentification at hzeroInput hstateInput
  rw [sourceFacingDetailRadicand_eq] at hzeroInput hstateInput
  simp only [norm_zero, map_zero] at hzeroInput
  unfold weightedMellinEnergyDefect
  linarith

/-- Simultaneous generic identification on zero and one nonzero state forces
the spectral parameter onto the center line. -/
theorem centered_of_identification_zero_and_nonzero_state
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hstate : state ≠ 0)
    (hzeroInput :
      HasFiniteConditionalGreenEulerMellinIdentification
        cutoff point 0)
    (hstateInput :
      HasFiniteConditionalGreenEulerMellinIdentification
        cutoff point state) :
    point.1 = (1 / 2 : ℝ) := by
  have hdefect : weightedMellinEnergyDefect point state = 0 :=
    weightedDefect_eq_zero_of_identification_zero_and_state
      cutoff point state hzeroInput hstateInput
  rw [weightedMellinEnergyDefect_eq] at hdefect
  have hnorm : 0 < ‖state‖ := norm_pos_iff.mpr hstate
  have hnormSq : ‖state‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt hnorm)
  have hfactor : 1 - hierarchyMultiplier point ^ 2 = 0 :=
    (mul_eq_zero.mp hdefect).resolve_right hnormSq
  have hmultiplierPos : 0 < hierarchyMultiplier point :=
    hierarchyMultiplier_pos point
  have hmultiplier : hierarchyMultiplier point = 1 := by
    nlinarith [hfactor]
  exact
    (hierarchyMultiplier_eq_one_iff_centered point).mp hmultiplier

/-- Off the center line there can be no state-independent proof of the
finite identification for all visible inputs. -/
theorem no_universal_finiteIdentification_off_center
    (cutoff : ℕ) (point : SpectralPoint)
    (hoffCenter : point.1 ≠ (1 / 2 : ℝ)) :
    ¬ ∀ state : SpectralHatHilbert,
      HasFiniteConditionalGreenEulerMellinIdentification
        cutoff point state := by
  intro hall
  have hcenter :=
    centered_of_identification_zero_and_nonzero_state
      cutoff point xiOperatorTestState xiOperatorTestState_ne_zero
      (hall 0) (hall xiOperatorTestState)
  exact hoffCenter hcenter

end

end NativeEEPEulerHatMellinCommonSourceResidual
end AnalyticEEP
end HatHull
end EEPRH
