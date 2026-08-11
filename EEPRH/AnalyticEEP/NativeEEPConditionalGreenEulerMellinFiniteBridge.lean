import EEPRH.AnalyticEEP.NativeEEPSourceAddressedEulerHierarchy
import EEPRH.AnalyticEEP.NativeEulerCAPMellinPositiveComparison

/-!
# The finite conditional-Green / Euler--Mellin bridge

The source-addressed Euler junction has two canonical positive readings on
the same ten authenticated `H` children:

* the uniform conditional-expectation Green energy of its phase values;
* the square-root Perron--Frobenius occurrence detail energy of its Hilbert
  amplitudes.

These readings are not equal, because their coarsening maps have different
normalizations.  This file derives the exact normalization seam and proves
that, after adding it, the conditional Green energy is exactly the already
constructed PF occurrence detail.  It then restates the finite
Euler--Mellin identification as one explicit equality involving only
independently constructed objects.

No Xi-zero, sign, passivity, critical-line, or RH premise occurs in the
normalization theorem.  The final identification predicate remains visible:
proving it from primitive incidence is the load-bearing arithmetic theorem,
not something inserted into the carrier definition.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPConditionalGreenEulerMellinFiniteBridge

open scoped RealInnerProductSpace
open MetaTile
open NativeEEPConditionalFoldHermitianGreen
open NativeEEPConditionalGreenPFNormalizationBoundary
open NativeEEPSourceAddressedConditionalFold
open NativeEEPSourceAddressedEulerHierarchy
open NativeEEPSourceAddressedTwoCarrierIntertwiner
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPBoundaryGreenIdentity
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPRoleSeparatedOccurrenceCandidate
open NativeEulerCAPSourceFacingColligation
open NativeEulerDeterminantProfile
open NativeEulerMellinCellwiseEmbedding
open NativePhaseRationalReservoir
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiMellinBoundedSynthesis
open NativeXiMellinSelectionBoundary

noncomputable section

/-! ## The exact normalization seam -/

/-- The uniform conditional Green energy of the canonical value seed. -/
def sourceConditionalGreenEnergy
    (cutoff : ℕ) (point : SpectralPoint) : ℝ :=
  hermitianConditionalGreenEnergy H (valueEulerSeed cutoff point)

/-- The signed normalization seam between uniform value coarsening and
square-root PF amplitude coarsening.  Both terms are derived from the same
ten source coefficients. -/
def conditionalPFNormalizationSeam
    (cutoff : ℕ) (point : SpectralPoint) : ℝ :=
  20 * nativePhaseNormSq
      (slotExpectation H (valueEulerSeed cutoff point)) -
    2 * nativePhaseNormSq
      (hilbertSlotCoarsening H (valueEulerSeed cutoff point))

/-- Phase-to-Hat synthesis is the already used trace-mode realization. -/
theorem phaseToSpectralHatTestCLM_eq_traceMode
    (value : PhaseScalar) :
    phaseToSpectralHatTestCLM value = traceMode value :=
  rfl

/-- Exact squared norm of the PF-coarsened value seed. -/
theorem norm_sq_roleSeparatedEulerParentMode
    (cutoff : ℕ) (point : SpectralPoint) :
    ‖roleSeparatedEulerParentMode cutoff point‖ ^ 2 =
      2 * nativePhaseNormSq
        (hilbertSlotCoarsening H (valueEulerSeed cutoff point)) := by
  rw [← phaseSynthesis_hilbertSlotCoarsening_valueEulerSeed]
  rw [phaseToSpectralHatTestCLM_eq_traceMode, norm_sq_traceMode]

/--
The PF occurrence detail is exactly twenty copies of the uniform conditional
Green energy plus the normalization seam.  The factor twenty is not chosen:
it is `10` authenticated source addresses times trace-mode energy `2`.
-/
theorem roleSeparatedEulerSourceDetail_energy_eq_conditionalGreen_add_seam
    (cutoff : ℕ) (point : SpectralPoint) :
    ‖roleSeparatedEulerSourceDetail cutoff point‖ ^ 2 =
      20 * sourceConditionalGreenEnergy cutoff point +
        conditionalPFNormalizationSeam cutoff point := by
  have hsource := roleSeparatedEulerSource_energy cutoff point
  have hseed := roleSeparatedSeed_energy_eq_twenty_mul_uniformEnergy
    cutoff point
  change
    ‖roleSeparatedEulerSourceSeed cutoff point‖ ^ 2 =
      20 * hermitianSlotEnergy H (valueEulerSeed cutoff point) at hseed
  have hgreen := hermitianSlotEnergy_eq_mean_add_green H
    (valueEulerSeed cutoff point)
  have hparent := norm_sq_roleSeparatedEulerParentMode cutoff point
  have hmean := hermitianSlotExpectation_eq_slotExpectation H
    (valueEulerSeed cutoff point)
  unfold sourceConditionalGreenEnergy conditionalPFNormalizationSeam
  rw [hseed, hgreen, hparent, hmean] at hsource
  linarith

/-! ## The finite arithmetic identification, with no hidden normalization -/

/--
Finite identification target for one canonical source current and one
Mellin/Hat visible state.  Its left side is now provably the genuine PF
incidence detail; its right side is the independently constructed
source-facing Euler--Mellin radicand.
-/
def HasFiniteConditionalGreenEulerMellinIdentification
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) : Prop :=
  20 * sourceConditionalGreenEnergy cutoff point +
      conditionalPFNormalizationSeam cutoff point =
    sourceFacingDetailRadicand cutoff point state

/-- The new conditional-Green statement is exactly the earlier
role-separated source/occurrence energy match, after deriving the
normalization bridge rather than assuming it. -/
theorem finiteIdentification_iff_roleSeparatedEnergyMatch
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    HasFiniteConditionalGreenEulerMellinIdentification cutoff point state ↔
      RoleSeparatedSourceOccurrenceEnergyMatch cutoff point state := by
  unfold HasFiniteConditionalGreenEulerMellinIdentification
    RoleSeparatedSourceOccurrenceEnergyMatch
  rw [← roleSeparatedEulerSourceDetail_energy_eq_conditionalGreen_add_seam]

/-- At a closed finite Euler boundary, the identification reduces to the
parameter-weighted Euler--Mellin energy defect, with the normalization seam
still explicit. -/
theorem finiteIdentification_iff_weightedDefect_of_boundary_zero
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    HasFiniteConditionalGreenEulerMellinIdentification cutoff point state ↔
      20 * sourceConditionalGreenEnergy cutoff point +
          conditionalPFNormalizationSeam cutoff point =
        weightedMellinEnergyDefect point state := by
  unfold HasFiniteConditionalGreenEulerMellinIdentification
  rw [sourceFacingDetailRadicand_eq_weightedDefect_of_boundary_zero
    state hzero]

/-- The normalized conditional Green term is nonnegative even though its
displayed normalization seam is signed: together they are exactly the
squared norm of the genuine PF occurrence detail. -/
theorem conditionalGreen_add_normalizationSeam_nonneg
    (cutoff : ℕ) (point : SpectralPoint) :
    0 ≤ 20 * sourceConditionalGreenEnergy cutoff point +
      conditionalPFNormalizationSeam cutoff point := by
  rw [← roleSeparatedEulerSourceDetail_energy_eq_conditionalGreen_add_seam]
  exact sq_nonneg _

/--
Exact finite boundary-corrected Green ledger.  The boundary reservoir is the
independently generated exterior Euler Fold port; the positive term is the
source-addressed conditional Green energy plus its derived normalization
seam.  Only the displayed arithmetic identification is assumed.
-/
theorem finiteConditionalGreenEulerMellin_greenLedger
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hidentify :
      HasFiniteConditionalGreenEulerMellinIdentification
        cutoff point state) :
    ‖state‖ ^ 2 +
        2 * ‖traceMode
          (junctionBoundarySource cutoff
            (spectralPointComplex point))‖ ^ 2 =
      ‖spectralForwardHierarchyTransfer point state‖ ^ 2 +
        (20 * sourceConditionalGreenEnergy cutoff point +
          conditionalPFNormalizationSeam cutoff point) := by
  unfold HasFiniteConditionalGreenEulerMellinIdentification at hidentify
  rw [sourceFacingDetailRadicand_eq] at hidentify
  linarith

/-- At a closed finite Euler boundary the independently constructed boundary
reservoir vanishes, leaving an ordinary positive contraction ledger. -/
theorem finiteConditionalGreenEulerMellin_closed_greenLedger
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hidentify :
      HasFiniteConditionalGreenEulerMellinIdentification
        cutoff point state) :
    ‖state‖ ^ 2 =
      ‖spectralForwardHierarchyTransfer point state‖ ^ 2 +
        (20 * sourceConditionalGreenEnergy cutoff point +
          conditionalPFNormalizationSeam cutoff point) := by
  have hledger := finiteConditionalGreenEulerMellin_greenLedger
    cutoff point state hidentify
  rw [hzero] at hledger
  simpa [traceMode,
    NativeXiHatOperator.spectralHatMultiplicationOperator_zero] using hledger

/-- Direct finite passivity consequence of the closed Green ledger. -/
theorem finiteConditionalGreenEulerMellin_closed_passivity
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hidentify :
      HasFiniteConditionalGreenEulerMellinIdentification
        cutoff point state) :
    ‖spectralForwardHierarchyTransfer point state‖ ≤ ‖state‖ := by
  have hledger := finiteConditionalGreenEulerMellin_closed_greenLedger
    cutoff point state hzero hidentify
  have hdetail := conditionalGreen_add_normalizationSeam_nonneg
    cutoff point
  have hinput : 0 ≤ ‖state‖ := norm_nonneg _
  have houtput :
      0 ≤ ‖spectralForwardHierarchyTransfer point state‖ := norm_nonneg _
  nlinarith

/-- A proved finite identification has the expected spectral consequence at
a closed nonzero mode.  This is a consequence theorem, not a construction of
the identification. -/
theorem leftHalfPlane_of_finiteConditionalGreenIdentification
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hidentify :
      HasFiniteConditionalGreenEulerMellinIdentification
        cutoff point state) :
    point.1 ≤ (1 / 2 : ℝ) := by
  exact
    leftHalfPlane_of_roleSeparatedSourceOccurrenceEnergyMatch
      cutoff point state hstate hzero
      ((finiteIdentification_iff_roleSeparatedEnergyMatch
        cutoff point state).mp hidentify)

/-- Packaged unconditional part of the finite bridge. -/
structure FiniteConditionalGreenEulerMellinBridge
    (cutoff : ℕ) (point : SpectralPoint) : Prop where
  normalization :
    ‖roleSeparatedEulerSourceDetail cutoff point‖ ^ 2 =
      20 * sourceConditionalGreenEnergy cutoff point +
        conditionalPFNormalizationSeam cutoff point
  greenNonnegative :
    0 ≤ sourceConditionalGreenEnergy cutoff point
  sourceHierarchyCoherent :
    ∀ depth : ℕ,
      finiteSourceAddressedEulerCurrent cutoff point (depth + 1) =
        mellinCAPPureRefineIsometry (depth + 1)
          (finiteSourceAddressedEulerCurrent cutoff point depth)

/-- The complete unconditional finite bridge is inhabited for every cutoff
and parameter. -/
theorem nativeFiniteConditionalGreenEulerMellinBridge
    (cutoff : ℕ) (point : SpectralPoint) :
    FiniteConditionalGreenEulerMellinBridge cutoff point := by
  refine ⟨
    roleSeparatedEulerSourceDetail_energy_eq_conditionalGreen_add_seam
      cutoff point,
    ?_,
    ?_⟩
  · exact hermitianConditionalGreenEnergy_nonneg H
      (valueEulerSeed cutoff point)
  · intro depth
    exact finiteSourceAddressedEulerCurrent_succ cutoff point depth

end

end NativeEEPConditionalGreenEulerMellinFiniteBridge
end AnalyticEEP
end HatHull
end EEPRH
