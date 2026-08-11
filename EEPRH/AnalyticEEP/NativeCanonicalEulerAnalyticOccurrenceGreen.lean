import EEPRH.AnalyticEEP.NativeCanonicalEulerTileCarrier
import EEPRH.AnalyticEEP.NativeEEPConditionalGreenPFNormalizationBoundary
import EEPRH.AnalyticEEP.NativeEEPSourceAddressedTwoCarrierIntertwiner
import EEPRH.AnalyticEEP.NativeXiMellinSelectionBoundary

/-!
# Canonical analytic Euler occurrence Green identity

This file rebuilds the finite occurrence/Green layer over the corrected
all-strip canonical Euler carrier.  Every value occurrence, Hilbert
occurrence, PF parent, orthogonal detail, Mellin mode, and boundary mode is a
projection of one `CanonicalEulerTileCarrier`.

Only parameter-free occurrence, conditional-expectation, and PF-coarsening
lemmas are reused.  In particular, this construction does not use the older
finite multiplicative Euler packet (`b = o*c`), an admission predicate, a
Xi-zero premise, a critical-line statement, or RH.

The final theorem is an unconditional finite ledger retaining its exact
residual.  Vanishing of that residual is exposed as an equivalent statement;
it is not assumed or claimed here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerAnalyticOccurrenceGreen

open scoped BigOperators RealInnerProductSpace
open MetaTile
open NativeCanonicalEulerAnalyticPacket
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEEPConditionalFoldHermitianGreen
open NativeEEPConditionalGreenPFNormalizationBoundary
open NativeEEPSourceAddressedConditionalFold
open NativeEEPSourceAddressedTwoCarrierIntertwiner
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPPrimitiveSourceOccurrenceCandidate
open NativeEulerCAPRoleSeparatedOccurrenceCandidate
open NativeEulerCAPSourceOccurrenceBlock
open NativeEulerCAPTileFirst
open NativeEulerMellinCellwiseEmbedding
open NativeIntrinsicEulerCAPCurrent
open NativePhaseRationalReservoir
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiMellinBoundedSynthesis
open NativeXiMellinEnergy
open NativeXiMellinSelectionBoundary

noncomputable section

local instance legalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-! ## One carrier, two finite readings -/

/-- Read the corrected canonical source on the ten authenticated stationary
`H` occurrences. -/
def canonicalOccurrenceField
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : SlotField H :=
  fun slot =>
    rootSource carrier
      (hChildRoleAddress slot).1 (hChildRoleAddress slot).2

/-- Hilbert realization of one value from the same carrier occurrence. -/
def canonicalOccurrenceMode
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (slot : ChildSlot H) : SpectralHatHilbert :=
  traceMode (canonicalOccurrenceField carrier slot)

/-- Put all ten carrier values on their ten distinct authenticated Hat
children. -/
def canonicalOccurrenceSeed
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : MellinCAPHilbert 1 :=
  ∑ slot : ChildSlot H,
    (PiLp.single 2 (hChildOccurrencePatch slot)
      (canonicalOccurrenceMode carrier slot) : MellinCAPHilbert 1)

/-- The PF-weighted parent of the same ten occurrence modes. -/
def canonicalOccurrenceParent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : SpectralHatHilbert :=
  ∑ slot : ChildSlot H,
    Real.sqrt (slotProbability H slot) •
      canonicalOccurrenceMode carrier slot

/-- The genuine orthogonal Hat-occurrence detail of the canonical source. -/
def canonicalOccurrenceDetail
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : MellinCAPHilbert 1 :=
  mellinOccurrenceDetail 0 (canonicalOccurrenceSeed carrier)

/-- Uniform conditional Green energy of the same canonical value field. -/
def canonicalConditionalGreenEnergy
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : ℝ :=
  hermitianConditionalGreenEnergy H (canonicalOccurrenceField carrier)

/-- Exact normalization seam between the uniform value mean and the
square-root PF amplitude mean, both read from the same carrier. -/
def canonicalPFNormalizationSeam
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : ℝ :=
  20 * nativePhaseNormSq
      (slotExpectation H (canonicalOccurrenceField carrier)) -
    2 * nativePhaseNormSq
      (hilbertSlotCoarsening H (canonicalOccurrenceField carrier))

/-! ## Generic occurrence mechanics specialized to the canonical carrier -/

/-- PF coarsening of the ten-occurrence seed is its weighted parent. -/
theorem mellinOccurrenceP_canonicalOccurrenceSeed
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    mellinOccurrenceP 0 (canonicalOccurrenceSeed carrier) =
      mellinCAPJ 0 (canonicalOccurrenceParent carrier) := by
  unfold canonicalOccurrenceSeed canonicalOccurrenceParent
  rw [map_sum]
  calc
    (∑ slot : ChildSlot H,
        mellinOccurrenceP 0
          (PiLp.single 2 (hChildOccurrencePatch slot)
            (canonicalOccurrenceMode carrier slot) :
              MellinCAPHilbert 1)) =
      ∑ slot : ChildSlot H,
        Real.sqrt (slotProbability H slot) •
          mellinCAPJ 0 (canonicalOccurrenceMode carrier slot) := by
      apply Finset.sum_congr rfl
      intro slot _
      exact mellinOccurrenceP_hChildSingle slot _
    _ = mellinCAPJ 0
        (∑ slot : ChildSlot H,
          Real.sqrt (slotProbability H slot) •
            canonicalOccurrenceMode carrier slot) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro slot _
      rw [map_smul]

/-- The canonical occurrence detail is invisible to parent coarsening. -/
@[simp]
theorem canonicalOccurrenceDetail_coarsening
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    mellinOccurrenceP 0 (canonicalOccurrenceDetail carrier) = 0 := by
  simp [canonicalOccurrenceDetail, mellinOccurrenceP_detail]

/-- Norm of the visible occurrence block equals the norm of its PF parent. -/
theorem norm_canonicalOccurrenceVisible
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    ‖mellinOccurrenceVisible 0 (canonicalOccurrenceSeed carrier)‖ =
      ‖canonicalOccurrenceParent carrier‖ := by
  unfold mellinOccurrenceVisible
  rw [ContinuousLinearMap.comp_apply,
    mellinOccurrenceP_canonicalOccurrenceSeed]
  change
    ‖mellinCAPPureRefineIsometry 0
        (mellinCAPJ 0 (canonicalOccurrenceParent carrier))‖ = _
  rw [(mellinCAPPureRefineIsometry 0).norm_map, norm_mellinCAPJ]

/-- Primitive incidence Pythagoras for the corrected canonical source. -/
theorem canonicalOccurrence_energy
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    ‖canonicalOccurrenceSeed carrier‖ ^ 2 =
      ‖canonicalOccurrenceParent carrier‖ ^ 2 +
        ‖canonicalOccurrenceDetail carrier‖ ^ 2 := by
  have h := mellinOccurrence_energy 0 (canonicalOccurrenceSeed carrier)
  rw [norm_canonicalOccurrenceVisible] at h
  exact h

/-- Fully expanded occurrence variance before converting Hilbert modes back
to their phase coefficients. -/
theorem canonicalOccurrenceDetail_energy_explicit
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    ‖canonicalOccurrenceDetail carrier‖ ^ 2 =
      (∑ slot : ChildSlot H,
          ‖canonicalOccurrenceMode carrier slot‖ ^ 2) -
        ‖canonicalOccurrenceParent carrier‖ ^ 2 := by
  have henergy := canonicalOccurrence_energy carrier
  have hseed :=
    norm_sq_sum_hChildOccurrenceSingles
      (canonicalOccurrenceMode carrier)
  change
    ‖∑ slot : ChildSlot H,
        (PiLp.single 2 (hChildOccurrencePatch slot)
          (canonicalOccurrenceMode carrier slot) : MellinCAPHilbert 1)‖ ^ 2 =
      ‖canonicalOccurrenceParent carrier‖ ^ 2 +
        ‖canonicalOccurrenceDetail carrier‖ ^ 2 at henergy
  rw [hseed] at henergy
  linarith

/-! ## The factor-twenty PF/conditional-Green normalization -/

/-- The ten Hilbert occurrences have exactly twice the total native phase
energy of their ten carrier values. -/
theorem canonicalOccurrenceSeed_energy_eq_twice_totalPhase
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    ‖canonicalOccurrenceSeed carrier‖ ^ 2 =
      2 * ∑ slot : ChildSlot H,
        nativePhaseNormSq (canonicalOccurrenceField carrier slot) := by
  unfold canonicalOccurrenceSeed
  rw [norm_sq_sum_hChildOccurrenceSingles
    (canonicalOccurrenceMode carrier)]
  calc
    (∑ slot : ChildSlot H,
        ‖canonicalOccurrenceMode carrier slot‖ ^ 2) =
      ∑ slot : ChildSlot H,
        2 * nativePhaseNormSq
          (canonicalOccurrenceField carrier slot) := by
        apply Finset.sum_congr rfl
        intro slot _
        rw [canonicalOccurrenceMode, norm_sq_traceMode]
    _ = 2 * ∑ slot : ChildSlot H,
        nativePhaseNormSq (canonicalOccurrenceField carrier slot) := by
      rw [Finset.mul_sum]

/-- The source-faithful conversion factor is exactly `10 * 2 = 20`. -/
theorem canonicalOccurrenceSeed_energy_eq_twenty_mul_slotEnergy
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    ‖canonicalOccurrenceSeed carrier‖ ^ 2 =
      20 * hermitianSlotEnergy H
        (canonicalOccurrenceField carrier) := by
  rw [canonicalOccurrenceSeed_energy_eq_twice_totalPhase,
    ← ten_mul_hermitianSlotEnergy]
  ring

/-- Synthesis of the PF value mean is the occurrence parent mode. -/
theorem traceMode_hilbertSlotCoarsening_eq_parent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    traceMode
        (hilbertSlotCoarsening H (canonicalOccurrenceField carrier)) =
      canonicalOccurrenceParent carrier := by
  change
    phaseToSpectralHatTestCLM
        (hilbertSlotCoarsening H (canonicalOccurrenceField carrier)) =
      canonicalOccurrenceParent carrier
  unfold hilbertSlotCoarsening canonicalOccurrenceParent
    canonicalOccurrenceMode canonicalOccurrenceField
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro slot _
  rw [phaseToSpectralHatTestCLM_realScale]
  rfl

/-- Exact squared norm of the carrier's PF parent mode. -/
theorem norm_sq_canonicalOccurrenceParent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    ‖canonicalOccurrenceParent carrier‖ ^ 2 =
      2 * nativePhaseNormSq
        (hilbertSlotCoarsening H (canonicalOccurrenceField carrier)) := by
  rw [← traceMode_hilbertSlotCoarsening_eq_parent, norm_sq_traceMode]

/-- The occurrence detail written entirely in the phase-valued source field
and its PF parent. -/
theorem canonicalOccurrenceDetail_energy_eq_phaseVariance
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    ‖canonicalOccurrenceDetail carrier‖ ^ 2 =
      2 * ∑ slot : ChildSlot H,
          nativePhaseNormSq (canonicalOccurrenceField carrier slot) -
        2 * nativePhaseNormSq
          (hilbertSlotCoarsening H (canonicalOccurrenceField carrier)) := by
  rw [canonicalOccurrenceDetail_energy_explicit,
    norm_sq_canonicalOccurrenceParent]
  have hmodes :
      (∑ slot : ChildSlot H,
          ‖canonicalOccurrenceMode carrier slot‖ ^ 2) =
        2 * ∑ slot : ChildSlot H,
          nativePhaseNormSq (canonicalOccurrenceField carrier slot) := by
    calc
      (∑ slot : ChildSlot H,
          ‖canonicalOccurrenceMode carrier slot‖ ^ 2) =
        ∑ slot : ChildSlot H,
          2 * nativePhaseNormSq
            (canonicalOccurrenceField carrier slot) := by
          apply Finset.sum_congr rfl
          intro slot _
          rw [canonicalOccurrenceMode, norm_sq_traceMode]
      _ = _ := by rw [Finset.mul_sum]
  rw [hmodes]

/-- The canonical PF detail equals twenty copies of uniform conditional Green
energy plus the normalization seam.  All terms come from one carrier. -/
theorem canonicalOccurrenceDetail_energy_eq_conditionalGreen_add_seam
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    ‖canonicalOccurrenceDetail carrier‖ ^ 2 =
      20 * canonicalConditionalGreenEnergy carrier +
        canonicalPFNormalizationSeam carrier := by
  have hsource := canonicalOccurrence_energy carrier
  have hseed :=
    canonicalOccurrenceSeed_energy_eq_twenty_mul_slotEnergy carrier
  have hgreen := hermitianSlotEnergy_eq_mean_add_green H
    (canonicalOccurrenceField carrier)
  have hparent := norm_sq_canonicalOccurrenceParent carrier
  have hmean := hermitianSlotExpectation_eq_slotExpectation H
    (canonicalOccurrenceField carrier)
  unfold canonicalConditionalGreenEnergy canonicalPFNormalizationSeam
  rw [hseed, hgreen, hparent, hmean] at hsource
  linarith

/-- The normalized conditional-Green expression is nonnegative because it is
the squared norm of the actual carrier occurrence detail. -/
theorem canonicalConditionalGreen_add_seam_nonneg
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    0 ≤ 20 * canonicalConditionalGreenEnergy carrier +
      canonicalPFNormalizationSeam carrier := by
  rw [← canonicalOccurrenceDetail_energy_eq_conditionalGreen_add_seam]
  exact sq_nonneg _

/-! ## Same-current Mellin/boundary projections and the exact residual -/

/-- The visible Mellin Hat mode is synthesized from the Mellin coordinate of
the same canonical carrier. -/
def canonicalCarrierMellinMode
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : SpectralHatHilbert :=
  traceMode (rootSource carrier primeCell 1)

/-- The exterior Hat mode is synthesized from the boundary coordinate of the
same canonical carrier. -/
def canonicalCarrierBoundaryMode
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : SpectralHatHilbert :=
  traceMode (rootSource carrier boundaryCell 0)

@[simp]
theorem canonicalCarrierMellinMode_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    canonicalCarrierMellinMode carrier = pairedMellinHatMode sigma tau := by
  rw [canonicalCarrierMellinMode, rootSource_eq]
  rfl

@[simp]
theorem canonicalCarrierBoundaryMode_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    canonicalCarrierBoundaryMode carrier = traceMode (nativeXiEEP sigma tau) := by
  rw [canonicalCarrierBoundaryMode, rootSource_eq]
  simp [canonicalEulerAnalyticSource,
    boundaryCell, analyticEulerBoundarySource_eq_nativeXiEEP]

/-- The same-current source-facing Green radicand.  Unlike the older bridge,
this uses neither a cutoff Euler product nor its multiplicative boundary
tangent. -/
def canonicalCarrierGreenRadicand
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : ℝ :=
  ‖canonicalCarrierMellinMode carrier‖ ^ 2 +
      2 * ‖canonicalCarrierBoundaryMode carrier‖ ^ 2 -
    ‖spectralForwardHierarchyTransfer (sigma, tau)
      (canonicalCarrierMellinMode carrier)‖ ^ 2

/-- The exact finite discrepancy between occurrence detail and the
same-current Green radicand.  It is data, not a hypothesis. -/
def canonicalFiniteGreenEulerMellinResidual
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : ℝ :=
  ‖canonicalOccurrenceDetail carrier‖ ^ 2 -
    canonicalCarrierGreenRadicand carrier

/-- Expanded residual normal form. -/
theorem canonicalFiniteGreenEulerMellinResidual_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    canonicalFiniteGreenEulerMellinResidual carrier =
      ‖canonicalOccurrenceDetail carrier‖ ^ 2 -
        ((1 - hierarchyMultiplier (sigma, tau) ^ 2) *
            ‖canonicalCarrierMellinMode carrier‖ ^ 2 +
          2 * ‖canonicalCarrierBoundaryMode carrier‖ ^ 2) := by
  unfold canonicalFiniteGreenEulerMellinResidual
    canonicalCarrierGreenRadicand
  rw [norm_spectralForwardHierarchyTransfer]
  ring

/-- Fully normalized residual: the finite occurrence term has been replaced
by its independently derived conditional-Green/PF normal form. -/
theorem canonicalFiniteGreenEulerMellinResidual_eq_normalized
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    canonicalFiniteGreenEulerMellinResidual carrier =
      (20 * canonicalConditionalGreenEnergy carrier +
          canonicalPFNormalizationSeam carrier) -
        ((1 - hierarchyMultiplier (sigma, tau) ^ 2) *
            ‖canonicalCarrierMellinMode carrier‖ ^ 2 +
          2 * ‖canonicalCarrierBoundaryMode carrier‖ ^ 2) := by
  rw [canonicalFiniteGreenEulerMellinResidual_eq,
    canonicalOccurrenceDetail_energy_eq_conditionalGreen_add_seam]

/-- The residual reduced to the ten primitive phase values, the PF phase
parent, the carrier Mellin coefficient, and the carrier Xi coefficient.  This
is the finite normal form on which the next cell-by-cell Fold calculation can
operate; no Hilbert state is independently supplied. -/
theorem canonicalFiniteGreenEulerMellinResidual_eq_sourceNormalForm
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    canonicalFiniteGreenEulerMellinResidual carrier =
      (2 * ∑ slot : ChildSlot H,
          nativePhaseNormSq (canonicalOccurrenceField carrier slot) -
        2 * nativePhaseNormSq
          (hilbertSlotCoarsening H (canonicalOccurrenceField carrier))) -
        ((1 - hierarchyMultiplier (sigma, tau) ^ 2) *
            (2 * nativePhaseNormSq
              (rootSource carrier primeCell 1)) +
          4 * nativePhaseNormSq
            (rootSource carrier boundaryCell 0)) := by
  rw [canonicalFiniteGreenEulerMellinResidual_eq,
    canonicalOccurrenceDetail_energy_eq_phaseVariance]
  unfold canonicalCarrierMellinMode canonicalCarrierBoundaryMode
  rw [norm_sq_traceMode, norm_sq_traceMode]
  ring

/-- Unconditional finite Green--Euler--Mellin ledger.  The exact unresolved
quantity is retained as a signed residual rather than assumed to vanish. -/
theorem canonicalFiniteGreenEulerMellin_ledger
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    ‖canonicalCarrierMellinMode carrier‖ ^ 2 +
        2 * ‖canonicalCarrierBoundaryMode carrier‖ ^ 2 +
        canonicalFiniteGreenEulerMellinResidual carrier =
      ‖spectralForwardHierarchyTransfer (sigma, tau)
          (canonicalCarrierMellinMode carrier)‖ ^ 2 +
        ‖canonicalOccurrenceDetail carrier‖ ^ 2 := by
  unfold canonicalFiniteGreenEulerMellinResidual
    canonicalCarrierGreenRadicand
  ring

/-- The same ledger with the independently proved conditional-Green/PF
normalization substituted for the occurrence detail. -/
theorem canonicalFiniteGreenEulerMellin_normalized_ledger
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    ‖canonicalCarrierMellinMode carrier‖ ^ 2 +
        2 * ‖canonicalCarrierBoundaryMode carrier‖ ^ 2 +
        canonicalFiniteGreenEulerMellinResidual carrier =
      ‖spectralForwardHierarchyTransfer (sigma, tau)
          (canonicalCarrierMellinMode carrier)‖ ^ 2 +
        (20 * canonicalConditionalGreenEnergy carrier +
          canonicalPFNormalizationSeam carrier) := by
  calc
    _ = ‖spectralForwardHierarchyTransfer (sigma, tau)
            (canonicalCarrierMellinMode carrier)‖ ^ 2 +
          ‖canonicalOccurrenceDetail carrier‖ ^ 2 :=
      canonicalFiniteGreenEulerMellin_ledger carrier
    _ = _ := by
      rw [canonicalOccurrenceDetail_energy_eq_conditionalGreen_add_seam]

/-- Vanishing of the explicit residual is exactly the desired finite
same-current Green equality.  No direction is silently built into the carrier
or its legality predicate. -/
theorem canonicalFiniteGreenEulerMellinResidual_eq_zero_iff
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    canonicalFiniteGreenEulerMellinResidual carrier = 0 ↔
      ‖canonicalCarrierMellinMode carrier‖ ^ 2 +
          2 * ‖canonicalCarrierBoundaryMode carrier‖ ^ 2 =
        ‖spectralForwardHierarchyTransfer (sigma, tau)
            (canonicalCarrierMellinMode carrier)‖ ^ 2 +
          ‖canonicalOccurrenceDetail carrier‖ ^ 2 := by
  unfold canonicalFiniteGreenEulerMellinResidual
    canonicalCarrierGreenRadicand
  constructor <;> intro h
  · linarith
  · linarith

end

end NativeCanonicalEulerAnalyticOccurrenceGreen
end AnalyticEEP
end HatHull
end EEPRH
