import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaScaleMemoryColligation
import EEPRH.AnalyticEEP.NativeHilbertFoldObstruction

/-!
# A finite source-aware profile-faithful Hat system node

The coherent profile tower lies entirely in the visible refinement range, so
its primitive Hat detail is zero.  This file supplies the missing *open-system
placement* without changing the spectral equation: put a complete source
profile at one authenticated branching Hat occurrence, remove its visible
conditional expectation, and use the resulting orthogonal detail as the
memory input of the already proved scale-memory colligation.

The resulting node is fixed, positive, parameter independent, and entirely
incidence derived.  It transfers the source detail into the outgoing
occurrence state, preserves total energy, and leaves the parent readout
unchanged.  The final section states the remaining arithmetic gate exactly:
the canonical theta source must be represented by this input and the
source-separated Euler generator must be the resulting visible output.  No
Xi zero, passivity, critical-line, or RH premise is used below.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaSourceSystemNode

open NativeHilbertFoldObstruction
open NativeContinuousThetaCAPHilbertCarrier
open NativeEulerMellinCellwiseEmbedding
open NativeProfileFaithfulHatThetaSynthesis
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open MetaTile

noncomputable section

local instance legalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-! ## One authenticated source occurrence -/

/-- The published stationary `H` child used as the source inlet. -/
def thetaSourceOccurrencePatch :
    hierarchySystem.LegalPatch 2 :=
  stationaryHLegalPatchTwo

/-- Put a complete continuous CAP profile at one genuine branching Hat
occurrence. -/
def thetaSourceOccurrenceSeed
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ThetaProfileOccurrenceHilbert 0 :=
  PiLp.single 2 thetaSourceOccurrencePatch profile

/-- The source occurrence has the published stationary parent/slot address. -/
theorem thetaSourceOccurrencePatch_address :
    legalPatchSuccEquiv 0 thetaSourceOccurrencePatch =
      ⟨stationaryHLegalPatchOne, hSlotZero⟩ := by
  change
    legalPatchSuccEquiv 0
        ((legalPatchSuccEquiv 0).symm
          ⟨stationaryHLegalPatchOne, hSlotZero⟩) =
      ⟨stationaryHLegalPatchOne, hSlotZero⟩
  exact
    (legalPatchSuccEquiv 0).apply_symm_apply
      ⟨stationaryHLegalPatchOne, hSlotZero⟩

/-- The root profile patch is the stationary `H` parent. -/
theorem thetaProfileRootPatch_eq_stationaryHLegalPatchOne :
    mellinCAPRootPatch = stationaryHLegalPatchOne := by
  rfl

/-- Exact adjoint coarsening of the authenticated source occurrence. -/
theorem thetaProfileOccurrenceP_sourceSeed
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileOccurrenceP 0 (thetaSourceOccurrenceSeed profile) =
      (Real.sqrt (slotProbability H hSlotZero) : ℂ) •
        thetaProfileHatJ 0 profile := by
  apply ext_inner_right ℂ
  intro test
  unfold thetaProfileOccurrenceP
  rw [ContinuousLinearMap.adjoint_inner_left]
  unfold thetaSourceOccurrenceSeed
  rw [PiLp.inner_apply]
  have hsum :
      (∑ patch : hierarchySystem.LegalPatch 2,
        inner ℂ
          ((PiLp.single 2 thetaSourceOccurrencePatch profile :
              ThetaProfileOccurrenceHilbert 0) patch)
          ((thetaProfileOccurrenceWCLM 0) test patch)) =
        inner ℂ profile
          ((thetaProfileOccurrenceWCLM 0) test
            thetaSourceOccurrencePatch) := by
    rw [Finset.sum_eq_single thetaSourceOccurrencePatch]
    · simp [PiLp.single_apply]
    · intro patch _ hpatch
      simp [PiLp.single_apply, hpatch]
    · simp
  rw [hsum]
  change
    inner ℂ profile
        (thetaProfileHatRefine 0 test thetaSourceOccurrencePatch) = _
  rw [thetaProfileHatRefine_apply, thetaSourceOccurrencePatch_address]
  change
    inner ℂ profile
        ((Real.sqrt (slotProbability H hSlotZero) : ℂ) •
          test stationaryHLegalPatchOne) =
      inner ℂ
        ((Real.sqrt (slotProbability H hSlotZero) : ℂ) •
          thetaProfileHatJ 0 profile)
        test
  rw [inner_smul_right, inner_smul_left]
  rw [starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  congr 1
  change
    inner ℂ profile (test stationaryHLegalPatchOne) =
      inner ℂ
        (PiLp.single 2 mellinCAPRootPatch profile) test
  have hroot :
      inner ℂ
          (PiLp.single 2 mellinCAPRootPatch profile :
            ThetaProfileParentHilbert 0)
          test =
        inner ℂ profile (test mellinCAPRootPatch) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single mellinCAPRootPatch]
    · simp
    · intro patch _ hpatch
      simp [hpatch]
    · simp
  rw [hroot, thetaProfileRootPatch_eq_stationaryHLegalPatchOne]

/-- The singleton inlet has exactly the profile's norm. -/
theorem norm_thetaSourceOccurrenceSeed
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ‖thetaSourceOccurrenceSeed profile‖ = ‖profile‖ := by
  unfold thetaSourceOccurrenceSeed
  exact
    PiLp.norm_single
      (β := fun _ : hierarchySystem.LegalPatch 2 =>
        ContinuousThetaCAPCoefficientHilbert)
      2 thetaSourceOccurrencePatch profile

/-- The authenticated source inlet's orthogonal Hat detail. -/
def thetaSourceOccurrenceDetail
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileOccurrenceDetail 0
    (thetaSourceOccurrenceSeed profile)

/-- Exact incidence energy of the source detail. -/
theorem thetaSourceOccurrenceDetail_energy
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ‖thetaSourceOccurrenceDetail profile‖ ^ 2 =
      (1 - slotProbability H hSlotZero) * ‖profile‖ ^ 2 := by
  have henergy :=
    thetaProfileOccurrence_energy 0
      (thetaSourceOccurrenceSeed profile)
  have hseed := norm_thetaSourceOccurrenceSeed profile
  have hvisible :
      ‖thetaProfileOccurrenceVisible 0
          (thetaSourceOccurrenceSeed profile)‖ =
        Real.sqrt (slotProbability H hSlotZero) * ‖profile‖ := by
    unfold thetaProfileOccurrenceVisible
    rw [ContinuousLinearMap.comp_apply,
      thetaProfileOccurrenceP_sourceSeed]
    change
      ‖thetaProfileOccurrenceW 0
          ((Real.sqrt (slotProbability H hSlotZero) : ℂ) •
            thetaProfileHatJ 0 profile)‖ = _
    rw [norm_thetaProfileOccurrenceW, norm_smul,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_thetaProfileHatJ]
  have hsquare :=
    Real.sq_sqrt (slotProbability_pos H hSlotZero).le
  change
    ‖thetaProfileOccurrenceDetail 0
        (thetaSourceOccurrenceSeed profile)‖ ^ 2 = _
  rw [hseed, hvisible] at henergy
  nlinarith

/-- A nonzero profile creates a genuinely nonzero Hat detail inlet. -/
theorem thetaSourceOccurrenceDetail_ne_zero
    {profile : ContinuousThetaCAPCoefficientHilbert}
    (hprofile : profile ≠ 0) :
    thetaSourceOccurrenceDetail profile ≠ 0 := by
  intro hzero
  have hnorm : ‖profile‖ ≠ 0 := norm_ne_zero_iff.mpr hprofile
  have henergy := thetaSourceOccurrenceDetail_energy profile
  rw [hzero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at henergy
  have hprob := hSlotZero_probability_lt_one
  have hnonneg : 0 < 1 - slotProbability H hSlotZero := sub_pos.mpr hprob
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hprofile)]

/-! ## Fixed source-aware system node -/

/-- Input: a coherent visible parent current and the authenticated source
detail stored in the scale-memory port. -/
def thetaSourceSystemNodeInput
    (parent : ThetaProfileParentHilbert 0)
    (sourceProfile : ContinuousThetaCAPCoefficientHilbert) :
    ThetaProfileScaleMemoryState 0 :=
  ⟨thetaProfileOccurrenceW 0 parent,
    thetaSourceOccurrenceDetail sourceProfile⟩

/-- Output after the fixed colligation: the source detail has entered the
visible occurrence carrier and the temporary memory port is empty. -/
def thetaSourceSystemNodeOutput
    (parent : ThetaProfileParentHilbert 0)
    (sourceProfile : ContinuousThetaCAPCoefficientHilbert) :
    ThetaProfileScaleMemoryState 0 :=
  ⟨thetaProfileOccurrenceW 0 parent +
      thetaSourceOccurrenceDetail sourceProfile,
    0⟩

/-- Exact finite source-aware system-node equation. -/
theorem thetaSourceSystemNode_eq
    (parent : ThetaProfileParentHilbert 0)
    (sourceProfile : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileScaleMemoryColligation 0
        (thetaSourceSystemNodeInput parent sourceProfile) =
      thetaSourceSystemNodeOutput parent sourceProfile := by
  exact
    thetaProfileScaleMemoryColligation_routes_detail 0 parent
      (thetaSourceOccurrenceSeed sourceProfile)

/-- The source-aware node is exactly positive-energy lossless. -/
theorem thetaSourceSystemNode_energy
    (parent : ThetaProfileParentHilbert 0)
    (sourceProfile : ContinuousThetaCAPCoefficientHilbert) :
    ThetaProfileScaleMemoryState.energy
        (thetaSourceSystemNodeOutput parent sourceProfile) =
      ThetaProfileScaleMemoryState.energy
        (thetaSourceSystemNodeInput parent sourceProfile) := by
  rw [← thetaSourceSystemNode_eq]
  exact thetaProfileScaleMemoryColligation_energy 0 _

/-- The output's parent readout is unchanged: source energy occupies only
authenticated child detail. -/
theorem thetaSourceSystemNodeOutput_coarsening
    (parent : ThetaProfileParentHilbert 0)
    (sourceProfile : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileOccurrenceP 0
        (thetaSourceSystemNodeOutput parent sourceProfile).visible =
      parent := by
  change
    thetaProfileOccurrenceP 0
      (thetaProfileOccurrenceW 0 parent +
        thetaSourceOccurrenceDetail sourceProfile) = parent
  rw [map_add, thetaProfileOccurrenceP_W]
  simp [thetaSourceOccurrenceDetail]

/-- If the visible output of the source-aware node were also a scalar
multiple of the coherently refined parent, then its parent readout would
already have to obey the same scalar equation.  This is the exact separation
between source-detail routing and spectral multiplication. -/
theorem thetaSourceSystemNodeOutput_visible_eq_scaled_refinement_implies
    (parent : ThetaProfileParentHilbert 0)
    (sourceProfile : ContinuousThetaCAPCoefficientHilbert)
    (scalar : ℂ)
    (hscaled :
      (thetaSourceSystemNodeOutput parent sourceProfile).visible =
        scalar • thetaProfileOccurrenceW 0 parent) :
    parent = scalar • parent := by
  have hcoarse := congrArg (thetaProfileOccurrenceP 0) hscaled
  rw [thetaSourceSystemNodeOutput_coarsening,
    map_smul, thetaProfileOccurrenceP_W] at hcoarse
  exact hcoarse

/-- A nonzero parent cannot be turned into a genuinely different scalar
multiple by this fixed source-detail router.  In particular, the node is an
energy-preserving source port, not by itself the full Euler spectral
generator. -/
theorem thetaSourceSystemNodeOutput_visible_ne_scaled_refinement
    {parent : ThetaProfileParentHilbert 0}
    (hparent : parent ≠ 0)
    (sourceProfile : ContinuousThetaCAPCoefficientHilbert)
    {scalar : ℂ} (hscalar : scalar ≠ 1) :
    (thetaSourceSystemNodeOutput parent sourceProfile).visible ≠
      scalar • thetaProfileOccurrenceW 0 parent := by
  intro hscaled
  have hfixed : parent = scalar • parent :=
    thetaSourceSystemNodeOutput_visible_eq_scaled_refinement_implies
      parent sourceProfile scalar hscaled
  have hzero : (1 - scalar) • parent = 0 := by
    rw [sub_smul, one_smul, ← hfixed]
    exact sub_self parent
  rcases smul_eq_zero.mp hzero with hcoeff | hparentZero
  · exact (sub_ne_zero.mpr (Ne.symm hscalar)) hcoeff
  · exact hparent hparentZero

/-- Its full output detail is exactly the authenticated source detail. -/
theorem thetaSourceSystemNodeOutput_detail
    (parent : ThetaProfileParentHilbert 0)
    (sourceProfile : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileOccurrenceDetail 0
        (thetaSourceSystemNodeOutput parent sourceProfile).visible =
      thetaSourceOccurrenceDetail sourceProfile := by
  change
    thetaProfileOccurrenceDetail 0
      (thetaProfileOccurrenceW 0 parent +
        thetaSourceOccurrenceDetail sourceProfile) = _
  rw [thetaProfileOccurrenceDetail_add,
    thetaProfileOccurrenceDetail_refined]
  unfold thetaSourceOccurrenceDetail
  rw [thetaProfileOccurrenceDetail_idempotent, zero_add]

/-- Fully expanded positive ledger of the finite node. -/
theorem thetaSourceSystemNode_energy_explicit
    (parent : ThetaProfileParentHilbert 0)
    (sourceProfile : ContinuousThetaCAPCoefficientHilbert) :
    ‖(thetaSourceSystemNodeOutput parent sourceProfile).visible‖ ^ 2 =
      ‖parent‖ ^ 2 +
        (1 - slotProbability H hSlotZero) * ‖sourceProfile‖ ^ 2 := by
  have henergy := thetaSourceSystemNode_energy parent sourceProfile
  simp [thetaSourceSystemNodeOutput, thetaSourceSystemNodeInput,
    ThetaProfileScaleMemoryState.energy,
    norm_thetaProfileOccurrenceW,
    thetaSourceOccurrenceDetail_energy] at henergy
  exact henergy

end

end NativeProfileFaithfulHatThetaSourceSystemNode
end AnalyticEEP
end HatHull
end EEPRH
