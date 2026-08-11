import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeSymmetricSourcePositiveMetricBridge

/-!
# Coherent hierarchy transport of the fused symmetric source storage

The symmetric Hodge source is inserted exactly once at the authenticated
stationary-`H` source-memory node.  That node discharges its memory into
orthogonal visible Hat detail.  Every later hierarchy step refines the full
visible state isometrically with empty memory.

This file proves the corresponding finite telescope.  The construction does
not re-inject the theta source at every scale: after the root node the source
is part of the same visible arithmetic--geometry--topology current.  Hence
the outgoing memory tail is identically zero, while the injected positive
energy is retained at every finite depth.

No Xi zero, admission, critical-line statement, desired flux sign, or RH
premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeSymmetricSourceHierarchyTower

open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeCanonicalEulerFusedHodgeSourceChannelDecomposition
open NativeCanonicalEulerFusedHodgeSymmetricSourcePositiveMetricBridge
open NativeCanonicalEulerFusedHodgeSymmetricSourceStorageNode
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceSystemNode
open NativeProfileFaithfulHatThetaSynthesis
open MetaTile

noncomputable section

/-! ## The once-injected coherent visible tower -/

/-- The source-aware visible state after the root storage node, followed by
ordinary profile-faithful Hat refinement at every later depth.  Stage `n`
lives at Hat depth `n + 1` because stage zero is already the output of the
first source node. -/
def fusedSymmetricSourceVisibleTower
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    (stage : ℕ) → ThetaProfileHatHilbert stage.succ
  | 0 => (fusedSymmetricSourceStorageOutput cutoff).visible
  | stage + 1 =>
      thetaProfileHatRefine stage.succ
        (fusedSymmetricSourceVisibleTower cutoff stage)

@[simp]
theorem fusedSymmetricSourceVisibleTower_zero
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedSymmetricSourceVisibleTower cutoff 0 =
      (fusedSymmetricSourceStorageOutput cutoff).visible :=
  rfl

@[simp]
theorem fusedSymmetricSourceVisibleTower_succ
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (stage : ℕ) :
    fusedSymmetricSourceVisibleTower cutoff stage.succ =
      thetaProfileHatRefine stage.succ
        (fusedSymmetricSourceVisibleTower cutoff stage) :=
  rfl

/-- Every later hierarchy step preserves the norm of the complete discharged
source state. -/
theorem norm_fusedSymmetricSourceVisibleTower
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (stage : ℕ) :
    ‖fusedSymmetricSourceVisibleTower cutoff stage‖ =
      ‖(fusedSymmetricSourceStorageOutput cutoff).visible‖ := by
  induction stage with
  | zero => rfl
  | succ stage ih =>
      rw [fusedSymmetricSourceVisibleTower_succ,
        norm_thetaProfileHatRefine, ih]

/-! ## Empty-memory continuation -/

/-- The next hierarchy node receives the already discharged visible state
through legal refinement and no new source memory. -/
def fusedSymmetricSourceContinuationInput
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (stage : ℕ) : ThetaProfileScaleMemoryState stage.succ :=
  ⟨thetaProfileOccurrenceW stage.succ
      (fusedSymmetricSourceVisibleTower cutoff stage), 0⟩

/-- Once the source has entered visible Hat detail, every subsequent fixed
colligation leaves the coherent refinement with empty memory unchanged. -/
theorem fusedSymmetricSourceContinuation_fixed
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (stage : ℕ) :
    thetaProfileScaleMemoryColligation stage.succ
        (fusedSymmetricSourceContinuationInput cutoff stage) =
      fusedSymmetricSourceContinuationInput cutoff stage := by
  exact thetaProfileScaleMemoryColligation_refined_emptyMemory
    stage.succ (fusedSymmetricSourceVisibleTower cutoff stage)

theorem fusedSymmetricSourceContinuation_visible
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (stage : ℕ) :
    (fusedSymmetricSourceContinuationInput cutoff stage).visible =
      fusedSymmetricSourceVisibleTower cutoff stage.succ :=
  rfl

@[simp]
theorem fusedSymmetricSourceContinuation_memory
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (stage : ℕ) :
    (fusedSymmetricSourceContinuationInput cutoff stage).memory = 0 :=
  rfl

/-! ## Exact hierarchy storage potential and finite telescope -/

/-- The actual source-memory potential.  It is present before the root node
and is zero after the authenticated one-time discharge. -/
def fusedSymmetricSourceHierarchyStorage
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (stage : ℕ) : ℝ :=
  if stage = 0 then fusedSymmetricSourceStorageBefore cutoff else 0

@[simp]
theorem fusedSymmetricSourceHierarchyStorage_zero
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedSymmetricSourceHierarchyStorage cutoff 0 =
      fusedSymmetricSourceStorageBefore cutoff := by
  simp [fusedSymmetricSourceHierarchyStorage]

@[simp]
theorem fusedSymmetricSourceHierarchyStorage_succ
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (stage : ℕ) :
    fusedSymmetricSourceHierarchyStorage cutoff stage.succ = 0 := by
  simp [fusedSymmetricSourceHierarchyStorage]

/-- Visible energy gained at the root source node and at every subsequent
coherent refinement step. -/
def fusedSymmetricSourceHierarchyVisibleGain
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ℕ → ℝ
  | 0 => fusedSymmetricSourceVisibleEnergyGain cutoff
  | stage + 1 =>
      ‖fusedSymmetricSourceVisibleTower cutoff stage.succ‖ ^ 2 -
        ‖fusedSymmetricSourceVisibleTower cutoff stage‖ ^ 2

@[simp]
theorem fusedSymmetricSourceHierarchyVisibleGain_zero
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedSymmetricSourceHierarchyVisibleGain cutoff 0 =
      fusedSymmetricSourceVisibleEnergyGain cutoff :=
  rfl

@[simp]
theorem fusedSymmetricSourceHierarchyVisibleGain_succ
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (stage : ℕ) :
    fusedSymmetricSourceHierarchyVisibleGain cutoff stage.succ = 0 := by
  simp only [fusedSymmetricSourceHierarchyVisibleGain]
  rw [norm_fusedSymmetricSourceVisibleTower cutoff stage.succ,
    norm_fusedSymmetricSourceVisibleTower cutoff stage]
  ring

/-- The exact local storage law at every hierarchy stage. -/
theorem fusedSymmetricSourceHierarchyVisibleGain_eq_storageDifference
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (stage : ℕ) :
    fusedSymmetricSourceHierarchyVisibleGain cutoff stage =
      fusedSymmetricSourceHierarchyStorage cutoff stage -
        fusedSymmetricSourceHierarchyStorage cutoff stage.succ := by
  cases stage with
  | zero =>
      rw [fusedSymmetricSourceHierarchyVisibleGain_zero,
        fusedSymmetricSourceHierarchyStorage_zero,
        fusedSymmetricSourceHierarchyStorage_succ,
        sub_zero]
      simpa [fusedSymmetricSourceStorageAfter_eq_zero] using
        fusedSymmetricSourceVisibleEnergyGain_eq_storageDifference cutoff
  | succ stage =>
      simp

theorem fusedSymmetricSourceHierarchyVisibleGain_nonnegative
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (stage : ℕ) :
    0 ≤ fusedSymmetricSourceHierarchyVisibleGain cutoff stage := by
  cases stage with
  | zero => exact fusedSymmetricSourceVisibleEnergyGain_nonnegative cutoff
  | succ stage => simp

/-- Finite summation cancels every internal storage interface. -/
theorem fusedSymmetricSourceHierarchyVisibleGain_telescopes
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) :
    ∑ stage ∈ Finset.range length,
        fusedSymmetricSourceHierarchyVisibleGain cutoff stage =
      fusedSymmetricSourceHierarchyStorage cutoff 0 -
        fusedSymmetricSourceHierarchyStorage cutoff length := by
  simp_rw [fusedSymmetricSourceHierarchyVisibleGain_eq_storageDifference]
  simpa using Finset.sum_range_sub'
    (f := fusedSymmetricSourceHierarchyStorage cutoff) length

/-- Every nonempty finite hierarchy has absorbed exactly the root source
storage and has no outgoing memory tail. -/
theorem fusedSymmetricSourceHierarchyVisibleGain_sum_succ
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) :
    ∑ stage ∈ Finset.range length.succ,
        fusedSymmetricSourceHierarchyVisibleGain cutoff stage =
      fusedSymmetricSourceStorageBefore cutoff := by
  rw [fusedSymmetricSourceHierarchyVisibleGain_telescopes,
    fusedSymmetricSourceHierarchyStorage_zero,
    fusedSymmetricSourceHierarchyStorage_succ, sub_zero]

/-! ## The same telescope in the positive CAP occurrence metric -/

/-- Positive-CAP normalization of the hierarchy storage potential. -/
def fusedSymmetricSourcePositiveHierarchyStorage
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (stage : ℕ) : ℝ :=
  5 * fusedSymmetricSourceHierarchyStorage cutoff stage

/-- The positive-metric local recurrence is the same incidence-derived
storage difference, with the already proved forced factor `5`. -/
theorem five_mul_fusedSymmetricSourceHierarchyVisibleGain_eq_positiveStorageDifference
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (stage : ℕ) :
    5 * fusedSymmetricSourceHierarchyVisibleGain cutoff stage =
      fusedSymmetricSourcePositiveHierarchyStorage cutoff stage -
        fusedSymmetricSourcePositiveHierarchyStorage cutoff stage.succ := by
  rw [fusedSymmetricSourceHierarchyVisibleGain_eq_storageDifference]
  unfold fusedSymmetricSourcePositiveHierarchyStorage
  ring

/-- The positive-CAP finite telescope. -/
theorem five_mul_fusedSymmetricSourceHierarchyVisibleGain_telescopes
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) :
    ∑ stage ∈ Finset.range length,
        5 * fusedSymmetricSourceHierarchyVisibleGain cutoff stage =
      fusedSymmetricSourcePositiveHierarchyStorage cutoff 0 -
        fusedSymmetricSourcePositiveHierarchyStorage cutoff length := by
  simp_rw [
    five_mul_fusedSymmetricSourceHierarchyVisibleGain_eq_positiveStorageDifference]
  simpa using Finset.sum_range_sub'
    (f := fusedSymmetricSourcePositiveHierarchyStorage cutoff) length

/-- In any nonempty hierarchy, the positive storage telescope is exactly the
same positive occurrence energy fixed by stationary-H incidence. -/
theorem five_mul_fusedSymmetricSourceHierarchyVisibleGain_sum_succ_eq_positiveEnergy
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) :
    ∑ stage ∈ Finset.range length.succ,
        5 * fusedSymmetricSourceHierarchyVisibleGain cutoff stage =
      (1 - slotProbability H NativeHilbertFoldObstruction.hSlotZero) *
        fusedSymmetricSourceChannelEnergy cutoff := by
  rw [five_mul_fusedSymmetricSourceHierarchyVisibleGain_telescopes]
  unfold fusedSymmetricSourcePositiveHierarchyStorage
  rw [fusedSymmetricSourceHierarchyStorage_zero,
    fusedSymmetricSourceHierarchyStorage_succ, mul_zero, sub_zero]
  exact five_mul_fusedSymmetricSourceStorageBefore_eq_positiveEnergy cutoff

structure FusedHodgeSymmetricSourceHierarchyTowerCertificate : Prop where
  sourceNode :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      thetaProfileScaleMemoryColligation 0
          (fusedSymmetricSourceStorageInput cutoff) =
        fusedSymmetricSourceStorageOutput cutoff
  continuation :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (stage : ℕ),
      thetaProfileScaleMemoryColligation stage.succ
          (fusedSymmetricSourceContinuationInput cutoff stage) =
        fusedSymmetricSourceContinuationInput cutoff stage
  localStorage :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (stage : ℕ),
      fusedSymmetricSourceHierarchyVisibleGain cutoff stage =
        fusedSymmetricSourceHierarchyStorage cutoff stage -
          fusedSymmetricSourceHierarchyStorage cutoff stage.succ
  finitePositiveTelescope :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (length : ℕ),
      ∑ stage ∈ Finset.range length,
          5 * fusedSymmetricSourceHierarchyVisibleGain cutoff stage =
        fusedSymmetricSourcePositiveHierarchyStorage cutoff 0 -
          fusedSymmetricSourcePositiveHierarchyStorage cutoff length

theorem fusedHodgeSymmetricSourceHierarchyTowerCertificate :
    FusedHodgeSymmetricSourceHierarchyTowerCertificate where
  sourceNode := fusedSymmetricSourceStorageNode_eq
  continuation := fusedSymmetricSourceContinuation_fixed
  localStorage :=
    fusedSymmetricSourceHierarchyVisibleGain_eq_storageDifference
  finitePositiveTelescope :=
    five_mul_fusedSymmetricSourceHierarchyVisibleGain_telescopes

end

end NativeCanonicalEulerFusedHodgeSymmetricSourceHierarchyTower
end AnalyticEEP
end HatHull
end EEPRH
