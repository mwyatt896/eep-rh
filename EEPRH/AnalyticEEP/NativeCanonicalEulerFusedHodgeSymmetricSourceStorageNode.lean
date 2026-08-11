import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeSourceChannelDecomposition
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeProfileNormal

/-!
# Symmetric source storage on the fused Euler/Hat carrier

The same-sign Hodge source channel has already been separated from the
opposite-sign Xi exterior channel.  This file places that symmetric source
in the authenticated stationary-`H` source-memory colligation, with the
complete fused theta profile as the visible parent.

The result is an exact finite storage recurrence on one and the same
arithmetic--geometry--topology cutoff:

`visible energy gained = source-memory energy discharged`.

This is stronger than naming a positive source norm "storage": the equality
is derived from the fixed, parameter-independent Hat system node.  It is
also deliberately weaker than the final Hodge--Green--Stokes theorem.  No
claim is made here that the visible gain is the terminal Fold normal or that
the recurrence already telescopes along the completed hierarchy.

No Xi zero, admission, critical-line, or RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeSymmetricSourceStorageNode

open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeCanonicalEulerFusedHodgeSourceChannelDecomposition
open NativeHilbertFoldObstruction
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceSystemNode
open MetaTile

noncomputable section

/-! ## The fused same-current system node -/

/-- The complete fused theta/Hat parent together with the complementary
same-sign cross-role theta source in the authenticated memory inlet. -/
def fusedSymmetricSourceStorageInput
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileScaleMemoryState 0 :=
  thetaSourceSystemNodeInput
    (fusedThetaProfileHatState cutoff)
    (fusedCrossRoleThetaSourceProfile cutoff)

/-- The output of the same fixed source-memory node. -/
def fusedSymmetricSourceStorageOutput
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileScaleMemoryState 0 :=
  thetaSourceSystemNodeOutput
    (fusedThetaProfileHatState cutoff)
    (fusedCrossRoleThetaSourceProfile cutoff)

/-- Exact one-cell source-companion equation on the fused cutoff. -/
theorem fusedSymmetricSourceStorageNode_eq
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    thetaProfileScaleMemoryColligation 0
        (fusedSymmetricSourceStorageInput cutoff) =
      fusedSymmetricSourceStorageOutput cutoff := by
  exact thetaSourceSystemNode_eq
    (fusedThetaProfileHatState cutoff)
    (fusedCrossRoleThetaSourceProfile cutoff)

/-- The system node preserves the full visible-plus-memory energy. -/
theorem fusedSymmetricSourceStorageNode_energy
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileScaleMemoryState.energy
        (fusedSymmetricSourceStorageOutput cutoff) =
      ThetaProfileScaleMemoryState.energy
        (fusedSymmetricSourceStorageInput cutoff) := by
  exact thetaSourceSystemNode_energy
    (fusedThetaProfileHatState cutoff)
    (fusedCrossRoleThetaSourceProfile cutoff)

/-- The source return remains in authenticated child detail, so parent
coarsening recovers the same complete fused theta/Hat state. -/
theorem fusedSymmetricSourceStorageOutput_coarsening
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    thetaProfileOccurrenceP 0
        (fusedSymmetricSourceStorageOutput cutoff).visible =
      fusedThetaProfileHatState cutoff := by
  exact thetaSourceSystemNodeOutput_coarsening
    (fusedThetaProfileHatState cutoff)
    (fusedCrossRoleThetaSourceProfile cutoff)

/-! ## The finite storage recurrence -/

/-- Positive source-memory energy before the finite node. -/
def fusedSymmetricSourceStorageBefore
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  ‖(fusedSymmetricSourceStorageInput cutoff).memory‖ ^ 2

/-- Positive source-memory energy after the finite node. -/
def fusedSymmetricSourceStorageAfter
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  ‖(fusedSymmetricSourceStorageOutput cutoff).memory‖ ^ 2

/-- Visible energy transferred through the finite node. -/
def fusedSymmetricSourceVisibleEnergyGain
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  ‖(fusedSymmetricSourceStorageOutput cutoff).visible‖ ^ 2 -
    ‖(fusedSymmetricSourceStorageInput cutoff).visible‖ ^ 2

theorem fusedSymmetricSourceStorageBefore_nonnegative
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    0 ≤ fusedSymmetricSourceStorageBefore cutoff := by
  exact sq_nonneg _

theorem fusedSymmetricSourceStorageAfter_eq_zero
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedSymmetricSourceStorageAfter cutoff = 0 := by
  simp [fusedSymmetricSourceStorageAfter,
    fusedSymmetricSourceStorageOutput, thetaSourceSystemNodeOutput]

/-- The storage entering the node is the actual stationary-`H` orthogonal
detail of the fused symmetric source, not a freely selected scalar. -/
theorem fusedSymmetricSourceStorageBefore_eq_detail
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedSymmetricSourceStorageBefore cutoff =
      ‖thetaSourceOccurrenceDetail
        (fusedCrossRoleThetaSourceProfile cutoff)‖ ^ 2 := by
  rfl

/-- Exact finite incidence formula for the stored source energy. -/
theorem fusedSymmetricSourceStorageBefore_eq_incidence
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedSymmetricSourceStorageBefore cutoff =
      (1 - slotProbability H NativeHilbertFoldObstruction.hSlotZero) *
        ‖fusedCrossRoleThetaSourceProfile cutoff‖ ^ 2 := by
  rw [fusedSymmetricSourceStorageBefore_eq_detail]
  exact thetaSourceOccurrenceDetail_energy
    (fusedCrossRoleThetaSourceProfile cutoff)

/-- The finite source row is a genuine storage difference: visible energy
gained by the occurrence carrier is exactly memory energy discharged by the
source companion. -/
theorem fusedSymmetricSourceVisibleEnergyGain_eq_storageDifference
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedSymmetricSourceVisibleEnergyGain cutoff =
      fusedSymmetricSourceStorageBefore cutoff -
        fusedSymmetricSourceStorageAfter cutoff := by
  have henergy := fusedSymmetricSourceStorageNode_energy cutoff
  unfold ThetaProfileScaleMemoryState.energy at henergy
  unfold fusedSymmetricSourceVisibleEnergyGain
    fusedSymmetricSourceStorageBefore
    fusedSymmetricSourceStorageAfter
  linarith

/-- Expanded finite recurrence derived from primitive stationary-`H`
incidence. -/
theorem fusedSymmetricSourceVisibleEnergyGain_eq_incidence
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedSymmetricSourceVisibleEnergyGain cutoff =
      (1 - slotProbability H NativeHilbertFoldObstruction.hSlotZero) *
        ‖fusedCrossRoleThetaSourceProfile cutoff‖ ^ 2 := by
  rw [fusedSymmetricSourceVisibleEnergyGain_eq_storageDifference,
    fusedSymmetricSourceStorageAfter_eq_zero,
    fusedSymmetricSourceStorageBefore_eq_incidence, sub_zero]

theorem fusedSymmetricSourceVisibleEnergyGain_nonnegative
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    0 ≤ fusedSymmetricSourceVisibleEnergyGain cutoff := by
  rw [fusedSymmetricSourceVisibleEnergyGain_eq_storageDifference,
    fusedSymmetricSourceStorageAfter_eq_zero, sub_zero]
  exact fusedSymmetricSourceStorageBefore_nonnegative cutoff

structure FusedHodgeSymmetricSourceStorageCertificate : Prop where
  nodeEquation :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      thetaProfileScaleMemoryColligation 0
          (fusedSymmetricSourceStorageInput cutoff) =
        fusedSymmetricSourceStorageOutput cutoff
  lossless :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      ThetaProfileScaleMemoryState.energy
          (fusedSymmetricSourceStorageOutput cutoff) =
        ThetaProfileScaleMemoryState.energy
          (fusedSymmetricSourceStorageInput cutoff)
  storageRecurrence :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      fusedSymmetricSourceVisibleEnergyGain cutoff =
        fusedSymmetricSourceStorageBefore cutoff -
          fusedSymmetricSourceStorageAfter cutoff
  incidenceFormula :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      fusedSymmetricSourceStorageBefore cutoff =
        (1 - slotProbability H NativeHilbertFoldObstruction.hSlotZero) *
          ‖fusedCrossRoleThetaSourceProfile cutoff‖ ^ 2
  positiveGain :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      0 ≤ fusedSymmetricSourceVisibleEnergyGain cutoff

theorem fusedHodgeSymmetricSourceStorageCertificate :
    FusedHodgeSymmetricSourceStorageCertificate where
  nodeEquation := fusedSymmetricSourceStorageNode_eq
  lossless := fusedSymmetricSourceStorageNode_energy
  storageRecurrence :=
    fusedSymmetricSourceVisibleEnergyGain_eq_storageDifference
  incidenceFormula := fusedSymmetricSourceStorageBefore_eq_incidence
  positiveGain := fusedSymmetricSourceVisibleEnergyGain_nonnegative

end

end NativeCanonicalEulerFusedHodgeSymmetricSourceStorageNode
end AnalyticEEP
end HatHull
end EEPRH
