import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeSymmetricSourceStorageNode
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgePositiveOccurrenceProfileReduction

/-!
# Positive-metric identification of the fused symmetric source storage

The finite source-memory recurrence is proved in the native profile-valued
Hat Hilbert carrier, while the terminal Green identity is measured after the
closed positive chiral CAP embedding.  This file proves the exact comparison
for the canonical symmetric theta source.

The numerical factor is not chosen: the CAP embedding

`(x,y) ↦ (x+y,x+y,x,y)`

and the equal lower/upper theta source channels force the factor `5` between
the positive CAP norm and the native two-channel norm.  The stationary-`H`
source address and the arithmetic-role transport preserve that positive
norm.  Hence the one-cell source storage is an explicit fixed multiple of
the positive occurrence energy used by the fused Green block.

No Xi zero, admission, critical-line, or RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeSymmetricSourcePositiveMetricBridge

open MeasureTheory
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgePositiveOccurrenceProfileReduction
open NativeCanonicalEulerFusedHodgePositiveProfileGreenIdentification
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerFusedHodgeSourceChannelDecomposition
open NativeCanonicalEulerFusedHodgeSymmetricSourceStorageNode
open NativeChiralCAPFiberHilbertLift
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCrossRoleBoundaryPort
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceSystemNode
open MetaTile

noncomputable section

local instance legalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-! ## The forced finite-fibre metric factor -/

/-- The rank-four CAP lift has forced metric factor `5` on the diagonal
two-channel subspace. -/
theorem inner_capFiberPositiveEmbedding_equalChannels
    (value : ContinuousThetaRoleFiber) :
    inner ℂ
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (WithLp.toLp 2 ![value, value]))
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (WithLp.toLp 2 ![value, value])) =
      5 * inner ℂ
        (WithLp.toLp 2 ![value, value])
        (WithLp.toLp 2 ![value, value]) := by
  rw [capFiberPositivePairing_eq]
  simp_rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, Fin.sum_univ_three]
  ring

/-- For the canonical equal-channel theta source, the positive CAP metric of
the same-sign cross-role injection is exactly five times its native metric. -/
theorem inner_positive_crossRole_thetaSource_self (x : ℝ) :
    inner ℂ
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (crossRoleSourceInjection (thetaKernelSourceCoefficientFiber x)))
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (crossRoleSourceInjection (thetaKernelSourceCoefficientFiber x))) =
      5 * inner ℂ
        (crossRoleSourceInjection (thetaKernelSourceCoefficientFiber x))
        (crossRoleSourceInjection (thetaKernelSourceCoefficientFiber x)) := by
  let source :=
    crossRoleSourceInjection (thetaKernelSourceCoefficientFiber x)
  let value : ContinuousThetaRoleFiber := WithLp.ofLp source 0
  have hsource :
      source = WithLp.toLp 2 ![value, value] := by
    apply PiLp.ext
    intro channel
    fin_cases channel <;>
      apply PiLp.ext <;>
      intro role <;>
      fin_cases role <;>
      simp [source, value, crossRoleSourceInjection,
        thetaKernelSourceCoefficientFiber,
        thetaKernelSourceRoleFiber]
  change
    inner ℂ (capFiberPositiveEmbedding ContinuousThetaRoleFiber source)
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber source) =
      5 * inner ℂ source source
  rw [hsource]
  exact inner_capFiberPositiveEmbedding_equalChannels value

theorem inner_positive_crossRole_sourceCutoff_self
    (radius x : ℝ) :
    inner ℂ
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (crossRoleSourceInjection
            (thetaKernelSourceCutoffFunction radius x)))
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (crossRoleSourceInjection
            (thetaKernelSourceCutoffFunction radius x))) =
      5 * inner ℂ
        (crossRoleSourceInjection
          (thetaKernelSourceCutoffFunction radius x))
        (crossRoleSourceInjection
          (thetaKernelSourceCutoffFunction radius x)) := by
  by_cases hx : x ∈ Set.Icc (-radius) radius
  · have hcutoff : thetaKernelSourceCutoffFunction radius x =
        thetaKernelSourceCoefficientFiber x := by
      simp [thetaKernelSourceCutoffFunction, hx]
    rw [hcutoff]
    exact inner_positive_crossRole_thetaSource_self x
  · have hcutoff : thetaKernelSourceCutoffFunction radius x = 0 := by
      simp [thetaKernelSourceCutoffFunction, hx]
    rw [hcutoff]
    simp

/-! ## Completed profile and occurrence comparisons -/

/-- The same forced factor after logarithmic `L²` completion. -/
theorem inner_positive_fusedCrossRoleThetaSourceProfile_self
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    inner ℂ
        (continuousThetaCAPPositiveEmbedding
          (fusedCrossRoleThetaSourceProfile cutoff))
        (continuousThetaCAPPositiveEmbedding
          (fusedCrossRoleThetaSourceProfile cutoff)) =
      5 * inner ℂ
        (fusedCrossRoleThetaSourceProfile cutoff)
        (fusedCrossRoleThetaSourceProfile cutoff) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  rw [← MeasureTheory.integral_const_mul]
  apply integral_congr_ae
  filter_upwards [
      continuousThetaCAPPositiveEmbedding_ae
        (fusedCrossRoleThetaSourceProfile cutoff),
      fusedCrossRoleThetaSourceProfile_ae cutoff] with x hpositive hsource
  rw [hpositive, hsource]
  exact inner_positive_crossRole_sourceCutoff_self cutoff.radius x

theorem normSq_positive_fusedCrossRoleThetaSourceProfile
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ‖continuousThetaCAPPositiveEmbedding
        (fusedCrossRoleThetaSourceProfile cutoff)‖ ^ 2 =
      5 * ‖fusedCrossRoleThetaSourceProfile cutoff‖ ^ 2 := by
  have h := inner_positive_fusedCrossRoleThetaSourceProfile_self cutoff
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

/-- A stationary-`H` source seed promoted occurrence by occurrence is the
singleton of the positively embedded source profile. -/
theorem positiveThetaProfileOccurrence_sourceSeed_eq_single
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    positiveThetaProfileOccurrence 0
        (thetaSourceOccurrenceSeed profile) =
      PiLp.single 2 thetaSourceOccurrencePatch
        (continuousThetaCAPPositiveEmbedding profile) := by
  apply PiLp.ext
  intro occurrence
  by_cases hoccurrence : occurrence = thetaSourceOccurrencePatch
  · subst occurrence
    simp [positiveThetaProfileOccurrence, thetaSourceOccurrenceSeed]
  · simp [positiveThetaProfileOccurrence, thetaSourceOccurrenceSeed,
      PiLp.single_apply, hoccurrence]

theorem normSq_positiveThetaProfileOccurrence_sourceSeed
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ‖positiveThetaProfileOccurrence 0
        (thetaSourceOccurrenceSeed profile)‖ ^ 2 =
      ‖continuousThetaCAPPositiveEmbedding profile‖ ^ 2 := by
  rw [positiveThetaProfileOccurrence_sourceSeed_eq_single]
  rw [PiLp.norm_single]

/-- The fixed arithmetic-role transport preserves the positive occurrence
norm of the source seed. -/
theorem normSq_positive_roleTransport_sourceSeed
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    ‖positiveThetaProfileOccurrence 0
        (thetaProfileArithmeticScaleRoleTransport 0
          .archimedean .boundary
          (thetaSourceOccurrenceSeed profile))‖ ^ 2 =
      ‖positiveThetaProfileOccurrence 0
        (thetaSourceOccurrenceSeed profile)‖ ^ 2 := by
  have h := inner_positiveOccurrence_roleTransport
      (thetaSourceOccurrenceSeed profile)
      (thetaSourceOccurrenceSeed profile)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

/-- Exact positive-metric norm of the fused symmetric source occurrence. -/
theorem fusedSymmetricSourceChannelEnergy_eq_five_profile
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedSymmetricSourceChannelEnergy cutoff =
      5 * ‖fusedCrossRoleThetaSourceProfile cutoff‖ ^ 2 := by
  unfold fusedSymmetricSourceChannelEnergy
    fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence
    fusedBoundaryRoleCrossRoleThetaSourceOccurrence
  rw [normSq_positive_roleTransport_sourceSeed]
  rw [normSq_positiveThetaProfileOccurrence_sourceSeed]
  exact normSq_positive_fusedCrossRoleThetaSourceProfile cutoff

/-- The incidence-derived one-cell storage is an explicit fixed multiple of
the positive same-occurrence source energy. -/
theorem five_mul_fusedSymmetricSourceStorageBefore_eq_positiveEnergy
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    5 * fusedSymmetricSourceStorageBefore cutoff =
      (1 - slotProbability H NativeHilbertFoldObstruction.hSlotZero) *
        fusedSymmetricSourceChannelEnergy cutoff := by
  rw [fusedSymmetricSourceStorageBefore_eq_incidence,
    fusedSymmetricSourceChannelEnergy_eq_five_profile]
  ring

structure FusedHodgeSymmetricSourcePositiveMetricCertificate : Prop where
  fibreFactor :
    ∀ x : ℝ,
      inner ℂ
          (capFiberPositiveEmbedding ContinuousThetaRoleFiber
            (crossRoleSourceInjection
              (thetaKernelSourceCoefficientFiber x)))
          (capFiberPositiveEmbedding ContinuousThetaRoleFiber
            (crossRoleSourceInjection
              (thetaKernelSourceCoefficientFiber x))) =
        5 * inner ℂ
          (crossRoleSourceInjection (thetaKernelSourceCoefficientFiber x))
          (crossRoleSourceInjection (thetaKernelSourceCoefficientFiber x))
  occurrenceFactor :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      fusedSymmetricSourceChannelEnergy cutoff =
        5 * ‖fusedCrossRoleThetaSourceProfile cutoff‖ ^ 2
  storageMetricBridge :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      5 * fusedSymmetricSourceStorageBefore cutoff =
        (1 - slotProbability H NativeHilbertFoldObstruction.hSlotZero) *
          fusedSymmetricSourceChannelEnergy cutoff

theorem fusedHodgeSymmetricSourcePositiveMetricCertificate :
    FusedHodgeSymmetricSourcePositiveMetricCertificate where
  fibreFactor := inner_positive_crossRole_thetaSource_self
  occurrenceFactor := fusedSymmetricSourceChannelEnergy_eq_five_profile
  storageMetricBridge :=
    five_mul_fusedSymmetricSourceStorageBefore_eq_positiveEnergy

end

end NativeCanonicalEulerFusedHodgeSymmetricSourcePositiveMetricBridge
end AnalyticEEP
end HatHull
end EEPRH
