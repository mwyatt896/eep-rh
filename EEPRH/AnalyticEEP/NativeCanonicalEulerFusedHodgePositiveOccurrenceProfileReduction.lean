import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen

/-!
# Positive occurrence Green pairing reduced to the continuous profile

The fused positive occurrence construction deliberately retains every legal
Hat address.  This file proves that its one finite source/normal pairing is
nevertheless computable on the underlying continuous profile: the stationary
`H` incidence contributes its authenticated square-root probability, while
the common arithmetic-role phase cancels inside the positive CAP metric.

This is a reduction theorem, not a closing theorem.  It contains no Xi-zero,
sign, admission, critical-line, or RH premise.  The next theorem identifies
the resulting positive profile pairing with the integral of the concrete
cross-role CAP Green form.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgePositiveOccurrenceProfileReduction

open MeasureTheory
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeFullThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerFusedHodgeThetaSourceOccurrenceGreen
open NativeArithmeticScaleProfileColligation
open NativeContinuousThetaCAPHilbertCarrier
open NativeEulerMellinCellwiseEmbedding
open NativeHilbertFoldObstruction
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceSystemNode
open NativeProfileFaithfulHatThetaSynthesis
open MetaTile

noncomputable section

local instance legalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-! ## Positive role transport remains unitary occurrence by occurrence -/

/-- Applying the same authenticated role phase to two occurrence profiles
preserves their pairing after both have been promoted to the positive CAP
metric.  This uses only the unit modulus of the local role character. -/
theorem inner_positiveOccurrence_roleTransport
    (left right : ThetaProfileOccurrenceHilbert 0) :
    inner ℂ
        (positiveThetaProfileOccurrence 0
          (thetaProfileArithmeticScaleRoleTransport
            0 .archimedean .boundary left))
        (positiveThetaProfileOccurrence 0
          (thetaProfileArithmeticScaleRoleTransport
            0 .archimedean .boundary right)) =
      inner ℂ
        (positiveThetaProfileOccurrence 0 left)
        (positiveThetaProfileOccurrence 0 right) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro occurrence _
  change
    inner ℂ
        (continuousThetaCAPPositiveEmbedding
          (arithmeticScaleRoleTransportCoefficient
              .archimedean .boundary
              (terminalCAPOccurrence 0 occurrence) • left occurrence))
        (continuousThetaCAPPositiveEmbedding
          (arithmeticScaleRoleTransportCoefficient
              .archimedean .boundary
              (terminalCAPOccurrence 0 occurrence) • right occurrence)) =
      inner ℂ
        (continuousThetaCAPPositiveEmbedding (left occurrence))
        (continuousThetaCAPPositiveEmbedding (right occurrence))
  simp only [map_smul, inner_smul_left, inner_smul_right]
  rw [← mul_assoc, Complex.mul_conj,
    ← Complex.sq_norm,
    norm_arithmeticScaleRoleTransportCoefficient]
  norm_num

/-! ## The stationary source occurrence gives the finite incidence weight -/

/-- Positive-metric analogue of the stationary source/coherent-refinement
pairing.  It is proved directly on the finite occurrence sum, rather than by
using the coefficient-metric adjoint coarsening. -/
theorem inner_positiveOccurrence_refine_sourceSeed
    (profile source : ContinuousThetaCAPCoefficientHilbert) :
    inner ℂ
        (positiveThetaProfileOccurrence 0
          (thetaProfileOccurrenceW 0 (thetaProfileHatJ 0 profile)))
        (positiveThetaProfileOccurrence 0
          (thetaSourceOccurrenceSeed source)) =
      (stationaryHSourceIncidenceCoefficient : ℂ) *
        inner ℂ
          (continuousThetaCAPPositiveEmbedding profile)
          (continuousThetaCAPPositiveEmbedding source) := by
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single thetaSourceOccurrencePatch]
  · simp only [positiveThetaProfileOccurrence]
    change
      inner ℂ
          (continuousThetaCAPPositiveEmbedding
            ((thetaProfileOccurrenceW 0
              (thetaProfileHatJ 0 profile)) thetaSourceOccurrencePatch))
          (continuousThetaCAPPositiveEmbedding
            ((thetaSourceOccurrenceSeed source)
              thetaSourceOccurrencePatch)) = _
    rw [show (thetaSourceOccurrenceSeed source)
        thetaSourceOccurrencePatch = source by
      simp [thetaSourceOccurrenceSeed]]
    rw [show
        (thetaProfileOccurrenceW 0
          (thetaProfileHatJ 0 profile)) thetaSourceOccurrencePatch =
          (Real.sqrt (slotProbability H hSlotZero) : ℂ) • profile by
      change thetaProfileHatRefine 0
          (thetaProfileHatJ 0 profile) thetaSourceOccurrencePatch = _
      rw [thetaProfileHatRefine_apply, thetaSourceOccurrencePatch_address]
      change
        (Real.sqrt (slotProbability H hSlotZero) : ℂ) •
            (thetaProfileHatJ 0 profile) stationaryHLegalPatchOne = _
      have hroot :
          (thetaProfileHatJ 0 profile) stationaryHLegalPatchOne = profile := by
        change
          ((PiLp.single 2 mellinCAPRootPatch profile :
              ThetaProfileHatHilbert 0))
              stationaryHLegalPatchOne = profile
        rw [thetaProfileRootPatch_eq_stationaryHLegalPatchOne]
        simp
      rw [hroot]]
    rw [map_smul, inner_smul_left]
    unfold stationaryHSourceIncidenceCoefficient
    rw [starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  · intro occurrence _ hoccurrence
    have hseed :
        (thetaSourceOccurrenceSeed source) occurrence = 0 := by
      simp [thetaSourceOccurrenceSeed, PiLp.single_apply, hoccurrence]
    change
      inner ℂ
          (continuousThetaCAPPositiveEmbedding
            ((thetaProfileOccurrenceW 0
              (thetaProfileHatJ 0 profile)) occurrence))
          (continuousThetaCAPPositiveEmbedding
            ((thetaSourceOccurrenceSeed source) occurrence)) = 0
    rw [hseed, map_zero, inner_zero_right]
  · simp

/-! ## The fused positive finite correlation on one continuous profile -/

/-- The complete positive occurrence correlation is exactly the positive
continuous-profile correlation times the fixed stationary-H incidence
coefficient.  No occurrence address, chiral channel, or arithmetic role has
been coarsened before this identity is proved. -/
theorem inner_fusedPositiveRoleTransportScaleDefect_crossRoleSourceOccurrence
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) :
    inner ℂ
        (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
        (fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence cutoff) =
      (stationaryHSourceIncidenceCoefficient : ℂ) *
        inner ℂ
          (continuousThetaCAPPositiveEmbedding
            (fusedThetaProfileScaleDefect cutoff a scalar))
          (continuousThetaCAPPositiveEmbedding
            (fusedCrossRoleThetaSourceProfile cutoff)) := by
  unfold fusedPositiveRoleTransportScaleDefect
    fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence
  rw [fusedRoleTransportScaleDefect_eq_transport_uncoloured]
  unfold fusedBoundaryRoleCrossRoleThetaSourceOccurrence
  rw [inner_positiveOccurrence_roleTransport]
  rw [fusedUncolouredThetaScaleDefect_eq_hatJ]
  change
    inner ℂ
        (positiveThetaProfileOccurrence 0
          (thetaProfileOccurrenceW 0
            (thetaProfileHatJ 0
              (fusedThetaProfileScaleDefect cutoff a scalar))))
        (positiveThetaProfileOccurrence 0
          (thetaSourceOccurrenceSeed
            (fusedCrossRoleThetaSourceProfile cutoff))) = _
  exact inner_positiveOccurrence_refine_sourceSeed _ _

/-- Real normal correlation in profile form. -/
theorem fusedPositiveCrossRoleThetaSourceNormalCorrelation_eq_profile
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) :
    fusedPositiveCrossRoleThetaSourceNormalCorrelation cutoff a scalar =
      4 * stationaryHSourceIncidenceCoefficient *
        (inner ℂ
          (continuousThetaCAPPositiveEmbedding
            (fusedThetaProfileScaleDefect cutoff a scalar))
          (continuousThetaCAPPositiveEmbedding
            (fusedCrossRoleThetaSourceProfile cutoff))).re := by
  unfold fusedPositiveCrossRoleThetaSourceNormalCorrelation
  rw [inner_fusedPositiveRoleTransportScaleDefect_crossRoleSourceOccurrence]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

end

end NativeCanonicalEulerFusedHodgePositiveOccurrenceProfileReduction
end AnalyticEEP
end HatHull
end EEPRH
