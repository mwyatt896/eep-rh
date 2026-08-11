import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroEndpointVanishingAuditA9
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelMixedTraceFirewall

/-!
# Gate A10: full-radius affine-source limit feasibility

Gate A9 identifies the exact vector limit required to erase the endpoint
left by the A8 telescope.  This file audits that proposed limit against the
two occurrence tracks already certified by K6.1 and the local-incidence
gate.

The radius-zero cutoff is first normalized without changing any earlier
definition.  The required A9 target is then the completed coherent Duhamel
occurrence itself.  The remainder of the file tests whether the stationary
`H` singleton source sequence can converge strongly to that coherent target.

No full-radius source limit, asymptotic Stokes closure, critical-line law, or
RH statement is assumed here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroFullRadiusSourceLimitA10

open Filter MeasureTheory
open NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61
open NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64
open NativeCanonicalEulerCollaredAPDuhamelGeneratorFeasibilityK60C
open NativeCanonicalEulerCollaredAPDuhamelPhysicalSynthesisK61Obstruction
open NativeCanonicalEulerFusedHodgeDuhamelFiniteCarrier
open NativeCanonicalEulerFusedHodgeDuhamelMixedTraceFirewall
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
open NativeCanonicalEulerFusedHodgeFullThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFusedHodgeRoleTransportGreenAudit
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerFusedHodgeThetaSourceOccurrenceGreen
open NativeCanonicalEulerXiZeroAffineSourceOrbit
open NativeCanonicalEulerXiZeroEndpointVanishingAuditA9
open NativeCanonicalEulerXiZeroMainStokesLocalIncidenceGate
open NativeCanonicalEulerThetaDuhamelEndpointCompletion
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaGraphDomain
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeArithmeticScaleProfileColligation
open NativeFullScaleEulerThetaPencil
open NativeHedenmalmThetaGaugeCandidate
open NativeEulerMellinCrossCarrierFactorization
open NativeEulerMellinCellwiseEmbedding
open NativeFiniteThetaMellinTranslationCovariance
open NativeHilbertFoldObstruction
open NativeProfileFaithfulHatThetaCutoffCompletion
open NativeProfileFaithfulHatThetaSynthesis
open NativeProfileFaithfulHatThetaSourceSystemNode
open NativeThetaProfileLogShift
open NativeThetaProfileScaleGreenAudit
open MetaTile

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 500000

local instance localLegalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-! ## Radius-zero normalization -/

/-- The symmetric radius-zero closed-theta cutoff is null in `L²`. -/
theorem canonicalClosedThetaCutoffProfile_zero
    (alpha : ℂ) (hzero : NativeHedenmalmThetaGaugeCandidate.centeredXiEEP alpha = 0) :
    canonicalClosedThetaCutoffProfile 0 alpha hzero = 0 := by
  apply Lp.ext (μ := volume)
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 :=
    Measure.ae_ne _ 0
  filter_upwards [
    (memLp_two_canonicalClosedThetaCutoffFunction 0 alpha hzero).coeFn_toLp,
    hne] with x hcutoff hx
  rw [show canonicalClosedThetaCutoffProfile 0 alpha hzero x =
      canonicalClosedThetaCutoffFunction 0 alpha x by
    simpa [canonicalClosedThetaCutoffProfile] using hcutoff]
  simp [canonicalClosedThetaCutoffFunction, thetaNaturalCutoffSet, hx]

/-- The actual finite source-erased energy cutoff is also zero at radius
zero. -/
theorem finiteThetaEnergyProfile_zero
    (alpha : ℂ) (hzero : NativeHedenmalmThetaGaugeCandidate.centeredXiEEP alpha = 0) :
    NativeProfileFaithfulHatThetaFiniteIntertwining.finiteThetaEnergyProfile
        0 alpha = 0 := by
  calc
    NativeProfileFaithfulHatThetaFiniteIntertwining.finiteThetaEnergyProfile
          0 alpha =
        canonicalClosedThetaCutoffProfile 0 alpha hzero := by
      simpa using
        finiteThetaEnergyProfile_nat_eq_canonicalCutoff 0 alpha hzero
    _ = 0 := canonicalClosedThetaCutoffProfile_zero alpha hzero

/-- Consequently the finite coefficient-level Duhamel scale defect vanishes
at radius zero. -/
theorem finiteThetaDuhamelScaleDefectProfile_zero
    (alpha : ℂ) (a : ℝ)
    (hzero : NativeHedenmalmThetaGaugeCandidate.centeredXiEEP alpha = 0) :
    finiteThetaDuhamelScaleDefectProfile 0 alpha a = 0 := by
  simp [finiteThetaDuhamelScaleDefectProfile,
    finiteThetaEnergyProfile_zero alpha hzero]

/-- The corresponding positive occurrence defect vanishes at radius zero. -/
theorem canonicalFusedThetaDuhamelFinitePositiveScaleDefect_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau 0 = 0 := by
  unfold canonicalFusedThetaDuhamelFinitePositiveScaleDefect
    fusedPositiveRoleTransportScaleDefect
  rw [fusedRoleTransportScaleDefect_eq_transport_uncoloured,
    fusedUncolouredThetaScaleDefect_eq_hatJ,
    fusedThetaProfileScaleDefect_canonical_eq_duhamelScaleDefect_zeroFree]
  rw [finiteThetaDuhamelScaleDefectProfile_zero
    (centeredSpectralParameter sigma tau)
    NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection.physicalHierarchyLogStep
    (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)]
  simp

/-- The stationary affine source is null at the measure-zero radius-zero
cutoff. -/
theorem canonicalK64PositiveThetaSourceOccurrence_zero
    (sigma tau : ℝ) :
    canonicalK64PositiveThetaSourceOccurrence sigma tau 0 = 0 := by
  have hsource :
      fusedThetaSourceProfile
          (canonicalFusedHodgeThetaCutoffNat sigma tau 0) = 0 := by
    simpa [fusedThetaSourceProfile,
      NativeCanonicalEulerFullHodgeThetaProfileBridge.cutoffThetaSourceProfile,
      canonicalFusedHodgeThetaCutoffNat,
      NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff.toThetaCutoff]
      using thetaKernelSourceCutoffProfile_zero
  have hcross :
      NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen.fusedCrossRoleThetaSourceProfile
          (canonicalFusedHodgeThetaCutoffNat sigma tau 0) = 0 := by
    unfold NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen.fusedCrossRoleThetaSourceProfile
    rw [hsource, map_zero]
  have hseed :
      NativeProfileFaithfulHatThetaSourceSystemNode.thetaSourceOccurrenceSeed
          (0 : ContinuousThetaCAPCoefficientHilbert) = 0 := by
    apply PiLp.ext
    intro occurrence
    simp [NativeProfileFaithfulHatThetaSourceSystemNode.thetaSourceOccurrenceSeed]
  rw [canonicalK64PositiveThetaSourceOccurrence,
    fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence,
    NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen.fusedBoundaryRoleCrossRoleThetaSourceOccurrence,
    hcross, hseed, map_zero, positiveThetaProfileOccurrence_zero]

/-- The radius-zero affine defect in A9 is exactly zero. -/
theorem sourceAwareAffineOccurrenceDefect_radiusZero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) (depth : ℕ) :
    sourceAwareAffineOccurrenceDefect
        (canonicalSourceAwareAffineOrbitCurrent sigma tau 0 depth) = 0 := by
  rw [sourceAwareAffineOccurrenceDefect_canonical,
    canonicalFusedThetaDuhamelFinitePositiveScaleDefect_zero hzero,
    canonicalK64PositiveThetaSourceOccurrence_zero, sub_zero]

/-- Hence the A9-required full-radius source target is not a new affine
vector: it is the completed coherent Duhamel occurrence. -/
theorem a9RequiredAffineSourceLimit_eq_completedInterior
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) (depth : ℕ) :
    a9RequiredAffineSourceLimit hzero depth =
      canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence hzero := by
  simp [a9RequiredAffineSourceLimit,
    sourceAwareAffineOccurrenceDefect_radiusZero hzero depth]

/-! ## The completed coherent target is nonzero -/

/-- Vanishing of the completed Duhamel memory gives the explicit theta mode
the same pointwise scale eigen-equation used by the mixed-trace firewall.
This lemma assumes only that one memory vector vanishes. -/
theorem centeredThetaMode_pointwiseScaleEigen_of_completedMemory_eq_zero
    (alpha : ℂ) (a : ℝ) (hzero : centeredXiEEP alpha = 0)
    (hmemory : completedThetaDuhamelMemoryProfile alpha a hzero = 0)
    (x : ℝ) :
    centeredThetaMode alpha (x - a) =
      centeredThetaLogMellinMultiplier alpha a *
        centeredThetaMode alpha x := by
  have hpointwise := congrFun
    (thetaDuhamelEnergyFiber_eq_zero_of_completedMemory_eq_zero
      alpha a hzero hmemory) x
  rw [thetaDuhamelEnergyFiber_eq_canonicalClosedDefect
      alpha a x hzero] at hpointwise
  have hprojected :=
    congrArg closedThetaEnergyCoefficientProjection hpointwise
  simpa [canonicalClosedThetaCoefficientFunction, sub_eq_zero] using hprojected

/-- At a native Xi zero the completed coefficient-profile Duhamel memory
cannot vanish.  Otherwise the nonzero canonical theta profile would be an
exact scale eigenmode.  Its multiplier would then have unit norm, making the
explicit theta mode norm-periodic along the positive physical Hat step, in
contradiction with its proved upper-tail decay. -/
theorem completedThetaDuhamelMemoryProfile_ne_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    completedThetaDuhamelMemoryProfile
        (centeredSpectralParameter sigma tau)
        physicalHierarchyLogStep
        (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero) ≠ 0 := by
  intro hmemory
  let alpha := centeredSpectralParameter sigma tau
  let hcentered : centeredXiEEP alpha = 0 :=
    centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero
  have hprofile : canonicalThetaCoefficientProfile alpha hcentered ≠ 0 := by
    intro hzeroProfile
    have htower :=
      canonicalThetaProfileHatTower_state_ne_zero alpha hcentered 0
    apply htower
    simpa [canonicalThetaProfileHatTower, thetaProfileHatTowerOf,
      hzeroProfile]
  have heigen :
      thetaProfileLogShift physicalHierarchyLogStep
          (canonicalThetaCoefficientProfile alpha hcentered) =
        centeredThetaLogMellinMultiplier alpha physicalHierarchyLogStep •
          canonicalThetaCoefficientProfile alpha hcentered := by
    rw [completedThetaDuhamelMemoryProfile_eq_scaleDefect] at hmemory
    exact sub_eq_zero.mp hmemory
  have hcritical : sigma = (1 / 2 : ℝ) :=
    sigma_eq_half_of_exactScaleEigenmode
      physicalHierarchyLogStep_ne_zero sigma tau hprofile heigen
  have hmultiplierNorm :
      ‖centeredThetaLogMellinMultiplier
          alpha physicalHierarchyLogStep‖ = 1 := by
    change
      ‖centeredThetaLogMellinMultiplier
          (centeredSpectralParameter sigma tau)
          physicalHierarchyLogStep‖ = 1
    rw [norm_centeredThetaLogMellinMultiplier_physicalHierarchyLogStep,
      hierarchyMultiplier_eq_one_iff_centered]
    exact hcritical
  have hperiodic :
      Function.Periodic (fun x : ℝ => ‖centeredThetaMode alpha x‖)
        physicalHierarchyLogStep := by
    intro x
    have heigenAt :=
      centeredThetaMode_pointwiseScaleEigen_of_completedMemory_eq_zero
        alpha physicalHierarchyLogStep hcentered hmemory
        (x + physicalHierarchyLogStep)
    have hargument :
        x + physicalHierarchyLogStep - physicalHierarchyLogStep = x := by
      ring
    rw [hargument] at heigenAt
    have hnorm := congrArg norm heigenAt
    rw [norm_mul, hmultiplierNorm, one_mul] at hnorm
    exact hnorm.symm
  have htail :=
    centeredThetaMode_tendsto_atTop_of_centeredXi alpha hcentered
  have hzeroMode := centeredThetaMode_eq_zero_of_periodic_of_tendsto
    alpha physicalHierarchyLogStep physicalHierarchyLogStep_pos
    hperiodic htail
  exact centeredThetaMode_ne_zero alpha hzeroMode

/-- The completed coherent occurrence is therefore nonzero at every native
Xi zero. -/
theorem canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence_ne_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence hzero ≠ 0 := by
  intro hoccurrence
  exact completedThetaDuhamelMemoryProfile_ne_zero hzero
    (completedThetaDuhamelMemoryProfile_eq_zero_of_positiveOccurrence_eq_zero
      hzero hoccurrence)

/-! ## The alternate authenticated H-child separates the two tracks -/

/-- Every nonzero coherent K6.1 profile has a nonzero read at the alternate
authenticated stationary-H child. -/
theorem k61CoherentPositiveOccurrenceSynthesis_alternateCoordinate_ne_zero
    {profile : ContinuousThetaCAPCoefficientHilbert}
    (hprofile : profile ≠ 0) :
    (k61CoherentPositiveOccurrenceSynthesis profile)
        k61AlternateContinuousOccurrenceAddress ≠ 0 := by
  have hrefine :
      (thetaProfileHatJ 1 profile)
          k61AlternateContinuousOccurrenceAddress =
        (Real.sqrt (slotProbability H k61AlternateHSlot) : ℂ) • profile := by
    change thetaProfileHatRefine 0
        (thetaProfileHatJ 0 profile)
          k61AlternateContinuousOccurrenceAddress = _
    rw [thetaProfileHatRefine_apply,
      k61AlternateContinuousOccurrenceAddress_legal]
    change
      (Real.sqrt (slotProbability H k61AlternateHSlot) : ℂ) •
          (thetaProfileHatJ 0 profile) stationaryHLegalPatchOne = _
    have hroot :
        (thetaProfileHatJ 0 profile) stationaryHLegalPatchOne = profile := by
      change
        ((PiLp.single 2 mellinCAPRootPatch profile :
            ThetaProfileHatHilbert 0)
          stationaryHLegalPatchOne) = profile
      rw [thetaProfileRootPatch_eq_stationaryHLegalPatchOne]
      simp
    rw [hroot]
  intro hcoordinate
  rw [k61CoherentPositiveOccurrenceSynthesis_apply] at hcoordinate
  change
    continuousThetaCAPPositiveEmbedding
        (arithmeticScaleRoleTransportCoefficient
            .archimedean .boundary
            (terminalCAPOccurrence 0
              k61AlternateContinuousOccurrenceAddress) •
          (thetaProfileHatJ 1 profile)
            k61AlternateContinuousOccurrenceAddress) = 0 at hcoordinate
  rw [hrefine] at hcoordinate
  have hinside :
      arithmeticScaleRoleTransportCoefficient
            .archimedean .boundary
            (terminalCAPOccurrence 0
              k61AlternateContinuousOccurrenceAddress) •
          ((Real.sqrt (slotProbability H k61AlternateHSlot) : ℂ) •
            profile) = 0 := by
    apply continuousThetaCAPPositiveEmbedding_injective
    simpa using hcoordinate
  have hrole :
      arithmeticScaleRoleTransportCoefficient
          .archimedean .boundary
          (terminalCAPOccurrence 0
            k61AlternateContinuousOccurrenceAddress) ≠ 0 := by
    intro hzeroRole
    have hnorm := norm_arithmeticScaleRoleTransportCoefficient
      .archimedean .boundary
      (terminalCAPOccurrence 0 k61AlternateContinuousOccurrenceAddress)
    rw [hzeroRole, norm_zero] at hnorm
    norm_num at hnorm
  have hweight :
      (Real.sqrt (slotProbability H k61AlternateHSlot) : ℂ) ≠ 0 := by
    exact_mod_cast
      (Real.sqrt_pos.2
        (slotProbability_pos H k61AlternateHSlot)).ne'
  have hscaled :
      (arithmeticScaleRoleTransportCoefficient
            .archimedean .boundary
            (terminalCAPOccurrence 0
              k61AlternateContinuousOccurrenceAddress) *
          (Real.sqrt (slotProbability H k61AlternateHSlot) : ℂ)) •
        profile = 0 := by
    simpa only [smul_smul] using hinside
  exact hprofile ((smul_eq_zero.mp hscaled).resolve_left
    (mul_ne_zero hrole hweight))

/-- The coherent completed target has a nonzero alternate-H coordinate. -/
theorem canonicalCompletedInteriorOccurrence_alternateCoordinate_ne_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    (canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence hzero)
        k61AlternateContinuousOccurrenceAddress ≠ 0 := by
  let memory := completedThetaDuhamelMemoryProfile
    (centeredSpectralParameter sigma tau)
    physicalHierarchyLogStep
    (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero)
  have hmemory : memory ≠ 0 :=
    completedThetaDuhamelMemoryProfile_ne_zero hzero
  have halt :=
    k61CoherentPositiveOccurrenceSynthesis_alternateCoordinate_ne_zero
      hmemory
  simpa [memory, canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence,
    canonicalFusedThetaDuhamelCompletedInteriorOccurrence,
    k61CoherentPositiveOccurrenceSynthesis_apply] using halt

/-- Every finite stationary affine source cutoff has zero read at the
alternate authenticated stationary-H child. -/
theorem canonicalK64PositiveThetaSourceOccurrence_alternateCoordinate_zero
    (sigma tau : ℝ) (radius : ℕ) :
    (canonicalK64PositiveThetaSourceOccurrence sigma tau radius)
        k61AlternateContinuousOccurrenceAddress = 0 := by
  unfold canonicalK64PositiveThetaSourceOccurrence
    fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence
    NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen.fusedBoundaryRoleCrossRoleThetaSourceOccurrence
  change
    continuousThetaCAPPositiveEmbedding
        (arithmeticScaleRoleTransportCoefficient
            .archimedean .boundary
            (terminalCAPOccurrence 0
              k61AlternateContinuousOccurrenceAddress) •
          (NativeProfileFaithfulHatThetaSourceSystemNode.thetaSourceOccurrenceSeed _)
            k61AlternateContinuousOccurrenceAddress) = 0
  have hne : k61AlternateContinuousOccurrenceAddress ≠
      thetaSourceOccurrencePatch := by
    simpa [primaryK60CContinuousOccurrenceAddress] using
      k61AlternateContinuousOccurrenceAddress_ne_primary
  rw [show
      (NativeProfileFaithfulHatThetaSourceSystemNode.thetaSourceOccurrenceSeed _)
          k61AlternateContinuousOccurrenceAddress = 0 by
    simp [NativeProfileFaithfulHatThetaSourceSystemNode.thetaSourceOccurrenceSeed,
      hne]]
  simp

/-! ## Gate A10 stop condition -/

/-- The proposed full-radius source sequence cannot converge strongly to the
completed coherent Duhamel occurrence.  Evaluation at the alternate
authenticated H-child is one fixed continuous linear projection: it is zero
on every finite source cutoff and nonzero on the proposed target. -/
theorem not_tendsto_source_to_completedInterior
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    ¬ Tendsto
        (canonicalK64PositiveThetaSourceOccurrence sigma tau)
        atTop
        (nhds
          (canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence
            hzero)) := by
  intro hlimit
  let alternateProjection :
      PositiveThetaProfileOccurrenceHilbert 0 →L[ℂ]
        ContinuousThetaCAPPositiveHilbert :=
    PiLp.proj 2
      (fun _ : hierarchySystem.LegalPatch 2 =>
        ContinuousThetaCAPPositiveHilbert)
      k61AlternateContinuousOccurrenceAddress
  have hprojected :
      Tendsto
        (fun radius : ℕ =>
          alternateProjection
            (canonicalK64PositiveThetaSourceOccurrence
              sigma tau radius))
        atTop
        (nhds
          (alternateProjection
            (canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence
              hzero))) :=
    (alternateProjection.continuous.tendsto _).comp hlimit
  have hprojectedZero :
      Tendsto
        (fun radius : ℕ =>
          alternateProjection
            (canonicalK64PositiveThetaSourceOccurrence
              sigma tau radius))
        atTop
        (nhds (0 : ContinuousThetaCAPPositiveHilbert)) := by
    simpa [alternateProjection,
      canonicalK64PositiveThetaSourceOccurrence_alternateCoordinate_zero]
      using
        (tendsto_const_nhds :
          Tendsto
            (fun _ : ℕ => (0 : ContinuousThetaCAPPositiveHilbert))
            atTop (nhds 0))
  have htargetZero :
      alternateProjection
          (canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence
            hzero) = 0 :=
    tendsto_nhds_unique hprojected hprojectedZero
  exact
    canonicalCompletedInteriorOccurrence_alternateCoordinate_ne_zero hzero
      (by simpa [alternateProjection] using htargetZero)

/-- After the exact radius-zero normalization, the A9-required affine source
limit is therefore impossible at every native Xi zero and every geometric
depth. -/
theorem not_tendsto_source_to_a9RequiredAffineSourceLimit
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) (depth : ℕ) :
    ¬ Tendsto
        (canonicalK64PositiveThetaSourceOccurrence sigma tau)
        atTop
        (nhds (a9RequiredAffineSourceLimit hzero depth)) := by
  rw [a9RequiredAffineSourceLimit_eq_completedInterior hzero depth]
  exact not_tendsto_source_to_completedInterior hzero

/-- Consequently the A8 endpoint difference does not tend to zero.  This is
the exact converse of the Gate A9 equivalence, not an estimate. -/
theorem not_tendsto_a9EndpointDifference_zero
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) (depth : ℕ) :
    ¬ Tendsto
        (fun terminalRadius : ℕ =>
          a9EndpointDifference sigma tau terminalRadius depth)
        atTop (nhds 0) := by
  intro hendpoint
  have hsource :=
    (a9EndpointDifference_tendsto_zero_iff_source_tendsto_required
      hzero depth).mp hendpoint
  exact not_tendsto_source_to_a9RequiredAffineSourceLimit
    hzero depth hsource

end

end NativeCanonicalEulerXiZeroFullRadiusSourceLimitA10
end AnalyticEEP
end HatHull
end EEPRH
