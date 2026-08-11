import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroOrientedSeamEndpointReduction
import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61

/-!
# Local feasibility gate for the Xi-zero main Stokes gap

The endpoint reduction leaves one non-endpoint comparison between the
profile-valued Fold flux and the source-aware Duhamel occurrence norm.  This
file performs the requested root/first-step feasibility check before any
telescoping theorem is attempted.

Two independent facts are exposed.

* The index of `canonicalXiZeroMainStokesGap` is the analytic cutoff radius.
  The collared AP orbit has a second, independent topological-depth index.
  Merely changing that depth from zero to one therefore produces no boundary
  coboundary term.
* The coherent K6.1 Duhamel range is obtained by refining a complete profile
  through every legal child occurrence.  The affine K6.4 source is instead a
  singleton stationary-`H` source seed.  A nonzero such seed cannot belong to
  the coherent refined range: its alternate legal `H` child is zero, whereas
  every nonzero coherent refined profile has a nonzero value there.

Thus the proposed local identity cannot yet be evaluated as one 180-face
coordinate ledger.  An authenticated map placing the affine source in the
same coherent collared orbit as the Duhamel defect is required first.  No
Stokes closure, passivity, critical-line law, or RH statement is assumed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroMainStokesLocalIncidenceGate

open MeasureTheory Set
open NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61
open NativeCanonicalEulerCollaredAPDuhamelGeneratorFeasibilityK60C
open NativeCanonicalEulerCollaredAPDuhamelPhysicalSynthesisK61Obstruction
open NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgePositiveProfileGreenIdentification
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerXiZeroOrientedSeamEndpointReduction
open NativeCompletedXiEEP
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCrossRoleBoundaryPort
open NativeCriticalStripDependency
open NativeArithmeticScaleProfileColligation
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerMellinCellwiseEmbedding
open NativeFullScaleEulerThetaPencil
open NativeHilbertFoldObstruction
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeProfileFaithfulHatThetaSourceSystemNode
open NativeProfileFaithfulHatThetaCutoffCompletion
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeProfileFaithfulHatThetaSynthesis
open MetaTile

noncomputable section

/-! ## The two clocks must remain separate -/

/-- The same analytic-radius gap viewed at an independently chosen collared
AP depth.  The second index is deliberately explicit. -/
def canonicalXiZeroMainStokesGapAt
    {sigma tau : ℝ} (radius _collaredDepth : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) : ℝ :=
  canonicalXiZeroMainStokesGap radius hzero

/-- Topological refinement alone does not change the analytic-radius gap. -/
theorem canonicalXiZeroMainStokesGapAt_depth_independent
    {sigma tau : ℝ} (radius leftDepth rightDepth : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    canonicalXiZeroMainStokesGapAt radius leftDepth hzero =
      canonicalXiZeroMainStokesGapAt radius rightDepth hzero :=
  rfl

/-- In particular, the requested collared root-to-first-depth comparison is
identically constant; it does not manufacture a telescoping remainder. -/
theorem canonicalXiZeroMainStokesGapAt_root_eq_firstDepth
    {sigma tau : ℝ} (radius : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    canonicalXiZeroMainStokesGapAt radius 0 hzero =
      canonicalXiZeroMainStokesGapAt radius 1 hzero :=
  rfl

/-! ## Exact analytic-radius normal forms at zero and one -/

theorem canonicalXiZeroMainStokesGap_zero_normalForm
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    canonicalXiZeroMainStokesGap 0 hzero =
      2 * hierarchyMultiplier (sigma, tau) *
          (1 - hierarchyMultiplier (sigma, tau)) *
          ‖thetaProfileHatJ 0
            (canonicalClosedThetaCutoffProfile 0
              (NativeCenteredThetaGaugePencil.centeredSpectralParameter
                sigma tau)
              (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero))‖ ^ 2 -
        2 * ‖canonicalXiZeroInteriorSourceDefect 0 hzero‖ ^ 2 := by
  unfold canonicalXiZeroMainStokesGap
  rw [signedGreenFlux_fusedThetaProfileScalePort]
  rw [fusedThetaProfileHatState_nat_eq_canonicalCutoff 0 hzero]

theorem canonicalXiZeroMainStokesGap_one_normalForm
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    canonicalXiZeroMainStokesGap 1 hzero =
      2 * hierarchyMultiplier (sigma, tau) *
          (1 - hierarchyMultiplier (sigma, tau)) *
          ‖thetaProfileHatJ 0
            (canonicalClosedThetaCutoffProfile 1
              (NativeCenteredThetaGaugePencil.centeredSpectralParameter
                sigma tau)
              (centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero))‖ ^ 2 -
        2 * ‖canonicalXiZeroInteriorSourceDefect 1 hzero‖ ^ 2 := by
  unfold canonicalXiZeroMainStokesGap
  rw [signedGreenFlux_fusedThetaProfileScalePort]
  rw [fusedThetaProfileHatState_nat_eq_canonicalCutoff 1 hzero]

/-! ## The affine source is not in the coherent refined occurrence range -/

/-! ### The actual cross-role source is nonzero at every positive radius -/

/-- Recover the source coordinate from the visible coordinate written by the
cross-role injection.  This is a fixed finite-fibre map; it uses no spectral
parameter and no choice of basis beyond the authenticated CAP role
coordinates. -/
def crossRoleSourceRecovery :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPCoefficientFiber where
  toFun := fun state => WithLp.toLp 2 ![
    WithLp.toLp 2 ![
      0,
      -Complex.I * WithLp.ofLp (WithLp.ofLp state 0) 0,
      0],
    WithLp.toLp 2 ![
      0,
      -Complex.I * WithLp.ofLp (WithLp.ofLp state 1) 0,
      0]]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro channel
    fin_cases channel <;>
      apply PiLp.ext <;>
      intro role <;>
      fin_cases role <;> simp <;> ring
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro channel
    fin_cases channel <;>
      apply PiLp.ext <;>
      intro role <;>
      fin_cases role <;> simp <;> ring

@[simp]
theorem crossRoleSourceRecovery_injection_thetaKernelSourceCoefficientFiber
    (x : ℝ) :
    crossRoleSourceRecovery
        (crossRoleSourceInjection
          (thetaKernelSourceCoefficientFiber x)) =
      thetaKernelSourceCoefficientFiber x := by
  apply PiLp.ext
  intro channel
  apply PiLp.ext
  intro role
  fin_cases channel <;>
    fin_cases role <;>
    simp [crossRoleSourceRecovery, crossRoleSourceInjection,
      thetaKernelSourceCoefficientFiber, thetaKernelSourceRoleFiber]
  all_goals rw [← mul_assoc, Complex.I_mul_I]
  all_goals ring

/-- The same recovery identity holds for the explicit compactly supported
theta-source representative. -/
@[simp]
theorem crossRoleSourceRecovery_injection_thetaKernelSourceCutoffFunction
    (radius x : ℝ) :
    crossRoleSourceRecovery
        (crossRoleSourceInjection
          (thetaKernelSourceCutoffFunction radius x)) =
      thetaKernelSourceCutoffFunction radius x := by
  by_cases hx : x ∈ Set.Icc (-radius) radius
  · simp [thetaKernelSourceCutoffFunction, hx]
  · simp [thetaKernelSourceCutoffFunction, hx]

/-- Bounded profile-level recovery of the source coordinate. -/
def crossRoleSourceRecoveryCLM :
    ContinuousThetaCAPCoefficientFiber →L[ℂ]
      ContinuousThetaCAPCoefficientFiber :=
  LinearMap.toContinuousLinearMap crossRoleSourceRecovery

def crossRoleSourceRecoveryProfileCLM :
    ContinuousThetaCAPCoefficientHilbert →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  crossRoleSourceRecoveryCLM.compLpL 2 MeasureTheory.volume

theorem crossRoleSourceRecoveryProfileCLM_ae
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    crossRoleSourceRecoveryProfileCLM profile =ᵐ[MeasureTheory.volume]
      fun x ↦ crossRoleSourceRecovery (profile x) :=
  ContinuousLinearMap.coeFn_compLpL _ _

/-- On the canonical source family, recovery is a genuine left inverse to
the cross-role injection. -/
theorem crossRoleSourceRecoveryProfileCLM_fusedCrossRoleThetaSourceProfile
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    crossRoleSourceRecoveryProfileCLM
        (fusedCrossRoleThetaSourceProfile cutoff) =
      fusedThetaSourceProfile cutoff := by
  apply Lp.ext (μ := MeasureTheory.volume)
  filter_upwards [
      crossRoleSourceRecoveryProfileCLM_ae
        (fusedCrossRoleThetaSourceProfile cutoff),
      fusedCrossRoleThetaSourceProfile_ae cutoff,
      fusedThetaSourceProfile_ae cutoff] with x hrecover hcross hsource
  rw [hrecover, hcross, hsource]
  exact
    crossRoleSourceRecovery_injection_thetaKernelSourceCutoffFunction
      cutoff.radius x

/-- Therefore the authenticated cross-role source is nonzero at every
positive cutoff radius. -/
theorem fusedCrossRoleThetaSourceProfile_ne_zero_of_radius_pos
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (hradius : 0 < cutoff.radius) :
    fusedCrossRoleThetaSourceProfile cutoff ≠ 0 := by
  intro hzero
  have hrecovered := congrArg crossRoleSourceRecoveryProfileCLM hzero
  rw [map_zero,
    crossRoleSourceRecoveryProfileCLM_fusedCrossRoleThetaSourceProfile]
      at hrecovered
  exact
    (thetaKernelSourceCutoffProfile_ne_zero
      (radius := cutoff.toThetaCutoff.radius) (by
        simpa [FusedHodgeThetaCutoff.toThetaCutoff] using hradius)) (by
      simpa [fusedThetaSourceProfile, cutoffThetaSourceProfile] using
        hrecovered)

/-- The radius-zero source cutoff is supported on a null singleton and hence
is the zero `L²` profile. -/
theorem thetaKernelSourceCutoffProfile_zero :
    thetaKernelSourceCutoffProfile 0 = 0 := by
  apply Lp.ext (μ := MeasureTheory.volume)
  have hne : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      x ≠ 0 := MeasureTheory.Measure.ae_ne _ 0
  filter_upwards [thetaKernelSourceCutoffProfile_ae 0, hne] with x hsource hx
  rw [hsource]
  simp [thetaKernelSourceCutoffFunction, hx]

local instance localLegalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-- A nonzero singleton source seed cannot be the coherent refinement of a
complete coefficient profile.  The proof reads the alternate legal H child
and then the authenticated source child. -/
theorem positiveRoleTransportSourceSeed_not_mem_coherentRange
    (source : ContinuousThetaCAPCoefficientHilbert)
    (hsource : source ≠ 0) :
    positiveThetaProfileOccurrence 0
        (thetaProfileArithmeticScaleRoleTransport
          0 .archimedean .boundary
          (thetaSourceOccurrenceSeed source)) ∉
      Set.range k61CoherentPositiveOccurrenceSynthesis := by
  rintro ⟨profile, heq⟩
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
  have halt := congrArg
    (fun state : PositiveThetaProfileOccurrenceHilbert 0 =>
      state k61AlternateContinuousOccurrenceAddress) heq
  rw [k61CoherentPositiveOccurrenceSynthesis_apply] at halt
  change
    continuousThetaCAPPositiveEmbedding
        (arithmeticScaleRoleTransportCoefficient
            .archimedean .boundary
            (terminalCAPOccurrence 0
              k61AlternateContinuousOccurrenceAddress) •
          (thetaProfileHatJ 1 profile)
            k61AlternateContinuousOccurrenceAddress) =
      continuousThetaCAPPositiveEmbedding
        (arithmeticScaleRoleTransportCoefficient
            .archimedean .boundary
            (terminalCAPOccurrence 0
              k61AlternateContinuousOccurrenceAddress) •
          (thetaSourceOccurrenceSeed source)
            k61AlternateContinuousOccurrenceAddress) at halt
  rw [hrefine] at halt
  have hseed :
      (thetaSourceOccurrenceSeed source)
          k61AlternateContinuousOccurrenceAddress = 0 := by
    have hne : k61AlternateContinuousOccurrenceAddress ≠
        thetaSourceOccurrencePatch := by
      simpa [primaryK60CContinuousOccurrenceAddress] using
        k61AlternateContinuousOccurrenceAddress_ne_primary
    simp [thetaSourceOccurrenceSeed, hne]
  rw [hseed, smul_zero, map_zero] at halt
  have hinside :
      arithmeticScaleRoleTransportCoefficient
            .archimedean .boundary
            (terminalCAPOccurrence 0
              k61AlternateContinuousOccurrenceAddress) •
          ((Real.sqrt (slotProbability H k61AlternateHSlot) : ℂ) •
            profile) = 0 := by
    apply continuousThetaCAPPositiveEmbedding_injective
    simpa using halt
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
  have hprofile : profile = 0 := by
    have hscaled :
        (arithmeticScaleRoleTransportCoefficient
              .archimedean .boundary
              (terminalCAPOccurrence 0
                k61AlternateContinuousOccurrenceAddress) *
            (Real.sqrt (slotProbability H k61AlternateHSlot) : ℂ)) •
          profile = 0 := by
      simpa only [smul_smul] using hinside
    exact (smul_eq_zero.mp hscaled).resolve_left
      (mul_ne_zero hrole hweight)
  have hwhole :
      positiveThetaProfileOccurrence 0
          (thetaProfileArithmeticScaleRoleTransport
            0 .archimedean .boundary
            (thetaSourceOccurrenceSeed source)) = 0 := by
    calc
      _ = k61CoherentPositiveOccurrenceSynthesis profile := heq.symm
      _ = k61CoherentPositiveOccurrenceSynthesis 0 := by rw [hprofile]
      _ = 0 := map_zero _
  have hprimary := congrArg
    (fun state : PositiveThetaProfileOccurrenceHilbert 0 =>
      state primaryK60CContinuousOccurrenceAddress) hwhole
  change
    continuousThetaCAPPositiveEmbedding
        ((thetaProfileArithmeticScaleRoleTransport
          0 .archimedean .boundary
          (thetaSourceOccurrenceSeed source))
            primaryK60CContinuousOccurrenceAddress) = 0 at hprimary
  change
    continuousThetaCAPPositiveEmbedding
        (arithmeticScaleRoleTransportCoefficient
            .archimedean .boundary
            (terminalCAPOccurrence 0
              primaryK60CContinuousOccurrenceAddress) •
          (thetaSourceOccurrenceSeed source)
            primaryK60CContinuousOccurrenceAddress) = 0 at hprimary
  have hsourceCoordinate :
      (thetaSourceOccurrenceSeed source)
          primaryK60CContinuousOccurrenceAddress = source := by
    simp [thetaSourceOccurrenceSeed,
      primaryK60CContinuousOccurrenceAddress]
  rw [hsourceCoordinate] at hprimary
  have hprimaryInside :
      arithmeticScaleRoleTransportCoefficient
          .archimedean .boundary
          (terminalCAPOccurrence 0
            primaryK60CContinuousOccurrenceAddress) • source = 0 := by
    apply continuousThetaCAPPositiveEmbedding_injective
    simpa using hprimary
  have hprimaryRole :
      arithmeticScaleRoleTransportCoefficient
          .archimedean .boundary
          (terminalCAPOccurrence 0
            primaryK60CContinuousOccurrenceAddress) ≠ 0 := by
    intro hzeroRole
    have hnorm := norm_arithmeticScaleRoleTransportCoefficient
      .archimedean .boundary
      (terminalCAPOccurrence 0 primaryK60CContinuousOccurrenceAddress)
    rw [hzeroRole, norm_zero] at hnorm
    norm_num at hnorm
  exact hsource ((smul_eq_zero.mp hprimaryInside).resolve_left hprimaryRole)

/-- Applied to the actual K6.4 cross-role source, the only remaining premise
is its expected nonvanishing.  This separates the finite occurrence-space
obstruction from the analytic proof of source nonvanishing. -/
theorem canonicalK64PositiveThetaSourceOccurrence_not_mem_coherentRange
    (sigma tau : ℝ) (radius : ℕ)
    (hsource : fusedCrossRoleThetaSourceProfile
      (canonicalFusedHodgeThetaCutoffNat sigma tau radius) ≠ 0) :
    canonicalK64PositiveThetaSourceOccurrence sigma tau radius ∉
      Set.range k61CoherentPositiveOccurrenceSynthesis := by
  simpa [canonicalK64PositiveThetaSourceOccurrence,
    fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence,
    fusedBoundaryRoleCrossRoleThetaSourceOccurrence] using
      positiveRoleTransportSourceSeed_not_mem_coherentRange
        (fusedCrossRoleThetaSourceProfile
          (canonicalFusedHodgeThetaCutoffNat sigma tau radius)) hsource

/-- At analytic radius zero the affine source is the zero vector, so the
coherent linear range contains it trivially. -/
theorem canonicalK64PositiveThetaSourceOccurrence_zero_mem_coherentRange
    (sigma tau : ℝ) :
    canonicalK64PositiveThetaSourceOccurrence sigma tau 0 ∈
      Set.range k61CoherentPositiveOccurrenceSynthesis := by
  have hsource :
      fusedThetaSourceProfile
          (canonicalFusedHodgeThetaCutoffNat sigma tau 0) = 0 := by
    simpa [fusedThetaSourceProfile, cutoffThetaSourceProfile,
      canonicalFusedHodgeThetaCutoffNat,
      FusedHodgeThetaCutoff.toThetaCutoff] using
        thetaKernelSourceCutoffProfile_zero
  have hcross :
      fusedCrossRoleThetaSourceProfile
          (canonicalFusedHodgeThetaCutoffNat sigma tau 0) = 0 := by
    unfold fusedCrossRoleThetaSourceProfile
    rw [hsource, map_zero]
  refine ⟨0, ?_⟩
  rw [map_zero]
  have hseed :
      thetaSourceOccurrenceSeed
          (0 : ContinuousThetaCAPCoefficientHilbert) = 0 := by
    apply PiLp.ext
    intro occurrence
    simp [thetaSourceOccurrenceSeed]
  rw [canonicalK64PositiveThetaSourceOccurrence,
    fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence,
    fusedBoundaryRoleCrossRoleThetaSourceOccurrence, hcross, hseed,
    map_zero, positiveThetaProfileOccurrence_zero]

/-- The actual K6.4 source misses the coherent K6.1 range at every positive
natural cutoff.  This is the unconditional form of the local feasibility
obstruction. -/
theorem canonicalK64PositiveThetaSourceOccurrence_not_mem_coherentRange_of_pos
    (sigma tau : ℝ) (radius : ℕ) (hradius : 0 < radius) :
    canonicalK64PositiveThetaSourceOccurrence sigma tau radius ∉
      Set.range k61CoherentPositiveOccurrenceSynthesis := by
  apply canonicalK64PositiveThetaSourceOccurrence_not_mem_coherentRange
  apply fusedCrossRoleThetaSourceProfile_ne_zero_of_radius_pos
  simpa [canonicalFusedHodgeThetaCutoffNat] using
    (show (0 : ℝ) < radius by exact_mod_cast hradius)

/-- In particular, the first nontrivial analytic cutoff already exhibits the
range mismatch. -/
theorem canonicalK64PositiveThetaSourceOccurrence_one_not_mem_coherentRange
    (sigma tau : ℝ) :
    canonicalK64PositiveThetaSourceOccurrence sigma tau 1 ∉
      Set.range k61CoherentPositiveOccurrenceSynthesis := by
  exact
    canonicalK64PositiveThetaSourceOccurrence_not_mem_coherentRange_of_pos
      sigma tau 1 (by decide)

end

end NativeCanonicalEulerXiZeroMainStokesLocalIncidenceGate
end AnalyticEEP
end HatHull
end EEPRH
