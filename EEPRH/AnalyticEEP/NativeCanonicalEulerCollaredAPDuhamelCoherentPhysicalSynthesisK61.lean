import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPDuhamelPhysicalSynthesisK61Obstruction
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelPhysicalMixedTrace

/-!
# Gate K6.1: coherent physical synthesis on the full collared carrier

The phase-5-only map is not injective on the unrestricted product of all
legal occurrence fibres.  That product is larger than the physical Duhamel
carrier: its coordinates can be varied independently, whereas the canonical
Hat current is the coherent range of `thetaProfileHatJ 1`.

This file makes the required range restriction explicit without choosing a
basis or a piecewise 180-case routing table.  One complete continuous CAP
coefficient profile has two independently authenticated realizations:

* the coherent legal-Hat occurrence realization, followed by the fixed
  arithmetic-to-boundary role transport and positive CAP embedding; and
* the phase-5 seed in the complete 180-face collared AP carrier, whose
  subsequent motion is the already proved collared substitution.

The collared synthesis is a bounded complex-linear injection with exact
finite counting energy.  Its range is the physical collared Duhamel space.
Evaluation at the authenticated phase-5 face is a bounded inverse on that
range, and composing it with the coherent occurrence realization gives the
typed collared-to-Duhamel analysis map.

The construction uses no spectral parameter, arbitrary basis, adjustable
scalar, Xi zero, admission premise, critical-line law, or RH statement.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61

open NativeCanonicalEulerCollaredAPDuhamelGeneratorFeasibilityK60C
open NativeCanonicalEulerCollaredAPDuhamelPhysicalSynthesisK61Obstruction
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerCollaredAPTwoComplex
open NativeCanonicalEulerCollaredAPDuhamelShallowCarrierK60B
open NativeCanonicalEulerFusedHodgeArithmeticScaleOccurrence
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeDuhamelPhysicalMixedTrace
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerFusedHodgeRoleTransportIncidenceGreen
open NativeArithmeticScaleProfileColligation
open NativeContinuousThetaCAPHilbertCarrier
open NativeEulerCAPPrimitiveSourceOccurrenceCandidate
open NativeEulerMellinCellwiseEmbedding
open NativeHilbertFoldObstruction
open NativeProfileFaithfulHatThetaSynthesis
open NativeProfileFaithfulHatThetaSourceSystemNode
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeThetaProfileLogShift
open NativeThetaProfileOccurrenceScaleAction
open MetaTile

noncomputable section

local instance k61CoherentLegalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-! ## Factored coherent occurrence realization -/

/-- The complete coefficient profile is first refined through every legal
Hat occurrence, then transported by the fixed boundary-role character, and
only then promoted to the positive CAP metric.  Each factor is an existing
bounded map; no coordinate lookup table occurs. -/
def k61CoherentPositiveOccurrenceSynthesis :
    ContinuousThetaCAPCoefficientHilbert →L[ℂ]
      PositiveThetaProfileOccurrenceHilbert 0 :=
  (positiveThetaProfileOccurrenceCLM 0).comp
    ((thetaProfileArithmeticScaleRoleTransport
        0 .archimedean .boundary).toContinuousLinearMap.comp
      (thetaProfileHatJ 1).toContinuousLinearMap)

@[simp]
theorem k61CoherentPositiveOccurrenceSynthesis_apply
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    k61CoherentPositiveOccurrenceSynthesis profile =
      positiveThetaProfileOccurrence 0
        (thetaProfileArithmeticScaleRoleTransport
          0 .archimedean .boundary
            (thetaProfileHatJ 1 profile)) := by
  rw [show k61CoherentPositiveOccurrenceSynthesis profile =
      positiveThetaProfileOccurrenceCLM 0
        (thetaProfileArithmeticScaleRoleTransport
          0 .archimedean .boundary
            (thetaProfileHatJ 1 profile)) from rfl]
  exact positiveThetaProfileOccurrenceCLM_apply 0 _

/-- The coherent positive occurrence realization is injective.  The proof
uses only injectivity of the positive CAP embedding, the unitary role
transport, and the profile-faithful Hat isometry. -/
theorem k61CoherentPositiveOccurrenceSynthesis_injective :
    Function.Injective k61CoherentPositiveOccurrenceSynthesis := by
  intro left right heq
  rw [k61CoherentPositiveOccurrenceSynthesis_apply,
    k61CoherentPositiveOccurrenceSynthesis_apply] at heq
  apply (thetaProfileHatJ 1).injective
  apply (thetaProfileArithmeticScaleRoleTransport
    0 .archimedean .boundary).injective
  apply PiLp.ext
  intro occurrence
  apply continuousThetaCAPPositiveEmbedding_injective
  exact congrArg (fun state => state occurrence) heq

/-- The concrete `H`/slot-one vector that killed the phase-5-only prototype
is not a coherent physical occurrence state.  Its primary source coordinate
is zero, whereas every nonzero coherent profile has a nonzero primary
coordinate forced by the positive PF weight and the unitary role character.
This is a direct separation theorem, not merely a change of input type. -/
theorem k61ConcreteAlternateOccurrenceVector_not_mem_coherentRange :
    k61AlternateOccurrenceVector k61ConcreteNonzeroPositiveProfile ∉
      Set.range k61CoherentPositiveOccurrenceSynthesis := by
  rintro ⟨profile, heq⟩
  have hrefine :
      (thetaProfileHatJ 1 profile)
          primaryK60CContinuousOccurrenceAddress =
        (Real.sqrt (slotProbability H hSlotZero) : ℂ) • profile := by
    change thetaProfileHatRefine 0
        (thetaProfileHatJ 0 profile)
          primaryK60CContinuousOccurrenceAddress = _
    rw [thetaProfileHatRefine_apply,
      primaryK60CContinuousOccurrenceAddress_legal]
    change
      (Real.sqrt (slotProbability H hSlotZero) : ℂ) •
          (thetaProfileHatJ 0 profile) stationaryHLegalPatchOne = _
    have hroot :
        (thetaProfileHatJ 0 profile) stationaryHLegalPatchOne =
          profile := by
      change
        ((PiLp.single 2 mellinCAPRootPatch profile :
            ThetaProfileHatHilbert 0))
            stationaryHLegalPatchOne = profile
      rw [thetaProfileRootPatch_eq_stationaryHLegalPatchOne]
      simp
    rw [hroot]
  have hcoordinate := congrArg
    (fun state : PositiveThetaProfileOccurrenceHilbert 0 =>
      state primaryK60CContinuousOccurrenceAddress) heq
  rw [k61CoherentPositiveOccurrenceSynthesis_apply] at hcoordinate
  change
    continuousThetaCAPPositiveEmbedding
        (arithmeticScaleRoleTransportCoefficient
            .archimedean .boundary
            (terminalCAPOccurrence 0
              primaryK60CContinuousOccurrenceAddress) •
          (thetaProfileHatJ 1 profile)
            primaryK60CContinuousOccurrenceAddress) =
      ((PiLp.single 2 k61AlternateContinuousOccurrenceAddress
          k61ConcreteNonzeroPositiveProfile :
            PositiveThetaProfileOccurrenceHilbert 0)
        primaryK60CContinuousOccurrenceAddress) at hcoordinate
  rw [hrefine,
    PiLp.single_eq_of_ne' (p := 2)
      k61AlternateContinuousOccurrenceAddress_ne_primary] at hcoordinate
  have hinside :
      arithmeticScaleRoleTransportCoefficient
            .archimedean .boundary
            (terminalCAPOccurrence 0
              primaryK60CContinuousOccurrenceAddress) •
          ((Real.sqrt (slotProbability H hSlotZero) : ℂ) • profile) =
        0 := by
    apply continuousThetaCAPPositiveEmbedding_injective
    simpa using hcoordinate
  have hrole :
      arithmeticScaleRoleTransportCoefficient
          .archimedean .boundary
          (terminalCAPOccurrence 0
            primaryK60CContinuousOccurrenceAddress) ≠ 0 := by
    intro hzero
    have hnorm :=
      norm_arithmeticScaleRoleTransportCoefficient
        .archimedean .boundary
        (terminalCAPOccurrence 0
          primaryK60CContinuousOccurrenceAddress)
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have hweight :
      (Real.sqrt (slotProbability H hSlotZero) : ℂ) ≠ 0 := by
    exact_mod_cast
      (Real.sqrt_pos.2 (slotProbability_pos H hSlotZero)).ne'
  have hprofile : profile = 0 := by
    have hscaled :
        (arithmeticScaleRoleTransportCoefficient
              .archimedean .boundary
              (terminalCAPOccurrence 0
                primaryK60CContinuousOccurrenceAddress) *
            (Real.sqrt (slotProbability H hSlotZero) : ℂ)) • profile =
          0 := by
      simpa only [smul_smul] using hinside
    exact (smul_eq_zero.mp hscaled).resolve_left (mul_ne_zero hrole hweight)
  apply k61AlternateOccurrenceVector_ne_zero
    k61ConcreteNonzeroPositiveProfile_ne_zero
  calc
    k61AlternateOccurrenceVector k61ConcreteNonzeroPositiveProfile =
        k61CoherentPositiveOccurrenceSynthesis profile := heq.symm
    _ = k61CoherentPositiveOccurrenceSynthesis 0 :=
      congrArg k61CoherentPositiveOccurrenceSynthesis hprofile
    _ = 0 := map_zero _

/-! ## Bounded synthesis into the complete 180-face collared carrier -/

/-- Insert one complete coefficient profile into the authenticated phase-5
face of the full collared AP carrier.  All later face coordinates are
generated by `collaredAPTopologicalInflationLinear`; the root map itself is
therefore a single structural insertion rather than a 180-case match. -/
def collaredDuhamelSynthesis :
    ContinuousThetaCAPCoefficientHilbert →L[ℂ]
      CollaredAPSourceProfileState :=
  ContinuousLinearMap.single ℂ
    (fun _ : CollaredAP2FaceGenerator =>
      ContinuousThetaCAPCoefficientHilbert)
    primaryK60CParentFace

@[simp]
theorem collaredDuhamelSynthesis_apply
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    collaredDuhamelSynthesis profile =
      canonicalCollaredAPSingleton profile := by
  funext face
  by_cases hface : face = primaryK60CParentFace
  · subst face
    simp [collaredDuhamelSynthesis, canonicalCollaredAPSingleton]
  · simp [collaredDuhamelSynthesis, canonicalCollaredAPSingleton,
      hface]

@[simp]
theorem collaredDuhamelSynthesis_primary
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    collaredDuhamelSynthesis profile primaryK60CParentFace = profile := by
  simp [collaredDuhamelSynthesis]

/-- The collared synthesis has no kernel. -/
theorem collaredDuhamelSynthesis_injective :
    Function.Injective collaredDuhamelSynthesis := by
  intro left right heq
  have hprimary := congrArg
    (fun state : CollaredAPSourceProfileState =>
      state primaryK60CParentFace) heq
  simpa using hprimary

/-- The derived finite metric has structural constant one. -/
theorem collaredDuhamelSynthesis_energy
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    (∑ face : CollaredAP2FaceGenerator,
        ‖collaredDuhamelSynthesis profile face‖ ^ 2) =
      ‖profile‖ ^ 2 := by
  rw [collaredDuhamelSynthesis_apply]
  exact canonicalCollaredAPSingleton_energy profile

/-- Explicit parameter-independent operator-norm bound. -/
theorem norm_collaredDuhamelSynthesis_le_one :
    ‖collaredDuhamelSynthesis‖ ≤ 1 :=
  ContinuousLinearMap.norm_single_le_one ℂ
    (fun _ : CollaredAP2FaceGenerator =>
      ContinuousThetaCAPCoefficientHilbert)
    primaryK60CParentFace

/-! ## The physical range and its bounded inverse -/

/-- The physical K6.1 collared space is the range of the authenticated
synthesis, not the unrestricted 180-face product. -/
def PhysicalCollaredDuhamelSpace :
    Submodule ℂ CollaredAPSourceProfileState :=
  LinearMap.range collaredDuhamelSynthesis.toLinearMap

/-- Evaluate a full collared state at the authenticated phase-5 face. -/
def collaredDuhamelRootRead :
    CollaredAPSourceProfileState →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  ContinuousLinearMap.proj primaryK60CParentFace

/-- Bounded inverse of synthesis on its physical range. -/
def collaredDuhamelAnalysis :
    PhysicalCollaredDuhamelSpace →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  collaredDuhamelRootRead.comp PhysicalCollaredDuhamelSpace.subtypeL

@[simp]
theorem collaredDuhamelAnalysis_synthesis
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    collaredDuhamelAnalysis
        ⟨collaredDuhamelSynthesis profile, ⟨profile, rfl⟩⟩ =
      profile := by
  change canonicalCollaredAPSingleton profile
      primaryK60CParentFace = profile
  simp [canonicalCollaredAPSingleton, primaryK60CParentFace]

/-- The requested typed collared-to-Duhamel map: recover the unique complete
coefficient profile on the physical range, then realize it on every legal
Hat occurrence with its fixed role phase and positive metric. -/
def collaredToDuhamelIntertwiner :
    PhysicalCollaredDuhamelSpace →L[ℂ]
      PositiveThetaProfileOccurrenceHilbert 0 :=
  k61CoherentPositiveOccurrenceSynthesis.comp collaredDuhamelAnalysis

@[simp]
theorem collaredToDuhamelIntertwiner_synthesis
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    collaredToDuhamelIntertwiner
        ⟨collaredDuhamelSynthesis profile, ⟨profile, rfl⟩⟩ =
      k61CoherentPositiveOccurrenceSynthesis profile := by
  change k61CoherentPositiveOccurrenceSynthesis
      (collaredDuhamelAnalysis
        ⟨collaredDuhamelSynthesis profile, ⟨profile, rfl⟩⟩) = _
  rw [collaredDuhamelAnalysis_synthesis]

/-! ## Source, scale, and return travel through one block -/

/-- Flat three-port coefficient record.  This keeps all ports together
without a nested dependent coordinate type. -/
structure K61CoefficientPorts where
  scale : ContinuousThetaCAPCoefficientHilbert
  boundaryReturn : ContinuousThetaCAPCoefficientHilbert
  thetaSource : ContinuousThetaCAPCoefficientHilbert

/-- The same three ports after synthesis into the collared carrier. -/
structure K61CollaredPorts where
  scale : CollaredAPSourceProfileState
  boundaryReturn : CollaredAPSourceProfileState
  thetaSource : CollaredAPSourceProfileState

/-- Componentwise physical synthesis; all three components use the same
authenticated face and the same 180-face refinement law. -/
def collaredDuhamelPortSynthesis
    (ports : K61CoefficientPorts) : K61CollaredPorts where
  scale := collaredDuhamelSynthesis ports.scale
  boundaryReturn := collaredDuhamelSynthesis ports.boundaryReturn
  thetaSource := collaredDuhamelSynthesis ports.thetaSource

@[simp] theorem collaredDuhamelPortSynthesis_scale
    (ports : K61CoefficientPorts) :
    (collaredDuhamelPortSynthesis ports).scale primaryK60CParentFace =
      ports.scale := by
  simp [collaredDuhamelPortSynthesis, collaredDuhamelSynthesis_apply,
    canonicalCollaredAPSingleton, primaryK60CParentFace]

@[simp] theorem collaredDuhamelPortSynthesis_boundaryReturn
    (ports : K61CoefficientPorts) :
    (collaredDuhamelPortSynthesis ports).boundaryReturn
        primaryK60CParentFace = ports.boundaryReturn := by
  simp [collaredDuhamelPortSynthesis, collaredDuhamelSynthesis_apply,
    canonicalCollaredAPSingleton, primaryK60CParentFace]

@[simp] theorem collaredDuhamelPortSynthesis_thetaSource
    (ports : K61CoefficientPorts) :
    (collaredDuhamelPortSynthesis ports).thetaSource
        primaryK60CParentFace = ports.thetaSource := by
  simp [collaredDuhamelPortSynthesis, collaredDuhamelSynthesis_apply,
    canonicalCollaredAPSingleton, primaryK60CParentFace]

/-! ## Exact preservation of the canonical K6.0B ports -/

/-- The boundary-role occurrence of any fused cutoff is exactly the coherent
Hat realization of its complete coefficient profile. -/
theorem fusedBoundaryOccurrence_eq_k61Coherent
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedArithmeticScaleOccurrence cutoff 0 .boundary =
      thetaProfileArithmeticScaleRoleTransport
        0 .archimedean .boundary
          (thetaProfileHatJ 1 (fusedThetaEnergyProfile cutoff)) := by
  calc
    fusedArithmeticScaleOccurrence cutoff 0 .boundary =
        thetaProfileArithmeticScaleRoleTransport
          0 .archimedean .boundary
            (thetaProfileArithmeticScaleOccurrenceLift 0 .archimedean
              (fusedArithmeticScaleProfileState cutoff 0)) :=
      (thetaProfileArithmeticScaleRoleTransport_occurrenceLift
        0 .archimedean .boundary
          (fusedArithmeticScaleProfileState cutoff 0)).symm
    _ = thetaProfileArithmeticScaleRoleTransport
          0 .archimedean .boundary
            (thetaProfileOccurrenceW 0
              (fusedArithmeticScaleProfileState cutoff 0)) := by
      rw [thetaProfileArithmeticScaleOccurrenceLift_sourceRole
        0 .archimedean (by rfl)]
    _ = thetaProfileArithmeticScaleRoleTransport
          0 .archimedean .boundary
            (thetaProfileHatJ 1 (fusedThetaEnergyProfile cutoff)) := by
      rw [show fusedArithmeticScaleProfileState cutoff 0 =
          thetaProfileHatJ 0 (fusedThetaEnergyProfile cutoff) from rfl]
      change thetaProfileArithmeticScaleRoleTransport
          0 .archimedean .boundary
            (thetaProfileHatRefine 0
              (thetaProfileHatJ 0 (fusedThetaEnergyProfile cutoff))) = _
      exact congrArg
        (thetaProfileArithmeticScaleRoleTransport
          0 .archimedean .boundary)
        (thetaProfileHatRefine_J 0 (fusedThetaEnergyProfile cutoff))

/-- The actual scale port is the coherent synthesis of the translated
complete coefficient profile. -/
theorem k61CoherentPositiveOccurrenceSynthesis_scalePort
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    k61CoherentPositiveOccurrenceSynthesis
        (thetaProfileLogShift a (fusedThetaEnergyProfile cutoff)) =
      fusedPositiveRoleTransportIncidenceCurrent cutoff a scalar .scale := by
  rw [k61CoherentPositiveOccurrenceSynthesis_apply]
  unfold fusedPositiveRoleTransportIncidenceCurrent
    fusedRoleTransportIncidenceCurrent
  rw [thetaProfileHatJ_logShift]
  rw [thetaProfileArithmeticScaleRoleTransport_logShift]
  rw [← fusedBoundaryOccurrence_eq_k61Coherent cutoff]

/-- The actual boundary-return port is the same coherent synthesis applied
to the scalar-multiplied complete coefficient profile. -/
theorem k61CoherentPositiveOccurrenceSynthesis_boundaryReturnPort
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    k61CoherentPositiveOccurrenceSynthesis
        (scalar • fusedThetaEnergyProfile cutoff) =
      fusedPositiveRoleTransportIncidenceCurrent cutoff a scalar
        .boundaryReturn := by
  rw [k61CoherentPositiveOccurrenceSynthesis_apply]
  unfold fusedPositiveRoleTransportIncidenceCurrent
    fusedRoleTransportIncidenceCurrent
  rw [map_smul, map_smul]
  rw [← fusedBoundaryOccurrence_eq_roleTransport_collar]
  rw [fusedBoundaryOccurrence_eq_k61Coherent]

/-- The fixed affine theta-source port is preserved by the same collared
synthesis and is never folded into either homogeneous transport port. -/
theorem collaredDuhamelSynthesis_thetaSourcePort
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    collaredDuhamelSynthesis (fusedThetaSourceProfile cutoff) =
      canonicalCollaredAPSingleton (fusedThetaSourceProfile cutoff) :=
  collaredDuhamelSynthesis_apply _

/-- Concrete coefficient-level description of all three canonical ports. -/
def canonicalK61CoefficientPorts
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) : K61CoefficientPorts where
  scale := thetaProfileLogShift a (fusedThetaEnergyProfile cutoff)
  boundaryReturn := scalar • fusedThetaEnergyProfile cutoff
  thetaSource := fusedThetaSourceProfile cutoff

/-- The K6.0B canonical current's scale port is exactly the coherent
occurrence image of the scale coefficient stored in the three-port block. -/
theorem canonicalCollaredDuhamelCurrent_scalePort_preserved
    (sigma tau : ℝ) (radius depth : ℕ) :
    k61CoherentPositiveOccurrenceSynthesis
        (canonicalK61CoefficientPorts
          (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
          fusedCanonicalPhysicalScaleStep
          (fusedCanonicalPhysicalMellinMultiplier
            (canonicalFusedHodgeThetaCutoffNat sigma tau radius))).scale =
      (canonicalCollaredDuhamelCurrent sigma tau radius depth).scalePort := by
  exact k61CoherentPositiveOccurrenceSynthesis_scalePort
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
    fusedCanonicalPhysicalScaleStep
    (fusedCanonicalPhysicalMellinMultiplier
      (canonicalFusedHodgeThetaCutoffNat sigma tau radius))

/-- The boundary-return channel is preserved on the same coherent range. -/
theorem canonicalCollaredDuhamelCurrent_boundaryReturnPort_preserved
    (sigma tau : ℝ) (radius depth : ℕ) :
    k61CoherentPositiveOccurrenceSynthesis
        (K61CoefficientPorts.boundaryReturn
          (canonicalK61CoefficientPorts
            (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
            fusedCanonicalPhysicalScaleStep
            (fusedCanonicalPhysicalMellinMultiplier
              (canonicalFusedHodgeThetaCutoffNat sigma tau radius)))) =
      CollaredDuhamelCurrent.boundaryReturnPort
        (canonicalCollaredDuhamelCurrent sigma tau radius depth) := by
  exact k61CoherentPositiveOccurrenceSynthesis_boundaryReturnPort
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
    fusedCanonicalPhysicalScaleStep
    (fusedCanonicalPhysicalMellinMultiplier
      (canonicalFusedHodgeThetaCutoffNat sigma tau radius))

/-- The separately retained affine theta source is the collared image of
the third coefficient port. -/
theorem canonicalCollaredDuhamelCurrent_thetaSourcePort_preserved
    (sigma tau : ℝ) (radius depth : ℕ) :
    collaredDuhamelSynthesis
        (K61CoefficientPorts.thetaSource
          (canonicalK61CoefficientPorts
            (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
            fusedCanonicalPhysicalScaleStep
            (fusedCanonicalPhysicalMellinMultiplier
              (canonicalFusedHodgeThetaCutoffNat sigma tau radius)))) =
      CollaredDuhamelCurrent.thetaSourcePort
        (canonicalCollaredDuhamelCurrent sigma tau radius depth) := by
  exact collaredDuhamelSynthesis_thetaSourcePort
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius)

/-! ## Bundled K6.1 checkpoint -/

/-- K6.1 closes on the authenticated coherent physical range.  The earlier
noninjectivity theorem remains valid on the larger unrestricted product and
is not contradicted or hidden. -/
structure K61CoherentPhysicalSynthesisCertificate : Prop where
  coherentOccurrenceInjective :
    Function.Injective k61CoherentPositiveOccurrenceSynthesis
  formerKernelVectorExcluded :
    k61AlternateOccurrenceVector k61ConcreteNonzeroPositiveProfile ∉
      Set.range k61CoherentPositiveOccurrenceSynthesis
  collaredInjective : Function.Injective collaredDuhamelSynthesis
  normBound : ‖collaredDuhamelSynthesis‖ ≤ 1
  exactEnergy :
    ∀ profile : ContinuousThetaCAPCoefficientHilbert,
      (∑ face : CollaredAP2FaceGenerator,
          ‖collaredDuhamelSynthesis profile face‖ ^ 2) = ‖profile‖ ^ 2
  analysisLeftInverse :
    ∀ profile : ContinuousThetaCAPCoefficientHilbert,
      collaredDuhamelAnalysis
          ⟨collaredDuhamelSynthesis profile, ⟨profile, rfl⟩⟩ = profile
  intertwinerExact :
    ∀ profile : ContinuousThetaCAPCoefficientHilbert,
      collaredToDuhamelIntertwiner
          ⟨collaredDuhamelSynthesis profile, ⟨profile, rfl⟩⟩ =
        k61CoherentPositiveOccurrenceSynthesis profile
  canonicalScalePort :
    ∀ sigma tau : ℝ, ∀ radius depth : ℕ,
      k61CoherentPositiveOccurrenceSynthesis
          (canonicalK61CoefficientPorts
            (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
            fusedCanonicalPhysicalScaleStep
            (fusedCanonicalPhysicalMellinMultiplier
              (canonicalFusedHodgeThetaCutoffNat sigma tau radius))).scale =
        (canonicalCollaredDuhamelCurrent sigma tau radius depth).scalePort
  canonicalBoundaryReturnPort :
    ∀ sigma tau : ℝ, ∀ radius depth : ℕ,
      k61CoherentPositiveOccurrenceSynthesis
          (K61CoefficientPorts.boundaryReturn
            (canonicalK61CoefficientPorts
              (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
              fusedCanonicalPhysicalScaleStep
              (fusedCanonicalPhysicalMellinMultiplier
                (canonicalFusedHodgeThetaCutoffNat sigma tau radius)))) =
        CollaredDuhamelCurrent.boundaryReturnPort
          (canonicalCollaredDuhamelCurrent sigma tau radius depth)
  canonicalThetaSourcePort :
    ∀ sigma tau : ℝ, ∀ radius depth : ℕ,
      collaredDuhamelSynthesis
          (K61CoefficientPorts.thetaSource
            (canonicalK61CoefficientPorts
              (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
              fusedCanonicalPhysicalScaleStep
              (fusedCanonicalPhysicalMellinMultiplier
                (canonicalFusedHodgeThetaCutoffNat sigma tau radius)))) =
        CollaredDuhamelCurrent.thetaSourcePort
          (canonicalCollaredDuhamelCurrent sigma tau radius depth)

theorem k61CoherentPhysicalSynthesisCertificate :
    K61CoherentPhysicalSynthesisCertificate where
  coherentOccurrenceInjective :=
    k61CoherentPositiveOccurrenceSynthesis_injective
  formerKernelVectorExcluded :=
    k61ConcreteAlternateOccurrenceVector_not_mem_coherentRange
  collaredInjective := collaredDuhamelSynthesis_injective
  normBound := norm_collaredDuhamelSynthesis_le_one
  exactEnergy := collaredDuhamelSynthesis_energy
  analysisLeftInverse := collaredDuhamelAnalysis_synthesis
  intertwinerExact := collaredToDuhamelIntertwiner_synthesis
  canonicalScalePort :=
    canonicalCollaredDuhamelCurrent_scalePort_preserved
  canonicalBoundaryReturnPort :=
    canonicalCollaredDuhamelCurrent_boundaryReturnPort_preserved
  canonicalThetaSourcePort :=
    canonicalCollaredDuhamelCurrent_thetaSourcePort_preserved

end

end NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61
end AnalyticEEP
end HatHull
end EEPRH
