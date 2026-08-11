import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPDuhamelCommutationK62

/-!
# Gate K6.2: depth-indexed collared--Duhamel orbit carrier

The static K6.1 range is not invariant under collared substitution.  This
file implements the honest repair: exact-depth orbit spaces live as
submodules of one fixed 180-face Hilbert carrier, and literal collared
substitution maps depth `n` to depth `n+1`.

The inverse analysis at each depth is not chosen arbitrarily.  It is read
from an authenticated recurrent `F/H` descendant column.  The column is
proved nonzero at every depth from the phase-5 first refinement and its
exact recurrent self-loop.  This gives a typed, bounded analysis map and the
dynamic Duhamel commuting square.

The scale, boundary-return, and fixed affine theta-source profiles are
transported together.  Parameter independence of the source means that its
input is fixed before the spectral variables are inspected; it does not
mean that a nonconstant profile is invariant under logarithmic translation.

No Xi-zero, admission, critical-line, or RH premise occurs.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPDuhamelOrbitK62

open NativeCanonicalEulerCollaredAPDuhamelCommutationK62
open NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61
open NativeCanonicalEulerCollaredAPDuhamelGeneratorFeasibilityK60C
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerCollaredAPTwoComplex
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
open NativeContinuousThetaCAPHilbertCarrier
open NativeThetaProfileLogShift

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-! ## Bounded realization of literal collared substitution -/

/-- The finite 180-face substitution matrix as a bounded linear map on the
complete Hilbert-valued face carrier. -/
def collaredAPTopologicalInflationCLM :
    CollaredAPSourceProfileState →L[ℂ] CollaredAPSourceProfileState :=
  ContinuousLinearMap.pi fun child =>
    ∑ parent : CollaredAP2FaceGenerator,
      collaredAPSubstitutionCoefficient child parent •
        ContinuousLinearMap.proj parent

@[simp]
theorem collaredAPTopologicalInflationCLM_apply
    (state : CollaredAPSourceProfileState) :
    collaredAPTopologicalInflationCLM state =
      collaredAPTopologicalInflationLinear state := by
  rfl

/-! ## Exact-depth orbit synthesis inside one fixed parent carrier -/

/-- Apply the literal collared substitution `depth` times to the K6.1
physical seed synthesis. -/
def collaredOrbitSynthesis :
    ℕ → ContinuousThetaCAPCoefficientHilbert →L[ℂ]
      CollaredAPSourceProfileState
  | 0 => collaredDuhamelSynthesis
  | depth + 1 =>
      collaredAPTopologicalInflationCLM.comp
        (collaredOrbitSynthesis depth)

@[simp]
theorem collaredOrbitSynthesis_zero :
    collaredOrbitSynthesis 0 = collaredDuhamelSynthesis :=
  rfl

@[simp]
theorem collaredOrbitSynthesis_succ
    (depth : ℕ) (profile : ContinuousThetaCAPCoefficientHilbert) :
    collaredOrbitSynthesis (depth + 1) profile =
      collaredAPTopologicalInflationLinear
        (collaredOrbitSynthesis depth profile) := by
  rfl

theorem collaredOrbitSynthesis_eq_topologicalIterate
    (depth : ℕ) (profile : ContinuousThetaCAPCoefficientHilbert) :
    collaredOrbitSynthesis depth profile =
      collaredAPTopologicalInflationIterate depth
        (collaredDuhamelSynthesis profile) := by
  induction depth with
  | zero => rfl
  | succ depth inductionHypothesis =>
      change
        collaredAPTopologicalInflationLinear
            (collaredOrbitSynthesis depth profile) =
          collaredAPTopologicalInflationLinear
            (collaredAPTopologicalInflationIterate depth
              (collaredDuhamelSynthesis profile))
      rw [inductionHypothesis]

/-- The exact-depth orbit space.  Every `CollaredOrbitSpace depth` is a
submodule of the same fixed 180-face parent carrier. -/
def CollaredOrbitSpace (depth : ℕ) :
    Submodule ℂ CollaredAPSourceProfileState :=
  LinearMap.range (collaredOrbitSynthesis depth).toLinearMap

theorem CollaredOrbitSpace_zero :
    CollaredOrbitSpace 0 = PhysicalCollaredDuhamelSpace := by
  rfl

/-! ## One authenticated nonzero descendant column -/

/-- The recurrent self-loop uses the zero relative frame. -/
def primaryK62RecurrentFrame : Fin 6 := 0

/-- State three is an exact recurrent collared contact state.  This is a
closed finite theorem over the existing contact and AP tables. -/
theorem primaryK62RecurrentFrame_legal :
    PhysicalCollarRefinementFrame
      primaryK60CChildState primaryK60CChildState
        primaryK62RecurrentFrame := by
  constructor
  · decide
  · intro side
    fin_cases side <;> decide

/-- The selected phase-5 child face refines to itself in its recovered
global frame. -/
theorem primaryK60CChildFace_refines_self :
    CollaredAP2FaceRefines primaryK60CChildFace
      primaryK60CChildFace := by
  refine ⟨rfl, primaryK62RecurrentFrame,
    primaryK62RecurrentFrame_legal, ?_⟩
  decide

/-- One coordinate on the authenticated infinite descendant path. -/
def collaredOrbitAnchorFace : ℕ → CollaredAP2FaceGenerator
  | 0 => primaryK60CParentFace
  | _ + 1 => primaryK60CChildFace

theorem collaredOrbitAnchorFace_refines
    (depth : ℕ) :
    CollaredAP2FaceRefines
      (collaredOrbitAnchorFace (depth + 1))
      (collaredOrbitAnchorFace depth) := by
  cases depth with
  | zero => exact primaryK60CChildFace_refines
  | succ depth => exact primaryK60CChildFace_refines_self

/-- Natural-number path multiplicities of the literal 0/1 substitution
matrix.  This is a proof device, not a replacement carrier. -/
def collaredOrbitMultiplicity :
    ℕ → CollaredAP2FaceGenerator → ℕ
  | 0, face => if face = primaryK60CParentFace then 1 else 0
  | depth + 1, child =>
      ∑ parent : CollaredAP2FaceGenerator,
        if CollaredAP2FaceRefines child parent then
          collaredOrbitMultiplicity depth parent
        else
          0

theorem collaredOrbitMultiplicity_anchor_pos
    (depth : ℕ) :
    0 < collaredOrbitMultiplicity depth
      (collaredOrbitAnchorFace depth) := by
  induction depth with
  | zero =>
      simp [collaredOrbitMultiplicity, collaredOrbitAnchorFace]
  | succ depth inductionHypothesis =>
      unfold collaredOrbitMultiplicity
      apply Finset.sum_pos'
      · intro parent _
        positivity
      · refine ⟨collaredOrbitAnchorFace depth,
          Finset.mem_univ _, ?_⟩
        simp [collaredOrbitAnchorFace_refines depth,
          inductionHypothesis]

theorem collaredOrbitMultiplicity_anchor_ne_zero
    (depth : ℕ) :
    (collaredOrbitMultiplicity depth
      (collaredOrbitAnchorFace depth) : ℂ) ≠ 0 := by
  exact_mod_cast
    (ne_of_gt (collaredOrbitMultiplicity_anchor_pos depth))

/-- Every fibre of orbit synthesis is the same complete continuous profile
weighted by the exact finite path multiplicity. -/
theorem collaredOrbitSynthesis_apply_eq_multiplicity_smul
    (depth : ℕ) (profile : ContinuousThetaCAPCoefficientHilbert)
    (face : CollaredAP2FaceGenerator) :
    collaredOrbitSynthesis depth profile face =
      (collaredOrbitMultiplicity depth face : ℂ) • profile := by
  induction depth generalizing face with
  | zero =>
      by_cases hface : face = primaryK60CParentFace
      · subst face
        simp [collaredOrbitMultiplicity]
      · simp [collaredOrbitMultiplicity, collaredDuhamelSynthesis_apply,
          canonicalCollaredAPSingleton, hface]
  | succ depth inductionHypothesis =>
      change
        (∑ parent : CollaredAP2FaceGenerator,
          collaredAPSubstitutionCoefficient face parent •
            collaredOrbitSynthesis depth profile parent) = _
      simp_rw [inductionHypothesis, smul_smul]
      rw [← Finset.sum_smul]
      congr 1
      rw [show collaredOrbitMultiplicity (depth + 1) face =
          ∑ parent : CollaredAP2FaceGenerator,
            if CollaredAP2FaceRefines face parent then
              collaredOrbitMultiplicity depth parent
            else 0 from rfl]
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro parent _
      by_cases hrefines : CollaredAP2FaceRefines face parent
      · simp [collaredAPSubstitutionCoefficient,
          collaredSubstitution2Integral, hrefines]
      · simp [collaredAPSubstitutionCoefficient,
          collaredSubstitution2Integral, hrefines]

/-- The orbit synthesis has no kernel at any depth.  The proof reads the
authenticated recurrent descendant coordinate rather than choosing a
basis or an inverse by classical choice. -/
theorem collaredOrbitSynthesis_injective
    (depth : ℕ) :
    Function.Injective (collaredOrbitSynthesis depth) := by
  intro left right heq
  have hcoordinate := congrArg
    (fun state : CollaredAPSourceProfileState =>
      state (collaredOrbitAnchorFace depth)) heq
  rw [collaredOrbitSynthesis_apply_eq_multiplicity_smul,
    collaredOrbitSynthesis_apply_eq_multiplicity_smul] at hcoordinate
  exact smul_right_injective
    ContinuousThetaCAPCoefficientHilbert
    (collaredOrbitMultiplicity_anchor_ne_zero depth) hcoordinate

/-! ## Bounded inverse and typed orbit transition -/

/-- Read the authenticated descendant coordinate and divide by its exact
positive integer path multiplicity. -/
def collaredOrbitAnalysis (depth : ℕ) :
    CollaredOrbitSpace depth →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  ((collaredOrbitMultiplicity depth
      (collaredOrbitAnchorFace depth) : ℂ)⁻¹ •
      ContinuousLinearMap.proj (collaredOrbitAnchorFace depth)).comp
    (CollaredOrbitSpace depth).subtypeL

@[simp]
theorem collaredOrbitAnalysis_synthesis
    (depth : ℕ) (profile : ContinuousThetaCAPCoefficientHilbert) :
    collaredOrbitAnalysis depth
        ⟨collaredOrbitSynthesis depth profile, ⟨profile, rfl⟩⟩ =
      profile := by
  change
    (collaredOrbitMultiplicity depth
        (collaredOrbitAnchorFace depth) : ℂ)⁻¹ •
      collaredOrbitSynthesis depth profile
        (collaredOrbitAnchorFace depth) = profile
  rw [collaredOrbitSynthesis_apply_eq_multiplicity_smul, smul_smul]
  rw [inv_mul_cancel₀ (collaredOrbitMultiplicity_anchor_ne_zero depth)]
  exact one_smul ℂ profile

/-- The structurally recovered coefficient profile is contractive in the
ambient finite-product norm.  The proof uses the positive recurrent-column
multiplicity and coordinate evaluation; no depth-dependent normalization is
postulated. -/
theorem norm_collaredOrbitAnalysis_apply_le
    (depth : ℕ) (state : CollaredOrbitSpace depth) :
    ‖collaredOrbitAnalysis depth state‖ ≤ ‖state‖ := by
  rcases state.property with ⟨profile, hprofile⟩
  have hstate : state =
      ⟨collaredOrbitSynthesis depth profile, ⟨profile, rfl⟩⟩ := by
    apply Subtype.ext
    exact hprofile.symm
  subst state
  rw [collaredOrbitAnalysis_synthesis]
  have hmNat :
      1 ≤ collaredOrbitMultiplicity depth
        (collaredOrbitAnchorFace depth) :=
    (Nat.succ_le_iff).mpr (collaredOrbitMultiplicity_anchor_pos depth)
  have hmNorm :
      1 ≤ ‖(collaredOrbitMultiplicity depth
        (collaredOrbitAnchorFace depth) : ℂ)‖ := by
    exact_mod_cast hmNat
  calc
    ‖profile‖ = 1 * ‖profile‖ := by ring
    _ ≤ ‖(collaredOrbitMultiplicity depth
          (collaredOrbitAnchorFace depth) : ℂ)‖ * ‖profile‖ :=
      mul_le_mul_of_nonneg_right hmNorm (norm_nonneg profile)
    _ = ‖(collaredOrbitMultiplicity depth
          (collaredOrbitAnchorFace depth) : ℂ) • profile‖ := by
      rw [norm_smul]
    _ = ‖collaredOrbitSynthesis depth profile
          (collaredOrbitAnchorFace depth)‖ := by
      rw [collaredOrbitSynthesis_apply_eq_multiplicity_smul]
    _ ≤ ‖collaredOrbitSynthesis depth profile‖ :=
      norm_le_pi_norm _ _

theorem norm_collaredOrbitAnalysis_le_one
    (depth : ℕ) :
    ‖collaredOrbitAnalysis depth‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun state => by
    simpa using norm_collaredOrbitAnalysis_apply_le depth state

/-- Literal collared substitution restricted from the `n`-th exact orbit
space to the `(n+1)`-st exact orbit space. -/
def collaredOrbitTransition (depth : ℕ) :
    CollaredOrbitSpace depth →L[ℂ] CollaredOrbitSpace (depth + 1) :=
  (collaredAPTopologicalInflationCLM.comp
      (CollaredOrbitSpace depth).subtypeL).codRestrict
    (CollaredOrbitSpace (depth + 1)) (by
      intro state
      rcases state.property with ⟨profile, hprofile⟩
      refine ⟨profile, ?_⟩
      change
        collaredOrbitSynthesis (depth + 1) profile =
          collaredAPTopologicalInflationCLM state
      rw [collaredOrbitSynthesis_succ, ← hprofile]
      rfl)

@[simp]
theorem collaredOrbitTransition_synthesis
    (depth : ℕ) (profile : ContinuousThetaCAPCoefficientHilbert) :
    collaredOrbitTransition depth
        ⟨collaredOrbitSynthesis depth profile, ⟨profile, rfl⟩⟩ =
      ⟨collaredOrbitSynthesis (depth + 1) profile, ⟨profile, rfl⟩⟩ := by
  apply Subtype.ext
  rfl

/-! ## Dynamic Duhamel analysis and the commuting square -/

/-- The structural logarithmic position after `depth` native Hat
inflations. -/
def collaredOrbitLogDisplacement (depth : ℕ) : ℝ :=
  depth * physicalHierarchyLogStep

/-- Recover the unique continuous profile at depth `n`, then place it at
the actual accumulated native-Hat logarithmic scale. -/
def collaredOrbitDuhamelIntertwiner (depth : ℕ) :
    CollaredOrbitSpace depth →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  (continuousDuhamelScaleTransport
      (collaredOrbitLogDisplacement depth)).comp
    (collaredOrbitAnalysis depth)

@[simp]
theorem collaredOrbitDuhamelIntertwiner_synthesis
    (depth : ℕ) (profile : ContinuousThetaCAPCoefficientHilbert) :
    collaredOrbitDuhamelIntertwiner depth
        ⟨collaredOrbitSynthesis depth profile, ⟨profile, rfl⟩⟩ =
      thetaProfileLogShift
        (collaredOrbitLogDisplacement depth) profile := by
  simp [collaredOrbitDuhamelIntertwiner]

/-- Uniform boundedness guardrail for the actual analysis/intertwiner maps.
The constant is exactly one at every depth and is independent of every
spectral parameter. -/
theorem norm_collaredOrbitDuhamelIntertwiner_apply_le
    (depth : ℕ) (state : CollaredOrbitSpace depth) :
    ‖collaredOrbitDuhamelIntertwiner depth state‖ ≤ ‖state‖ := by
  change
    ‖thetaProfileLogShift (collaredOrbitLogDisplacement depth)
      (collaredOrbitAnalysis depth state)‖ ≤ ‖state‖
  rw [norm_thetaProfileLogShift]
  exact norm_collaredOrbitAnalysis_apply_le depth state

theorem norm_collaredOrbitDuhamelIntertwiner_le_one
    (depth : ℕ) :
    ‖collaredOrbitDuhamelIntertwiner depth‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun state => by
    simpa using norm_collaredOrbitDuhamelIntertwiner_apply_le depth state

theorem collaredOrbitLogDisplacement_succ
    (depth : ℕ) :
    collaredOrbitLogDisplacement (depth + 1) =
      physicalHierarchyLogStep + collaredOrbitLogDisplacement depth := by
  unfold collaredOrbitLogDisplacement
  push_cast
  ring

/-- The requested dynamic square.  The domain changes from the exact
`n`-orbit to the exact `(n+1)`-orbit, while the continuous coefficient
profile advances by the project's actual bounded logarithmic transport. -/
theorem collaredOrbitDuhamelIntertwiningSquare
    (depth : ℕ) (state : CollaredOrbitSpace depth) :
    collaredOrbitDuhamelIntertwiner (depth + 1)
        (collaredOrbitTransition depth state) =
      continuousDuhamelScaleTransport physicalHierarchyLogStep
        (collaredOrbitDuhamelIntertwiner depth state) := by
  rcases state.property with ⟨profile, hprofile⟩
  have hstate : state =
      ⟨collaredOrbitSynthesis depth profile, ⟨profile, rfl⟩⟩ := by
    apply Subtype.ext
    exact hprofile.symm
  subst state
  rw [collaredOrbitTransition_synthesis]
  rw [collaredOrbitDuhamelIntertwiner_synthesis,
    collaredOrbitDuhamelIntertwiner_synthesis]
  rw [continuousDuhamelScaleTransport_apply,
    thetaProfileLogShift_add,
    collaredOrbitLogDisplacement_succ]

/-! ## The three ports remain bundled -/

/-- All three coefficient ports at one orbit depth.  The source input is
fixed and parameter-independent; all three profiles undergo the same
structural log-scale placement. -/
def collaredOrbitTransportPorts
    (depth : ℕ) (ports : K61CoefficientPorts) : K61CoefficientPorts where
  scale := continuousDuhamelScaleTransport
    (collaredOrbitLogDisplacement depth) ports.scale
  boundaryReturn := continuousDuhamelScaleTransport
    (collaredOrbitLogDisplacement depth) ports.boundaryReturn
  thetaSource := continuousDuhamelScaleTransport
    (collaredOrbitLogDisplacement depth) ports.thetaSource

theorem collaredOrbitTransportPorts_succ
    (depth : ℕ) (ports : K61CoefficientPorts) :
    collaredOrbitTransportPorts (depth + 1) ports =
      { scale := continuousDuhamelScaleTransport physicalHierarchyLogStep
          (collaredOrbitTransportPorts depth ports).scale
        boundaryReturn :=
          continuousDuhamelScaleTransport physicalHierarchyLogStep
            (collaredOrbitTransportPorts depth ports).boundaryReturn
        thetaSource :=
          continuousDuhamelScaleTransport physicalHierarchyLogStep
            (collaredOrbitTransportPorts depth ports).thetaSource } := by
  rcases ports with ⟨scale, boundaryReturn, thetaSource⟩
  rw [K61CoefficientPorts.mk.injEq]
  constructor
  · simp [collaredOrbitTransportPorts,
      continuousDuhamelScaleTransport_apply,
      thetaProfileLogShift_add,
      collaredOrbitLogDisplacement_succ]
  · constructor <;>
      simp [collaredOrbitTransportPorts,
        continuousDuhamelScaleTransport_apply,
        thetaProfileLogShift_add,
        collaredOrbitLogDisplacement_succ]

/-- Canonical fixed-source specialization.  The source is retained as a
nonzero affine input and is transported losslessly rather than erased. -/
theorem fixedAffineThetaSource_dynamicOrbitSquare
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) :
    collaredOrbitDuhamelIntertwiner (depth + 1)
        (collaredOrbitTransition depth
          ⟨collaredOrbitSynthesis depth (fusedThetaSourceProfile cutoff),
            ⟨fusedThetaSourceProfile cutoff, rfl⟩⟩) =
      continuousDuhamelScaleTransport physicalHierarchyLogStep
        (collaredOrbitDuhamelIntertwiner depth
          ⟨collaredOrbitSynthesis depth (fusedThetaSourceProfile cutoff),
            ⟨fusedThetaSourceProfile cutoff, rfl⟩⟩) :=
  collaredOrbitDuhamelIntertwiningSquare depth _

/-- The fixed source is not erased by the dynamic placement: every depth
has exactly the original source norm.  This is the correct stationary-port
guardrail; literal pointwise invariance under a nonzero log translation is
neither assumed nor required. -/
theorem fixedAffineThetaSource_dynamicOrbit_norm
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) :
    ‖collaredOrbitDuhamelIntertwiner depth
        ⟨collaredOrbitSynthesis depth (fusedThetaSourceProfile cutoff),
          ⟨fusedThetaSourceProfile cutoff, rfl⟩⟩‖ =
      ‖fusedThetaSourceProfile cutoff‖ := by
  rw [collaredOrbitDuhamelIntertwiner_synthesis,
    norm_thetaProfileLogShift]

/-! ## Compiled K6.2 orbit certificate -/

structure K62DynamicOrbitCertificate : Prop where
  fixedParentCarrier :
    ∀ depth, CollaredOrbitSpace depth ≤
      (⊤ : Submodule ℂ CollaredAPSourceProfileState)
  recurrentColumn :
    ∀ depth,
      0 < collaredOrbitMultiplicity depth
        (collaredOrbitAnchorFace depth)
  injectiveSynthesis :
    ∀ depth, Function.Injective (collaredOrbitSynthesis depth)
  dynamicTransition :
    ∀ depth profile,
      collaredOrbitTransition depth
          ⟨collaredOrbitSynthesis depth profile, ⟨profile, rfl⟩⟩ =
        ⟨collaredOrbitSynthesis (depth + 1) profile,
          ⟨profile, rfl⟩⟩
  uniformIntertwinerBound :
    ∀ depth, ‖collaredOrbitDuhamelIntertwiner depth‖ ≤ 1
  dynamicSquare :
    ∀ depth state,
      collaredOrbitDuhamelIntertwiner (depth + 1)
          (collaredOrbitTransition depth state) =
        continuousDuhamelScaleTransport physicalHierarchyLogStep
          (collaredOrbitDuhamelIntertwiner depth state)

theorem k62DynamicOrbitCertificate : K62DynamicOrbitCertificate where
  fixedParentCarrier := fun _ => le_top
  recurrentColumn := collaredOrbitMultiplicity_anchor_pos
  injectiveSynthesis := collaredOrbitSynthesis_injective
  dynamicTransition := collaredOrbitTransition_synthesis
  uniformIntertwinerBound := norm_collaredOrbitDuhamelIntertwiner_le_one
  dynamicSquare := collaredOrbitDuhamelIntertwiningSquare

/-! ## Exact-depth spaces are not falsely advertised as a filtration -/

/-- The optional cumulative filtration inside the same parent carrier.  It
is separated from the exact-depth orbit spaces because the latter need not
be nested. -/
def CollaredOrbitFiltration (depth : ℕ) :
    Submodule ℂ CollaredAPSourceProfileState :=
  ⨆ k : Fin (depth + 1), CollaredOrbitSpace k

theorem CollaredOrbitFiltration_mono
    {left right : ℕ} (hle : left ≤ right) :
    CollaredOrbitFiltration left ≤ CollaredOrbitFiltration right := by
  unfold CollaredOrbitFiltration
  refine iSup_le fun index => ?_
  let lifted : Fin (right + 1) :=
    ⟨index, lt_of_lt_of_le index.isLt (Nat.succ_le_succ hle)⟩
  simpa [lifted] using
    (le_iSup (fun k : Fin (right + 1) => CollaredOrbitSpace k) lifted)

end

end NativeCanonicalEulerCollaredAPDuhamelOrbitK62
end AnalyticEEP
end HatHull
end EEPRH
