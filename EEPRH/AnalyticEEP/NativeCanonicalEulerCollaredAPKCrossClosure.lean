import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPTwoComplex
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedSourceAwareDtNFiniteGate
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
import EEPRH.AnalyticEEP.NativeEulerAPFixedSourceWeylResponse

/-!
# Gate K3 closure on the collared AP cover

This file performs only the final Gate-K3 pass.  It lifts the already
authenticated source-to-role incidence and AP cellular boundary to the
memory-retaining `180/2430` collared cover, constructs the canonical fused
Euler current on that cover, and proves that it lies in the resulting graph
kernel.

The operator has three rows:

* the already proved theta-source stationarity row;
* the graph of the closed-form collared source-to-role incidence; and
* the graph of the collared cellular boundary.

The role row still carries the literal sixfold orientation character, and
the cellular row still carries the integral AP boundary signs.  No spectral
parameter is inserted into either row.  The canonical Mellin, Xi, physical
boundary, mixed DtN, and independent finite fixed-source Weyl reads are
unchanged by retaining the collar fibre.

The last statement is deliberately only a preservation theorem.  It does
not identify the independent fixed-source Weyl denominator with the theta
counterterm.  Gate K4, the anti-diagonal exclusion, positivity, a Xi-zero
specialization, the critical-line law, and RH are not entered here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPKCrossClosure

open scoped BigOperators RealInnerProductSpace
open CAPAPOrientedCellularChains
open CAPDirectedEdgePairRefinement
open NativeCanonicalEulerClosedFormCrossRoleStructuralCommutation
open NativeCanonicalEulerCollaredAPTwoComplex
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedSourceAwareDtNFiniteGate
open NativeCanonicalEulerPhysicalCollarFiberExtension
open NativeCanonicalEulerPhysicalCollarInclusionGate
open NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock
open NativeContinuousThetaCAPHilbertCarrier
open NativeCompletedXiEEP
open NativeEEPRoleLabelledHyperseam
open NativeEulerAPFixedSourceWeylResponse
open NativeEulerAPInfinitePrimeLogOperator
open NativeEulerCAPTileFirst
open NativeSpectralHatCoupling
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen

noncomputable section

set_option maxRecDepth 100000

/-! ## Analytic states on the memory-retaining cellular cover -/

abbrev CollaredAPSourceProfileState :=
  CollaredAP2FaceGenerator → ContinuousThetaCAPCoefficientHilbert

abbrev CollaredAPRoleProfileState :=
  CollaredAP2FaceGenerator → ContinuousThetaCAPCoefficientHilbert

abbrev CollaredAPEdgeProfileState :=
  CollaredAP2EdgeGenerator → ContinuousThetaCAPCoefficientHilbert

/-- Literal complex cast of the finite collared face substitution. -/
def collaredAPSubstitutionCoefficient
    (child parent : CollaredAP2FaceGenerator) : ℂ :=
  (collaredSubstitution2Integral child parent : ℂ)

/-- Topological inflation on the complete collared source carrier. -/
def collaredAPTopologicalInflationLinear :
    CollaredAPSourceProfileState →ₗ[ℂ] CollaredAPSourceProfileState where
  toFun state child :=
    ∑ parent : CollaredAP2FaceGenerator,
      collaredAPSubstitutionCoefficient child parent • state parent
  map_add' left right := by
    funext child
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' scalar state := by
    funext child
    change
      (∑ parent : CollaredAP2FaceGenerator,
          collaredAPSubstitutionCoefficient child parent •
            (scalar • state parent)) =
        scalar •
          ∑ parent : CollaredAP2FaceGenerator,
            collaredAPSubstitutionCoefficient child parent • state parent
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro parent _
    simp only [smul_smul]
    congr 1
    ring

/-- Sixfold role character read from the actual face retained by the
collared generator. -/
def collaredAPRoleCharacter
    (role : EEPPortRole) (face : CollaredAP2FaceGenerator) : ℂ :=
  apFaceRoleCharacter role (forgetCollaredAPFace face)

@[simp]
theorem norm_collaredAPRoleCharacter
    (role : EEPPortRole) (face : CollaredAP2FaceGenerator) :
    ‖collaredAPRoleCharacter role face‖ = 1 := by
  exact norm_apFaceRoleCharacter role (forgetCollaredAPFace face)

/-- Forced parent-to-child quotient character on the collared cover. -/
def collaredAPRoleTransitionPhase
    (role : EEPPortRole)
    (child parent : CollaredAP2FaceGenerator) : ℂ :=
  collaredAPRoleCharacter role child *
    star (collaredAPRoleCharacter role parent)

/-- Role-side transport on the same collared substitution matrix. -/
def collaredAPRoleTransportLinear
    (role : EEPPortRole) :
    CollaredAPRoleProfileState →ₗ[ℂ] CollaredAPRoleProfileState where
  toFun state child :=
    ∑ parent : CollaredAP2FaceGenerator,
      (collaredAPSubstitutionCoefficient child parent *
          collaredAPRoleTransitionPhase role child parent) •
        state parent
  map_add' left right := by
    funext child
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' scalar state := by
    funext child
    change
      (∑ parent : CollaredAP2FaceGenerator,
          (collaredAPSubstitutionCoefficient child parent *
              collaredAPRoleTransitionPhase role child parent) •
            (scalar • state parent)) =
        scalar •
          ∑ parent : CollaredAP2FaceGenerator,
            (collaredAPSubstitutionCoefficient child parent *
                collaredAPRoleTransitionPhase role child parent) •
              state parent
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro parent _
    simp only [smul_smul]
    congr 1
    ring

/-- The closed-form source-to-role incidence, now on all 180 collared
two-cells. -/
def collaredAPCrossRoleIncidenceLinear
    (role : EEPPortRole) :
    CollaredAPSourceProfileState →ₗ[ℂ] CollaredAPRoleProfileState where
  toFun state face :=
    collaredAPRoleCharacter role face •
      crossRoleSourceInjectionProfileCLM (state face)
  map_add' left right := by
    funext face
    simp [map_add, smul_add]
  map_smul' scalar state := by
    funext face
    simp [map_smul, smul_smul, mul_comm]

theorem star_collaredAPRoleCharacter_mul_self
    (role : EEPPortRole) (face : CollaredAP2FaceGenerator) :
    star (collaredAPRoleCharacter role face) *
        collaredAPRoleCharacter role face = 1 := by
  rw [show star (collaredAPRoleCharacter role face) =
      starRingEnd ℂ (collaredAPRoleCharacter role face) by rfl]
  rw [Complex.conj_mul', norm_collaredAPRoleCharacter]
  norm_num

/-- Rewired structural square on the expanded collared coordinates.  Every
substitution coefficient and orientation sign remains literal. -/
theorem collaredAPCrossRoleIncidence_substitution_naturality
    (role : EEPPortRole)
    (state : CollaredAPSourceProfileState) :
    collaredAPCrossRoleIncidenceLinear role
        (collaredAPTopologicalInflationLinear state) =
      collaredAPRoleTransportLinear role
        (collaredAPCrossRoleIncidenceLinear role state) := by
  funext child
  change
    collaredAPRoleCharacter role child •
        crossRoleSourceInjectionProfileCLM
          (∑ parent : CollaredAP2FaceGenerator,
            collaredAPSubstitutionCoefficient child parent •
              state parent) =
      ∑ parent : CollaredAP2FaceGenerator,
        (collaredAPSubstitutionCoefficient child parent *
            collaredAPRoleTransitionPhase role child parent) •
          (collaredAPRoleCharacter role parent •
            crossRoleSourceInjectionProfileCLM (state parent))
  rw [map_sum]
  simp_rw [map_smul]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro parent _
  rw [smul_smul, smul_smul]
  congr 1
  unfold collaredAPRoleTransitionPhase
  calc
    collaredAPRoleCharacter role child *
        collaredAPSubstitutionCoefficient child parent =
        collaredAPSubstitutionCoefficient child parent *
          collaredAPRoleCharacter role child * 1 := by ring
    _ = collaredAPSubstitutionCoefficient child parent *
          collaredAPRoleCharacter role child *
            (star (collaredAPRoleCharacter role parent) *
              collaredAPRoleCharacter role parent) := by
          rw [star_collaredAPRoleCharacter_mul_self]
    _ = collaredAPSubstitutionCoefficient child parent *
          (collaredAPRoleCharacter role child *
            star (collaredAPRoleCharacter role parent)) *
          collaredAPRoleCharacter role parent := by ring

/-- The collared AP cellular boundary acting on Hilbert-valued profiles. -/
def collaredAPBoundaryLinear :
    CollaredAPSourceProfileState →ₗ[ℂ] CollaredAPEdgeProfileState where
  toFun state edge :=
    ∑ face : CollaredAP2FaceGenerator,
      (collaredBoundary2Integral edge face : ℂ) • state face
  map_add' left right := by
    funext edge
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' scalar state := by
    funext edge
    change
      (∑ face : CollaredAP2FaceGenerator,
          (collaredBoundary2Integral edge face : ℂ) •
            (scalar • state face)) =
        scalar •
          ∑ face : CollaredAP2FaceGenerator,
            (collaredBoundary2Integral edge face : ℂ) • state face
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro face _
    simp only [smul_smul]
    congr 1
    ring

/-- Stationary finite-depth iteration; no frontier enumeration occurs. -/
def collaredAPTopologicalInflationIterate :
    ℕ → CollaredAPSourceProfileState → CollaredAPSourceProfileState
  | 0 => id
  | depth + 1 =>
      collaredAPTopologicalInflationLinear ∘
        collaredAPTopologicalInflationIterate depth

/-- Corresponding role transport at every depth. -/
def collaredAPRoleTransportIterate
    (role : EEPPortRole) :
    ℕ → CollaredAPRoleProfileState → CollaredAPRoleProfileState
  | 0 => id
  | depth + 1 =>
      collaredAPRoleTransportLinear role ∘
        collaredAPRoleTransportIterate role depth

theorem collaredAPCrossRoleIncidence_substitution_naturality_iterate
    (role : EEPPortRole) (depth : ℕ)
    (state : CollaredAPSourceProfileState) :
    collaredAPCrossRoleIncidenceLinear role
        (collaredAPTopologicalInflationIterate depth state) =
      collaredAPRoleTransportIterate role depth
        (collaredAPCrossRoleIncidenceLinear role state) := by
  induction depth with
  | zero => rfl
  | succ depth inductionHypothesis =>
      change
        collaredAPCrossRoleIncidenceLinear role
            (collaredAPTopologicalInflationLinear
              (collaredAPTopologicalInflationIterate depth state)) =
          collaredAPRoleTransportLinear role
            (collaredAPRoleTransportIterate role depth
              (collaredAPCrossRoleIncidenceLinear role state))
      rw [collaredAPCrossRoleIncidence_substitution_naturality,
        inductionHypothesis]

/-! ## Canonical phase-5 insertion -/

/-- Root collared face selected by the authenticated phase-5 convention:
contact state zero, global frame zero, positive incident side. -/
def canonicalPhase5CollaredAPFace : CollaredAP2FaceGenerator :=
  ((⟨0, by decide⟩, 0), 0)

/-- The selected state is literally the normalized phase-5 `F/H` seed,
not an arbitrary point of the fifteen-state cover. -/
theorem canonicalPhase5CollaredAPFace_state :
    physicalCollarPair canonicalPhase5CollaredAPFace.1.1 =
      normalizeCAPPointedTilePair
        (hMiddleSeedPair .orientation5) := by
  decide

/-- A profile inserted at the selected phase-5 collared face. -/
def canonicalCollaredAPSingleton
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    CollaredAPSourceProfileState :=
  fun face => if face = canonicalPhase5CollaredAPFace then profile else 0

/-- The insertion preserves the positive finite profile energy exactly. -/
theorem canonicalCollaredAPSingleton_energy
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    (∑ face : CollaredAP2FaceGenerator,
        ‖canonicalCollaredAPSingleton profile face‖ ^ 2) =
      ‖profile‖ ^ 2 := by
  classical
  rw [Finset.sum_eq_single canonicalPhase5CollaredAPFace]
  · simp [canonicalCollaredAPSingleton]
  · intro other _ hne
    simp [canonicalCollaredAPSingleton, hne]
  · simp

/-- Canonical source profile on the collared hierarchy at depth `n`. -/
def canonicalCollaredAPSourceProfile
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) : CollaredAPSourceProfileState :=
  collaredAPTopologicalInflationIterate depth
    (canonicalCollaredAPSingleton (fusedThetaSourceProfile cutoff))

/-! ## The expanded graph operator and canonical current -/

/-- One current in the expanded memory-rich Gate-K3 layout. -/
structure CollaredAPFusedKCrossCurrent (sigma tau : ℝ) where
  cutoff : FusedHodgeThetaCutoff sigma tau
  sourceProfile : CollaredAPSourceProfileState
  roleProfile : EEPPortRole → CollaredAPRoleProfileState
  edgeProfile : CollaredAPEdgeProfileState

/-- Three rows of the Gate-K3 graph operator. -/
@[ext]
structure CollaredAPFusedKCrossRows where
  sourceStationarity : SpectralHatHilbert
  roleGraph : EEPPortRole → CollaredAPRoleProfileState
  cellularGraph : CollaredAPEdgeProfileState

instance : Zero CollaredAPFusedKCrossRows where
  zero :=
    { sourceStationarity := 0
      roleGraph := fun _ _ => 0
      cellularGraph := fun _ => 0 }

/-- `K_cross,n`: the product of the already authenticated source row and the
two collared graph rows.  The depth is carried by the input current; the
stationary finite operator itself is parameter-independent. -/
def collaredAPFusedKCross
    {sigma tau : ℝ}
    (current : CollaredAPFusedKCrossCurrent sigma tau) :
    CollaredAPFusedKCrossRows where
  sourceStationarity :=
    thetaSourceAwareIncidence
      (carrierThetaSourceAwareCurrent current.cutoff.carrier.tile)
  roleGraph := fun role face =>
    current.roleProfile role face -
      collaredAPCrossRoleIncidenceLinear role current.sourceProfile face
  cellularGraph := fun edge =>
    current.edgeProfile edge -
      collaredAPBoundaryLinear current.sourceProfile edge

/-- Canonical fused Euler/theta current in the expanded collared layout. -/
def canonicalCollaredAPFusedKCrossCurrent
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) : CollaredAPFusedKCrossCurrent sigma tau where
  cutoff := cutoff
  sourceProfile := canonicalCollaredAPSourceProfile cutoff depth
  roleProfile := fun role =>
    collaredAPCrossRoleIncidenceLinear role
      (canonicalCollaredAPSourceProfile cutoff depth)
  edgeProfile :=
    collaredAPBoundaryLinear
      (canonicalCollaredAPSourceProfile cutoff depth)

/-- Canonical kernel membership.  The only non-definitional row is the
previously proved source stationarity theorem. -/
theorem collaredAPFusedKCross_canonical_eq_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) :
    collaredAPFusedKCross
        (canonicalCollaredAPFusedKCrossCurrent cutoff depth) = 0 := by
  apply CollaredAPFusedKCrossRows.ext
  · exact thetaSourceAwareIncidence_carrier_eq_zero cutoff.carrier.tile
  · funext role face
    change
      collaredAPCrossRoleIncidenceLinear role
          (canonicalCollaredAPSourceProfile cutoff depth) face -
        collaredAPCrossRoleIncidenceLinear role
          (canonicalCollaredAPSourceProfile cutoff depth) face = 0
    exact sub_self _
  · funext edge
    change
      collaredAPBoundaryLinear
          (canonicalCollaredAPSourceProfile cutoff depth) edge -
        collaredAPBoundaryLinear
          (canonicalCollaredAPSourceProfile cutoff depth) edge = 0
    exact sub_self _

/-! ## Exact preservation of the canonical cyclic reads -/

def collaredAPFusedMellinRead
    {sigma tau : ℝ}
    (current : CollaredAPFusedKCrossCurrent sigma tau)
    (depth : ℕ) :=
  fusedNormalizedSourceAt current.cutoff.carrier depth primeCell 1

def collaredAPFusedXiRead
    {sigma tau : ℝ}
    (current : CollaredAPFusedKCrossCurrent sigma tau)
    (depth : ℕ) :=
  fusedNormalizedSourceAt current.cutoff.carrier depth boundaryCell 0

def collaredAPFusedDtNRead
    {sigma tau : ℝ}
    (current : CollaredAPFusedKCrossCurrent sigma tau) : ℝ :=
  thetaSourceAwareBoundaryResponse
    (carrierThetaSourceAwareCurrent current.cutoff.carrier.tile)

def collaredAPFusedPhysicalBoundaryRead
    {sigma tau : ℝ}
    (current : CollaredAPFusedKCrossCurrent sigma tau) :=
  fusedPhysicalAPBoundary current.cutoff.carrier

/-- The independent fixed-source finite Weyl response is retained without
alteration.  This read deliberately does not assert a theta realization. -/
def collaredAPFusedFiniteWeylRead
    {sigma tau : ℝ}
    (_current : CollaredAPFusedKCrossCurrent sigma tau)
    (primeCutoff : ℕ) (source : InfinitePrimeLogHilbert)
    (anchor : ℝ) (z : ℂ) : ℂ :=
  finiteFixedSourceWeylDenominator primeCutoff source anchor z

theorem collaredAPFusedMellinRead_canonical
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (carrierDepth collaredDepth : ℕ) :
    collaredAPFusedMellinRead
        (canonicalCollaredAPFusedKCrossCurrent cutoff collaredDepth)
        carrierDepth = pairedMellinIntegral sigma tau := by
  exact fusedNormalizedMellin_eq_paired cutoff.carrier carrierDepth

theorem collaredAPFusedXiRead_canonical
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (carrierDepth collaredDepth : ℕ) :
    collaredAPFusedXiRead
        (canonicalCollaredAPFusedKCrossCurrent cutoff collaredDepth)
        carrierDepth = nativeXiEEP sigma tau := by
  exact fusedNormalizedBoundary_eq_nativeXi cutoff.carrier carrierDepth

theorem collaredAPFusedDtNRead_canonical
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (collaredDepth : ℕ) :
    collaredAPFusedDtNRead
        (canonicalCollaredAPFusedKCrossCurrent cutoff collaredDepth) =
      thetaSourceAwareBoundaryResponse
        (carrierThetaSourceAwareCurrent cutoff.carrier.tile) :=
  rfl

theorem collaredAPFusedPhysicalBoundaryRead_canonical
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (collaredDepth : ℕ) :
    collaredAPFusedPhysicalBoundaryRead
        (canonicalCollaredAPFusedKCrossCurrent cutoff collaredDepth) =
      hMiddleRoleScaleBoundary := by
  exact fusedPhysicalAPBoundary_eq_coloured cutoff.carrier

theorem collaredAPFusedFiniteWeylRead_canonical
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (collaredDepth primeCutoff : ℕ)
    (source : InfinitePrimeLogHilbert) (anchor : ℝ) (z : ℂ) :
    collaredAPFusedFiniteWeylRead
        (canonicalCollaredAPFusedKCrossCurrent cutoff collaredDepth)
        primeCutoff source anchor z =
      finiteFixedSourceWeylDenominator primeCutoff source anchor z :=
  rfl

/-- Constructive K3 closure certificate.  It records kernel membership,
collared naturality, the root energy isometry, and exact preservation of the
canonical cyclic reads.  The Weyl field is preservation only, not the still
separate theta/Weyl realization statement. -/
structure CollaredAPKCrossK3ClosureCertificate : Prop where
  collaredNaturality :
    ∀ role depth state,
      collaredAPCrossRoleIncidenceLinear role
          (collaredAPTopologicalInflationIterate depth state) =
        collaredAPRoleTransportIterate role depth
          (collaredAPCrossRoleIncidenceLinear role state)
  canonicalKernel :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) depth,
      collaredAPFusedKCross
          (canonicalCollaredAPFusedKCrossCurrent cutoff depth) = 0
  rootEnergyIsometry :
    ∀ profile : ContinuousThetaCAPCoefficientHilbert,
      (∑ face : CollaredAP2FaceGenerator,
          ‖canonicalCollaredAPSingleton profile face‖ ^ 2) =
        ‖profile‖ ^ 2
  mellinPreserved :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      carrierDepth collaredDepth,
      collaredAPFusedMellinRead
          (canonicalCollaredAPFusedKCrossCurrent cutoff collaredDepth)
          carrierDepth = pairedMellinIntegral sigma tau
  xiPreserved :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      carrierDepth collaredDepth,
      collaredAPFusedXiRead
          (canonicalCollaredAPFusedKCrossCurrent cutoff collaredDepth)
          carrierDepth = nativeXiEEP sigma tau
  dtnPreserved :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      collaredDepth,
      collaredAPFusedDtNRead
          (canonicalCollaredAPFusedKCrossCurrent cutoff collaredDepth) =
        thetaSourceAwareBoundaryResponse
          (carrierThetaSourceAwareCurrent cutoff.carrier.tile)
  finiteWeylPreserved :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      collaredDepth primeCutoff source anchor z,
      collaredAPFusedFiniteWeylRead
          (canonicalCollaredAPFusedKCrossCurrent cutoff collaredDepth)
          primeCutoff source anchor z =
        finiteFixedSourceWeylDenominator primeCutoff source anchor z

theorem collaredAPKCrossK3ClosureCertificate :
    CollaredAPKCrossK3ClosureCertificate where
  collaredNaturality :=
    collaredAPCrossRoleIncidence_substitution_naturality_iterate
  canonicalKernel := collaredAPFusedKCross_canonical_eq_zero
  rootEnergyIsometry := canonicalCollaredAPSingleton_energy
  mellinPreserved := collaredAPFusedMellinRead_canonical
  xiPreserved := collaredAPFusedXiRead_canonical
  dtnPreserved := collaredAPFusedDtNRead_canonical
  finiteWeylPreserved := collaredAPFusedFiniteWeylRead_canonical

end

end NativeCanonicalEulerCollaredAPKCrossClosure
end AnalyticEEP
end HatHull
end EEPRH
