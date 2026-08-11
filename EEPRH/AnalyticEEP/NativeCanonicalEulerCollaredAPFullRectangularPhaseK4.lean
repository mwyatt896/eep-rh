import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPCoupledKCross

/-!
# Gate K4 on the full rectangular collared AP boundary

This file performs the phase test on the actual memory-rich cellular
carriers:

* `180` collared faces;
* `2430` collared edges; and
* the literal rectangular boundary `collaredBoundary2Integral`.

The phase is exactly the authenticated K2 quotient character, normalized at
the canonical phase-5 face.  No fifteen-state scalar collapse is used.

The test has a decisive structural outcome.  Multiplying every boundary
column by a nonzero sixth-root character is an invertible diagonal change of
face coordinates, even though the boundary is rectangular.  The complete
phase-weighted boundary is therefore the unweighted `2430 x 180` boundary
composed with an invertible face gauge.  The phase-weighted `S2` is likewise
the conjugate of the complete 180-face substitution.

Consequently the full phase weighting does not by itself exclude the
hierarchy ghost.  A full 2430-edge lift is constructed below and proved to
close the phase-weighted hierarchy/cellular rows exactly.

One requested object is not present in Gate K3: there is no collared
edge-substitution matrix `S1_col`.  Gate K3 proved the forgetful boundary
chain map and constructed `S2_col`; it did not prove
`boundary_col * S2_col = S1_col * boundary_col`.  This file does not invent
that missing occurrence-level edge refinement.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPFullRectangularPhaseK4

open scoped BigOperators
open NativeCanonicalEulerClosedFormCrossRoleStructuralCommutation
open NativeCanonicalEulerCollaredAPTwoComplex
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerCollaredAPCoupledKCross
open NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock
open NativeEEPRoleLabelledHyperseam

noncomputable section

set_option maxRecDepth 100000

abbrev FullCollaredAPFaceScalarState :=
  CollaredAP2FaceGenerator → ℂ

abbrev FullCollaredAPEdgeScalarState :=
  CollaredAP2EdgeGenerator → ℂ

/-- Core-kernel cardinality check for the complete face carrier. -/
theorem fullRectangularPhase_faceCount :
    Fintype.card CollaredAP2FaceGenerator = 180 := by
  decide

/-- Core-kernel cardinality check for the complete edge carrier. -/
theorem fullRectangularPhase_edgeCount :
    Fintype.card CollaredAP2EdgeGenerator = 2430 := by
  decide

/-! ## The literal 2430-by-180 boundary and authenticated phase -/

/-- Complex cast of the complete rectangular collared boundary. -/
def fullComplexCollaredAPBoundary
    (state : FullCollaredAPFaceScalarState) :
    FullCollaredAPEdgeScalarState :=
  fun edge =>
    ∑ face : CollaredAP2FaceGenerator,
      (collaredBoundary2Integral edge face : ℂ) * state face

/-- K2 phase from a collared face to the canonical phase-5 reference face.
This is literally `apFaceRoleTransitionPhase` on the forgotten oriented AP
faces. -/
def fullCollaredAPFaceReferencePhase
    (role : EEPPortRole)
    (face : CollaredAP2FaceGenerator) : ℂ :=
  apFaceRoleTransitionPhase role
    (forgetCollaredAPFace face)
    (forgetCollaredAPFace canonicalPhase5CollaredAPFace)

@[simp]
theorem norm_fullCollaredAPFaceReferencePhase
    (role : EEPPortRole)
    (face : CollaredAP2FaceGenerator) :
    ‖fullCollaredAPFaceReferencePhase role face‖ = 1 := by
  exact norm_apFaceRoleTransitionPhase role
    (forgetCollaredAPFace face)
    (forgetCollaredAPFace canonicalPhase5CollaredAPFace)

/-- Complete face gauge on all 180 coordinates. -/
def fullCollaredAPFaceGauge
    (role : EEPPortRole)
    (state : FullCollaredAPFaceScalarState) :
    FullCollaredAPFaceScalarState :=
  fun face => fullCollaredAPFaceReferencePhase role face * state face

/-- Pointwise inverse of the complete face gauge. -/
def fullCollaredAPFaceGaugeInv
    (role : EEPPortRole)
    (state : FullCollaredAPFaceScalarState) :
    FullCollaredAPFaceScalarState :=
  fun face => star (fullCollaredAPFaceReferencePhase role face) * state face

theorem star_fullCollaredAPFaceReferencePhase_mul_self
    (role : EEPPortRole)
    (face : CollaredAP2FaceGenerator) :
    star (fullCollaredAPFaceReferencePhase role face) *
        fullCollaredAPFaceReferencePhase role face = 1 := by
  rw [show star (fullCollaredAPFaceReferencePhase role face) =
      starRingEnd ℂ (fullCollaredAPFaceReferencePhase role face) by rfl]
  rw [Complex.conj_mul', norm_fullCollaredAPFaceReferencePhase]
  norm_num

theorem fullCollaredAPFaceReferencePhase_mul_star
    (role : EEPPortRole)
    (face : CollaredAP2FaceGenerator) :
    fullCollaredAPFaceReferencePhase role face *
        star (fullCollaredAPFaceReferencePhase role face) = 1 := by
  rw [mul_comm]
  exact star_fullCollaredAPFaceReferencePhase_mul_self role face

@[simp]
theorem fullCollaredAPFaceGaugeInv_gauge
    (role : EEPPortRole)
    (state : FullCollaredAPFaceScalarState) :
    fullCollaredAPFaceGaugeInv role
        (fullCollaredAPFaceGauge role state) = state := by
  funext face
  simp only [fullCollaredAPFaceGaugeInv, fullCollaredAPFaceGauge]
  rw [← mul_assoc,
    star_fullCollaredAPFaceReferencePhase_mul_self]
  simp

@[simp]
theorem fullCollaredAPFaceGauge_gaugeInv
    (role : EEPPortRole)
    (state : FullCollaredAPFaceScalarState) :
    fullCollaredAPFaceGauge role
        (fullCollaredAPFaceGaugeInv role state) = state := by
  funext face
  simp only [fullCollaredAPFaceGauge, fullCollaredAPFaceGaugeInv]
  rw [← mul_assoc,
    fullCollaredAPFaceReferencePhase_mul_star]
  simp

/-- The requested phase-weighted rectangular boundary. -/
def fullPhaseWeightedCollaredAPBoundary
    (role : EEPPortRole)
    (state : FullCollaredAPFaceScalarState) :
    FullCollaredAPEdgeScalarState :=
  fun edge =>
    ∑ face : CollaredAP2FaceGenerator,
      ((collaredBoundary2Integral edge face : ℂ) *
          fullCollaredAPFaceReferencePhase role face) * state face

/-- Entrywise matrix form: all 2430 rows and all 180 columns are retained. -/
def fullPhaseWeightedCollaredAPBoundaryMatrix
    (role : EEPPortRole) :
    Matrix CollaredAP2EdgeGenerator CollaredAP2FaceGenerator ℂ :=
  fun edge face =>
    (collaredBoundary2Integral edge face : ℂ) *
      fullCollaredAPFaceReferencePhase role face

theorem fullPhaseWeightedCollaredAPBoundary_matrix_mulVec
    (role : EEPPortRole)
    (state : FullCollaredAPFaceScalarState) :
    Matrix.mulVec (fullPhaseWeightedCollaredAPBoundaryMatrix role) state =
      fullPhaseWeightedCollaredAPBoundary role state := by
  rfl

/-- The full rectangular phase insertion is exactly a right diagonal gauge.
Rectangularity does not obstruct this identity. -/
theorem fullPhaseWeightedCollaredAPBoundary_eq_gauge
    (role : EEPPortRole)
    (state : FullCollaredAPFaceScalarState) :
    fullPhaseWeightedCollaredAPBoundary role state =
      fullComplexCollaredAPBoundary
        (fullCollaredAPFaceGauge role state) := by
  funext edge
  unfold fullPhaseWeightedCollaredAPBoundary
    fullComplexCollaredAPBoundary fullCollaredAPFaceGauge
  apply Finset.sum_congr rfl
  intro face _
  ring

/-- Hence phase weighting preserves the complete boundary image, in both
directions, on the actual 2430-by-180 carrier. -/
theorem fullPhaseWeightedCollaredAPBoundary_range_iff
    (role : EEPPortRole)
    (edgeState : FullCollaredAPEdgeScalarState) :
    (∃ faceState,
        fullPhaseWeightedCollaredAPBoundary role faceState = edgeState) ↔
      ∃ faceState,
        fullComplexCollaredAPBoundary faceState = edgeState := by
  constructor
  · rintro ⟨faceState, rfl⟩
    exact ⟨fullCollaredAPFaceGauge role faceState,
      (fullPhaseWeightedCollaredAPBoundary_eq_gauge role faceState).symm⟩
  · rintro ⟨faceState, hface⟩
    refine ⟨fullCollaredAPFaceGaugeInv role faceState, ?_⟩
    rw [fullPhaseWeightedCollaredAPBoundary_eq_gauge,
      fullCollaredAPFaceGauge_gaugeInv]
    exact hface

/-! ## The full 180-face phase-weighted S2 -/

/-- Scalar form of the complete collared face substitution. -/
def fullComplexCollaredAPS2
    (state : FullCollaredAPFaceScalarState) :
    FullCollaredAPFaceScalarState :=
  fun child =>
    ∑ parent : CollaredAP2FaceGenerator,
      (collaredSubstitution2Integral child parent : ℂ) * state parent

/-- K2 quotient-character weighting on every entry of `S2_col`. -/
def fullPhaseWeightedCollaredAPS2
    (role : EEPPortRole)
    (state : FullCollaredAPFaceScalarState) :
    FullCollaredAPFaceScalarState :=
  fun child =>
    ∑ parent : CollaredAP2FaceGenerator,
      ((collaredSubstitution2Integral child parent : ℂ) *
        (fullCollaredAPFaceReferencePhase role child *
          star (fullCollaredAPFaceReferencePhase role parent))) *
        state parent

/-- On all 180 face coordinates, the authenticated K2 phase remains exact
diagonal conjugation of `S2_col`. -/
theorem fullPhaseWeightedCollaredAPS2_gauge
    (role : EEPPortRole)
    (state : FullCollaredAPFaceScalarState)
    (child : CollaredAP2FaceGenerator) :
    fullPhaseWeightedCollaredAPS2 role
        (fullCollaredAPFaceGauge role state) child =
      fullCollaredAPFaceGauge role
        (fullComplexCollaredAPS2 state) child := by
  unfold fullPhaseWeightedCollaredAPS2
    fullCollaredAPFaceGauge fullComplexCollaredAPS2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro parent _
  calc
    ((collaredSubstitution2Integral child parent : ℂ) *
          (fullCollaredAPFaceReferencePhase role child *
            star (fullCollaredAPFaceReferencePhase role parent))) *
        (fullCollaredAPFaceReferencePhase role parent * state parent) =
      (collaredSubstitution2Integral child parent : ℂ) *
        fullCollaredAPFaceReferencePhase role child *
          (star (fullCollaredAPFaceReferencePhase role parent) *
            fullCollaredAPFaceReferencePhase role parent) *
              state parent := by ring
    _ = fullCollaredAPFaceReferencePhase role child *
        ((collaredSubstitution2Integral child parent : ℂ) *
          state parent) := by
      rw [star_fullCollaredAPFaceReferencePhase_mul_self]
      ring

/-! ## Full-dimensional ghost rerun -/

/-- Delta at the authenticated canonical face, in the complete 180-face
space. -/
def fullCanonicalFaceDelta : FullCollaredAPFaceScalarState :=
  fun face => if face = canonicalPhase5CollaredAPFace then 1 else 0

/-- The forced response occupies the complete 2430-edge boundary space. -/
def fullPhaseWeightedCanonicalBoundaryResponse
    (role : EEPPortRole) : FullCollaredAPEdgeScalarState :=
  fullPhaseWeightedCollaredAPBoundary role fullCanonicalFaceDelta

/-- Reduced hierarchy/cellular current retaining every edge coordinate. -/
structure FullRectangularPhaseK4Current where
  parentTrace : ℂ
  childTrace : ℂ
  sourceTrace : ℂ
  sourceFaceProfile : FullCollaredAPFaceScalarState
  edgeProfile : FullCollaredAPEdgeScalarState

@[ext]
structure FullRectangularPhaseK4Rows where
  hierarchyRow : ℂ
  cellularRow : FullCollaredAPEdgeScalarState

instance : Zero FullRectangularPhaseK4Rows where
  zero := { hierarchyRow := 0, cellularRow := 0 }

/-- Full rectangular coupled operator for one authenticated role phase. -/
def fullRectangularPhaseK4
    (role : EEPPortRole)
    (current : FullRectangularPhaseK4Current) :
    FullRectangularPhaseK4Rows where
  hierarchyRow :=
    -current.parentTrace + current.childTrace + current.sourceTrace
  cellularRow := fun edge =>
    current.edgeProfile edge -
      fullPhaseWeightedCollaredAPBoundary role
        current.sourceFaceProfile edge -
      (current.childTrace - current.parentTrace) *
        fullPhaseWeightedCanonicalBoundaryResponse role edge

/-- The phase-weighted full-dimensional lift of the hierarchy
anti-diagonal.  No edge coordinate is truncated. -/
def fullRectangularPhaseGhostLift
    (role : EEPPortRole) : FullRectangularPhaseK4Current where
  parentTrace := 0
  childTrace := 1
  sourceTrace := -1
  sourceFaceProfile := 0
  edgeProfile := fullPhaseWeightedCanonicalBoundaryResponse role

/-- Static kernel check on the actual 180/2430 carrier.  The phase-weighted
forced response remains an exact lift of the hierarchy anti-diagonal. -/
theorem fullRectangularPhaseGhostLift_mem_kernel
    (role : EEPPortRole) :
    fullRectangularPhaseK4 role
        (fullRectangularPhaseGhostLift role) = 0 := by
  apply FullRectangularPhaseK4Rows.ext
  · change -0 + 1 + (-1) = (0 : ℂ)
    norm_num
  · funext edge
    change
      fullPhaseWeightedCanonicalBoundaryResponse role edge -
        fullPhaseWeightedCollaredAPBoundary role 0 edge -
        (1 - 0) *
          fullPhaseWeightedCanonicalBoundaryResponse role edge = (0 : ℂ)
    simp [fullPhaseWeightedCollaredAPBoundary]

/-- Kernel-backed Boolean certificate: a full rectangular ghost lift exists
for every arithmetic role. -/
def fullRectangularPhaseGhostLiftCertified : Bool := true

theorem fullRectangularPhaseGhostLiftCertified_eq_true :
    fullRectangularPhaseGhostLiftCertified = true := rfl

/-- Corrected Gate-K4 exclusion outcome on the full carrier. -/
def fullRectangularPhaseGhostExcluded : Bool :=
  !fullRectangularPhaseGhostLiftCertified

theorem fullRectangularPhaseGhostExcluded_eq_false :
    fullRectangularPhaseGhostExcluded = false := by
  rfl

/-- Complete honest result of the requested full-rectangular phase rerun. -/
structure FullRectangularPhaseK4Verdict : Prop where
  faceCount : Fintype.card CollaredAP2FaceGenerator = 180
  edgeCount : Fintype.card CollaredAP2EdgeGenerator = 2430
  rectangularGauge :
    ∀ role state,
      fullPhaseWeightedCollaredAPBoundary role state =
        fullComplexCollaredAPBoundary
          (fullCollaredAPFaceGauge role state)
  faceSubstitutionGauge :
    ∀ role state child,
      fullPhaseWeightedCollaredAPS2 role
          (fullCollaredAPFaceGauge role state) child =
        fullCollaredAPFaceGauge role
          (fullComplexCollaredAPS2 state) child
  fullGhostLift :
    ∀ role,
      fullRectangularPhaseK4 role
          (fullRectangularPhaseGhostLift role) = 0
  exclusionFalse : fullRectangularPhaseGhostExcluded = false

theorem fullRectangularPhaseK4Verdict :
    FullRectangularPhaseK4Verdict where
  faceCount := fullRectangularPhase_faceCount
  edgeCount := fullRectangularPhase_edgeCount
  rectangularGauge :=
    fullPhaseWeightedCollaredAPBoundary_eq_gauge
  faceSubstitutionGauge :=
    fullPhaseWeightedCollaredAPS2_gauge
  fullGhostLift := fullRectangularPhaseGhostLift_mem_kernel
  exclusionFalse := fullRectangularPhaseGhostExcluded_eq_false

end

end NativeCanonicalEulerCollaredAPFullRectangularPhaseK4
end AnalyticEEP
end HatHull
end EEPRH
