import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPCoupledKCross

/-!
# Gate K4: face-driven collared edge refinement

This file removes the independent collared edge variable.  A physical edge
profile is obtained only by refining a memory-rich collared face profile and
then applying the literal cellular boundary:

`edgeRefinement = partial2_col o S2_col`.

The hierarchy is consequently carried by full collared face profiles.  Its
child is constrained to be the authenticated face refinement of its parent;
the cellular row is the boundary image of that same equation.  Thus the
arithmetic source, contact memory, AP face, chiral frame, and physical edge
response remain in one carrier.

No standalone `S1_col`, free edge lift, Xi-zero premise, critical-line
statement, or RH assumption is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPFaceDrivenK4

open scoped BigOperators
open NativeCanonicalEulerCollaredAPTwoComplex
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerCollaredAPCoupledKCross
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock
open NativeEEPRoleLabelledHyperseam
open NativeSpectralHatCoupling

noncomputable section

/-! ## The dependent face-to-edge operator -/

/-- The requested dependent edge refinement `partial2_col (S2_col state)`.
There is no edge argument in the input carrier. -/
def collaredAPFaceDrivenEdgeRefinement
    (state : CollaredAPSourceProfileState) :
    CollaredAPEdgeProfileState :=
  collaredAPBoundaryLinear
    (collaredAPTopologicalInflationLinear state)

/-- The boundary of a proposed child face profile. -/
def collaredAPChildBoundary
    (state : CollaredAPSourceProfileState) :
    CollaredAPEdgeProfileState :=
  collaredAPBoundaryLinear state

/-- A current whose edge response is dependent data.  Parent, child, and
source are full collared face profiles, rather than three unrelated scalar
traces. -/
structure FaceDrivenCollaredAPK4Current (sigma tau : ℝ) where
  cutoff : FusedHodgeThetaCutoff sigma tau
  parentProfile : CollaredAPSourceProfileState
  childProfile : CollaredAPSourceProfileState
  sourceProfile : CollaredAPSourceProfileState
  roleProfile : EEPPortRole → CollaredAPRoleProfileState

/-- Rows of the dependent operator.  The last row is the literal boundary
pushforward of the refinement row. -/
@[ext]
structure FaceDrivenCollaredAPK4Rows where
  sourceStationarity : SpectralHatHilbert
  hierarchyRow : CollaredAPSourceProfileState
  refinementRow : CollaredAPSourceProfileState
  roleGraph : EEPPortRole → CollaredAPRoleProfileState
  cellularGraph : CollaredAPEdgeProfileState

instance : Zero FaceDrivenCollaredAPK4Rows where
  zero :=
    { sourceStationarity := 0
      hierarchyRow := 0
      refinementRow := 0
      roleGraph := fun _ _ => 0
      cellularGraph := 0 }

/-- `K_cross` with no independent edge column. -/
def faceDrivenCollaredAPK4
    {sigma tau : ℝ}
    (current : FaceDrivenCollaredAPK4Current sigma tau) :
    FaceDrivenCollaredAPK4Rows where
  sourceStationarity :=
    thetaSourceAwareIncidence
      (carrierThetaSourceAwareCurrent current.cutoff.carrier.tile)
  hierarchyRow := fun face =>
    -current.parentProfile face + current.childProfile face +
      current.sourceProfile face
  refinementRow := fun face =>
    current.childProfile face -
      collaredAPTopologicalInflationLinear current.parentProfile face
  roleGraph := fun role face =>
    current.roleProfile role face -
      collaredAPCrossRoleIncidenceLinear role current.parentProfile face
  cellularGraph := fun edge =>
    collaredAPChildBoundary current.childProfile edge -
      collaredAPFaceDrivenEdgeRefinement current.parentProfile edge

/-- The cellular row is exactly the boundary of the face-refinement row. -/
theorem faceDriven_cellularGraph_eq_boundary_refinementRow
    {sigma tau : ℝ}
    (current : FaceDrivenCollaredAPK4Current sigma tau) :
    (faceDrivenCollaredAPK4 current).cellularGraph =
      collaredAPBoundaryLinear
        (faceDrivenCollaredAPK4 current).refinementRow := by
  funext edge
  simp only [faceDrivenCollaredAPK4, collaredAPChildBoundary,
    collaredAPFaceDrivenEdgeRefinement]
  change
    (collaredAPBoundaryLinear current.childProfile -
        collaredAPBoundaryLinear
          (collaredAPTopologicalInflationLinear current.parentProfile)) edge =
      collaredAPBoundaryLinear
        (current.childProfile -
          collaredAPTopologicalInflationLinear current.parentProfile) edge
  rw [map_sub]

/-! ## The canonical fused current -/

@[simp]
theorem canonicalCollaredAPSourceProfile_succ
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) :
    canonicalCollaredAPSourceProfile cutoff (depth + 1) =
      collaredAPTopologicalInflationLinear
        (canonicalCollaredAPSourceProfile cutoff depth) := by
  rfl

/-- The canonical current uses two consecutive, authenticated hierarchy
levels.  Its source is their exact additive difference. -/
def canonicalFaceDrivenCollaredAPK4Current
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) : FaceDrivenCollaredAPK4Current sigma tau where
  cutoff := cutoff
  parentProfile := canonicalCollaredAPSourceProfile cutoff depth
  childProfile := canonicalCollaredAPSourceProfile cutoff (depth + 1)
  sourceProfile :=
    canonicalCollaredAPSourceProfile cutoff depth -
      canonicalCollaredAPSourceProfile cutoff (depth + 1)
  roleProfile := fun role =>
    collaredAPCrossRoleIncidenceLinear role
      (canonicalCollaredAPSourceProfile cutoff depth)

/-- Property 1: the genuine fused current remains in the dependent kernel. -/
theorem faceDrivenCollaredAPK4_canonical_eq_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) :
    faceDrivenCollaredAPK4
        (canonicalFaceDrivenCollaredAPK4Current cutoff depth) = 0 := by
  apply FaceDrivenCollaredAPK4Rows.ext
  · exact thetaSourceAwareIncidence_carrier_eq_zero cutoff.carrier.tile
  · funext face
    change
      -canonicalCollaredAPSourceProfile cutoff depth face +
          canonicalCollaredAPSourceProfile cutoff (depth + 1) face +
        (canonicalCollaredAPSourceProfile cutoff depth face -
          canonicalCollaredAPSourceProfile cutoff (depth + 1) face) = 0
    abel
  · funext face
    change
      canonicalCollaredAPSourceProfile cutoff (depth + 1) face -
        collaredAPTopologicalInflationLinear
          (canonicalCollaredAPSourceProfile cutoff depth) face = 0
    rw [canonicalCollaredAPSourceProfile_succ]
    exact sub_self _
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
          (canonicalCollaredAPSourceProfile cutoff (depth + 1)) edge -
        collaredAPBoundaryLinear
          (collaredAPTopologicalInflationLinear
            (canonicalCollaredAPSourceProfile cutoff depth)) edge = 0
    rw [canonicalCollaredAPSourceProfile_succ]
    exact sub_self _

/-- Forgetting the dependent child/source data recovers exactly the old K3
canonical current at the parent hierarchy level.  Hence all previously
proved Mellin, Xi, and Weyl/DtN reads are retained without a new scalar
identification. -/
def faceDrivenParentProjection
    {sigma tau : ℝ}
    (current : FaceDrivenCollaredAPK4Current sigma tau) :
    CollaredAPFusedKCrossCurrent sigma tau where
  cutoff := current.cutoff
  sourceProfile := current.parentProfile
  roleProfile := current.roleProfile
  edgeProfile := collaredAPBoundaryLinear current.parentProfile

theorem faceDrivenParentProjection_canonical
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) :
    faceDrivenParentProjection
        (canonicalFaceDrivenCollaredAPK4Current cutoff depth) =
      canonicalCollaredAPFusedKCrossCurrent cutoff depth := by
  rfl

/-! ## Exact Gate-K4 anti-diagonal test -/

abbrev ExactCollaredAPFaceState := CollaredAP2FaceGenerator → ℤ
abbrev ExactCollaredAPEdgeState := CollaredAP2EdgeGenerator → ℤ

def exactCollaredAPFaceInflation
    (state : ExactCollaredAPFaceState) : ExactCollaredAPFaceState :=
  fun child =>
    ∑ parent : CollaredAP2FaceGenerator,
      collaredSubstitution2Integral child parent * state parent

def exactCollaredAPFaceBoundary
    (state : ExactCollaredAPFaceState) : ExactCollaredAPEdgeState :=
  fun edge =>
    ∑ face : CollaredAP2FaceGenerator,
      collaredBoundary2Integral edge face * state face

/-- Exact dependent refinement on the complete 180-to-2430 carrier. -/
def exactCollaredAPFaceDrivenEdgeRefinement
    (state : ExactCollaredAPFaceState) : ExactCollaredAPEdgeState :=
  exactCollaredAPFaceBoundary (exactCollaredAPFaceInflation state)

/-- Root face delta representing the hierarchy value `1`. -/
def exactCanonicalCollaredAPFaceDelta : ExactCollaredAPFaceState :=
  fun face => if face = canonicalPhase5CollaredAPFace then 1 else 0

/-- The full-profile form of the old anti-diagonal: parent zero, child root,
source minus root. -/
def exactDependentGhostParent : ExactCollaredAPFaceState := 0

def exactDependentGhostChild : ExactCollaredAPFaceState :=
  exactCanonicalCollaredAPFaceDelta

def exactDependentGhostSource : ExactCollaredAPFaceState :=
  -exactCanonicalCollaredAPFaceDelta

def exactDependentGhostHierarchyRow : ExactCollaredAPFaceState :=
  -exactDependentGhostParent + exactDependentGhostChild +
    exactDependentGhostSource

def exactDependentGhostRefinementRow : ExactCollaredAPFaceState :=
  exactDependentGhostChild -
    exactCollaredAPFaceInflation exactDependentGhostParent

def exactDependentGhostCellularRow : ExactCollaredAPEdgeState :=
  exactCollaredAPFaceBoundary exactDependentGhostChild -
    exactCollaredAPFaceDrivenEdgeRefinement exactDependentGhostParent

theorem exactDependentGhostHierarchyRow_eq_zero :
    exactDependentGhostHierarchyRow = 0 := by
  funext face
  change
    -(0 : ℤ) + exactCanonicalCollaredAPFaceDelta face +
      -exactCanonicalCollaredAPFaceDelta face = 0
  ring

/-- The anti-diagonal fails the face refinement row at the authenticated
root.  No edge variable exists which can absorb this defect. -/
theorem exactDependentGhostRefinementRow_at_root :
    exactDependentGhostRefinementRow canonicalPhase5CollaredAPFace = 1 := by
  change
    (if canonicalPhase5CollaredAPFace = canonicalPhase5CollaredAPFace
      then 1 else 0) -
      (∑ parent : CollaredAP2FaceGenerator,
        collaredSubstitution2Integral canonicalPhase5CollaredAPFace parent *
          0) = 1
  simp

theorem exactDependentGhostRefinementRow_ne_zero :
    exactDependentGhostRefinementRow ≠ 0 := by
  intro hzero
  have hroot := congrFun hzero canonicalPhase5CollaredAPFace
  rw [exactDependentGhostRefinementRow_at_root] at hroot
  exact one_ne_zero hroot

@[simp]
theorem exactCollaredAPFaceInflation_zero :
    exactCollaredAPFaceInflation 0 = 0 := by
  funext child
  simp [exactCollaredAPFaceInflation]

@[simp]
theorem exactCollaredAPFaceBoundary_zero :
    exactCollaredAPFaceBoundary 0 = 0 := by
  funext edge
  simp [exactCollaredAPFaceBoundary]

@[simp]
theorem exactCollaredAPFaceDrivenEdgeRefinement_zero :
    exactCollaredAPFaceDrivenEdgeRefinement 0 = 0 := by
  simp [exactCollaredAPFaceDrivenEdgeRefinement]

/-- The same defect is visible on at least one of the complete 2430 edge
coordinates. -/
theorem exists_exactDependentGhostCellularRow_ne_zero :
    ∃ edge : CollaredAP2EdgeGenerator,
      exactDependentGhostCellularRow edge ≠ 0 := by
  obtain ⟨edge, hedge⟩ := exists_exactHierarchyEdgeCoupling_ne_zero
  refine ⟨edge, ?_⟩
  have hboundary :
      exactCollaredAPFaceBoundary exactCanonicalCollaredAPFaceDelta edge =
        exactHierarchyEdgeCoupling edge := by
    simp [exactCollaredAPFaceBoundary,
      exactCanonicalCollaredAPFaceDelta,
      exactHierarchyEdgeCoupling]
  rw [show exactDependentGhostCellularRow edge =
      exactCollaredAPFaceBoundary exactCanonicalCollaredAPFaceDelta edge by
    simp [exactDependentGhostCellularRow,
      exactDependentGhostChild, exactDependentGhostParent]]
  rw [hboundary]
  exact hedge

theorem exactDependentGhostCellularRow_ne_zero :
    exactDependentGhostCellularRow ≠ 0 := by
  obtain ⟨edge, hedge⟩ :=
    exists_exactDependentGhostCellularRow_ne_zero
  intro hzero
  exact hedge (congrFun hzero edge)

/-- First exact Boolean: the face-refinement row excludes the ghost. -/
def faceDrivenGhostRefinementExcluded : Bool :=
  decide
    (exactDependentGhostRefinementRow
      canonicalPhase5CollaredAPFace ≠ 0)

theorem faceDrivenGhostRefinementExcluded_eq_true :
    faceDrivenGhostRefinementExcluded = true := by
  simp [faceDrivenGhostRefinementExcluded,
    exactDependentGhostRefinementRow_at_root]

/-- Second exact Boolean: its forced physical boundary is nonzero. -/
def faceDrivenGhostCellularExcluded : Bool :=
  decide (∃ edge : CollaredAP2EdgeGenerator,
    exactDependentGhostCellularRow edge ≠ 0)

theorem faceDrivenGhostCellularExcluded_eq_true :
    faceDrivenGhostCellularExcluded = true := by
  unfold faceDrivenGhostCellularExcluded
  exact decide_eq_true
    exists_exactDependentGhostCellularRow_ne_zero

/-- Complete result of the dependent Gate-K4 correction. -/
structure FaceDrivenCollaredAPK4Verdict : Prop where
  canonicalKernel :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau)
      (depth : ℕ),
      faceDrivenCollaredAPK4
          (canonicalFaceDrivenCollaredAPK4Current cutoff depth) = 0
  parentProjection :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau)
      (depth : ℕ),
      faceDrivenParentProjection
          (canonicalFaceDrivenCollaredAPK4Current cutoff depth) =
        canonicalCollaredAPFusedKCrossCurrent cutoff depth
  refinementGhostExcluded : faceDrivenGhostRefinementExcluded = true
  cellularGhostExcluded : faceDrivenGhostCellularExcluded = true

theorem faceDrivenCollaredAPK4Verdict :
    FaceDrivenCollaredAPK4Verdict where
  canonicalKernel := faceDrivenCollaredAPK4_canonical_eq_zero
  parentProjection := faceDrivenParentProjection_canonical
  refinementGhostExcluded := faceDrivenGhostRefinementExcluded_eq_true
  cellularGhostExcluded := faceDrivenGhostCellularExcluded_eq_true

end

end NativeCanonicalEulerCollaredAPFaceDrivenK4
end AnalyticEEP
end HatHull
end EEPRH
