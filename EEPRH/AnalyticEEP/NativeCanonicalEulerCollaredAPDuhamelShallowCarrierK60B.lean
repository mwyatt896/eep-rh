import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPDuhamelSourceCompatibilityK60A

/-!
# Gate K6.0B: shallow collared--Duhamel current

This file adds the smallest flat carrier which can retain, simultaneously:

* the complete 180-face collared AP hierarchy used by K4/K5;
* the fixed affine theta-source port; and
* the parameter-dependent Duhamel scale and boundary-return ports.

The data record is deliberately shallow.  All physical coupling laws live in
the separate proposition `IsPhysicalCollaredDuhamelCurrent`.  Forgetting the
continuous ports returns the existing face-driven K4 current definitionally,
and every physically coupled state lands in the exact K4 kernel.

No Xi-zero, admission, critical-line, or RH premise occurs.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPDuhamelShallowCarrierK60B

open NativeCanonicalEulerCollaredAPTwoComplex
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerCollaredAPFaceDrivenK4
open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeDuhamelPhysicalMixedTrace
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeCompletedXiEEP
open NativeEEPRoleLabelledHyperseam
open NativeEulerAPFixedSourceWeylResponse
open NativeEulerAPInfinitePrimeLogOperator

noncomputable section

/-! ## Flat carrier data -/

/-- Shallow data carrier for one finite collared--Duhamel state.  No
coordinate is a dependent subtype or sigma type. -/
structure CollaredDuhamelCurrent (sigma tau : ℝ) where
  cutoff : FusedHodgeThetaCutoff sigma tau
  parentProfile : CollaredAPSourceProfileState
  childProfile : CollaredAPSourceProfileState
  defectProfile : CollaredAPSourceProfileState
  thetaSourcePort : CollaredAPSourceProfileState
  roleProfile : EEPPortRole → CollaredAPRoleProfileState
  scalePort : PositiveThetaProfileOccurrenceHilbert 0
  boundaryReturnPort : PositiveThetaProfileOccurrenceHilbert 0

/-- Topological/AP projection of the shallow current. -/
def collaredDuhamelTopologyAPProjection
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau) :
    CollaredAPSourceProfileState :=
  current.parentProfile

/-- Parameter-dependent scale channel retained without scalar collapse. -/
def collaredDuhamelScaleProjection
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  current.scalePort

/-- Oppositely oriented return channel of the same continuous current. -/
def collaredDuhamelBoundaryReturnProjection
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  current.boundaryReturnPort

/-- Fixed affine theta-source projection, kept distinct from transport. -/
def collaredDuhamelThetaSourceProjection
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau) :
    CollaredAPSourceProfileState :=
  current.thetaSourcePort

/-! ## Exact forgetful maps and cyclic reads -/

/-- Forget only the two continuous Duhamel ports and the separately retained
theta-source port.  The remaining fields are literally the K4 current. -/
def collaredDuhamelForgetK4
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau) :
    FaceDrivenCollaredAPK4Current sigma tau where
  cutoff := current.cutoff
  parentProfile := current.parentProfile
  childProfile := current.childProfile
  sourceProfile := current.defectProfile
  roleProfile := current.roleProfile

/-- Parent-level K3 projection used by the already authenticated cyclic
Mellin, Xi, DtN, physical-boundary, and finite-Weyl reads. -/
def collaredDuhamelParentK3Projection
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau) :
    CollaredAPFusedKCrossCurrent sigma tau :=
  faceDrivenParentProjection (collaredDuhamelForgetK4 current)

def collaredDuhamelMellinRead
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau)
    (depth : ℕ) :=
  collaredAPFusedMellinRead
    (collaredDuhamelParentK3Projection current) depth

def collaredDuhamelXiRead
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau)
    (depth : ℕ) :=
  collaredAPFusedXiRead
    (collaredDuhamelParentK3Projection current) depth

def collaredDuhamelDtNRead
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau) : ℝ :=
  collaredAPFusedDtNRead (collaredDuhamelParentK3Projection current)

def collaredDuhamelPhysicalBoundaryRead
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau) :=
  collaredAPFusedPhysicalBoundaryRead
    (collaredDuhamelParentK3Projection current)

def collaredDuhamelFiniteWeylRead
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau)
    (primeCutoff : ℕ) (source : InfinitePrimeLogHilbert)
    (anchor : ℝ) (z : ℂ) : ℂ :=
  collaredAPFusedFiniteWeylRead
    (collaredDuhamelParentK3Projection current)
    primeCutoff source anchor z

/-! ## Separate physical coupling predicate -/

/-- Physicality is a proposition over the shallow data, not part of the
coordinate types.  The final two fields retain the two continuous ports of
the same centered-Mellin Duhamel current. -/
structure IsPhysicalCollaredDuhamelCurrent
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau) : Prop where
  hierarchy :
    current.defectProfile =
      current.parentProfile - current.childProfile
  refinement :
    current.childProfile =
      collaredAPTopologicalInflationLinear current.parentProfile
  fixedThetaSource :
    current.thetaSourcePort =
      canonicalCollaredAPSingleton
        (fusedThetaSourceProfile current.cutoff)
  roleNaturality :
    ∀ role,
      current.roleProfile role =
        collaredAPCrossRoleIncidenceLinear role current.parentProfile
  scaleChannel :
    current.scalePort =
      fusedPositiveRoleTransportIncidenceCurrent
          current.cutoff fusedCanonicalPhysicalScaleStep
          (fusedCanonicalPhysicalMellinMultiplier current.cutoff)
        .scale
  boundaryReturnChannel :
    current.boundaryReturnPort =
      fusedPositiveRoleTransportIncidenceCurrent
          current.cutoff fusedCanonicalPhysicalScaleStep
          (fusedCanonicalPhysicalMellinMultiplier current.cutoff)
        .boundaryReturn

/-! ## Canonical shallow current -/

/-- The canonical fused current is constructed before any zero is inspected.
The radius and collared hierarchy depth remain separate finite indices. -/
def canonicalCollaredDuhamelCurrent
    (sigma tau : ℝ) (radius depth : ℕ) :
    CollaredDuhamelCurrent sigma tau where
  cutoff := canonicalFusedHodgeThetaCutoffNat sigma tau radius
  parentProfile := canonicalCollaredAPSourceProfile
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius) depth
  childProfile := canonicalCollaredAPSourceProfile
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius) (depth + 1)
  defectProfile :=
    canonicalCollaredAPSourceProfile
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius) depth -
      canonicalCollaredAPSourceProfile
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius) (depth + 1)
  thetaSourcePort := canonicalCollaredAPSingleton
    (fusedThetaSourceProfile
      (canonicalFusedHodgeThetaCutoffNat sigma tau radius))
  roleProfile := fun role =>
    collaredAPCrossRoleIncidenceLinear role
      (canonicalCollaredAPSourceProfile
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius) depth)
  scalePort :=
    canonicalFusedThetaDuhamelFinitePhysicalCurrent sigma tau radius .scale
  boundaryReturnPort :=
    canonicalFusedThetaDuhamelFinitePhysicalCurrent
      sigma tau radius .boundaryReturn

theorem canonicalCollaredDuhamelCurrent_isPhysical
    (sigma tau : ℝ) (radius depth : ℕ) :
    IsPhysicalCollaredDuhamelCurrent
      (canonicalCollaredDuhamelCurrent sigma tau radius depth) := by
  constructor
  · rfl
  · rfl
  · rfl
  · intro role
    rfl
  · rfl
  · rfl

/-! ## K4 recovery and exact finite equations -/

/-- The requested forgetful theorem: the canonical shallow current returns
the exact previously compiled K4 current, not a coordinatewise surrogate. -/
theorem collaredDuhamelForgetK4_canonical
    (sigma tau : ℝ) (radius depth : ℕ) :
    collaredDuhamelForgetK4
        (canonicalCollaredDuhamelCurrent sigma tau radius depth) =
      canonicalFaceDrivenCollaredAPK4Current
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius) depth := by
  unfold collaredDuhamelForgetK4 canonicalCollaredDuhamelCurrent
  rfl

/-- Gate K6.0B's named forgetful square.  This is an equality of the full
K4 current records; it is not merely equality after a scalar observation. -/
theorem forget_K4
    (sigma tau : ℝ) (radius depth : ℕ) :
    collaredDuhamelForgetK4
        (canonicalCollaredDuhamelCurrent sigma tau radius depth) =
      canonicalFaceDrivenCollaredAPK4Current
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius) depth :=
  collaredDuhamelForgetK4_canonical sigma tau radius depth

/-- Every physically coupled shallow state forgets into the exact K4 kernel,
including its dependent 2,430-edge cellular row. -/
theorem faceDrivenCollaredAPK4_forget_eq_zero
    {sigma tau : ℝ} {current : CollaredDuhamelCurrent sigma tau}
    (hphysical : IsPhysicalCollaredDuhamelCurrent current) :
    faceDrivenCollaredAPK4 (collaredDuhamelForgetK4 current) = 0 := by
  apply FaceDrivenCollaredAPK4Rows.ext
  · exact thetaSourceAwareIncidence_carrier_eq_zero current.cutoff.carrier.tile
  · funext face
    change
      -current.parentProfile face + current.childProfile face +
          current.defectProfile face = 0
    rw [hphysical.hierarchy]
    simp only [Pi.sub_apply]
    abel
  · funext face
    change
      current.childProfile face -
          collaredAPTopologicalInflationLinear
            current.parentProfile face = 0
    rw [hphysical.refinement]
    exact sub_self _
  · funext role face
    change
      current.roleProfile role face -
          collaredAPCrossRoleIncidenceLinear role
            current.parentProfile face = 0
    rw [hphysical.roleNaturality role]
    exact sub_self _
  · funext edge
    change
      collaredAPBoundaryLinear current.childProfile edge -
          collaredAPBoundaryLinear
            (collaredAPTopologicalInflationLinear
              current.parentProfile) edge = 0
    rw [hphysical.refinement]
    exact sub_self _

theorem faceDrivenCollaredAPK4_forget_canonical_eq_zero
    (sigma tau : ℝ) (radius depth : ℕ) :
    faceDrivenCollaredAPK4
        (collaredDuhamelForgetK4
          (canonicalCollaredDuhamelCurrent sigma tau radius depth)) = 0 :=
  faceDrivenCollaredAPK4_forget_eq_zero
    (canonicalCollaredDuhamelCurrent_isPhysical sigma tau radius depth)

/-- Dimension checks make explicit that the recovered chain equations are
the complete collared 2-complex, not a truncated carrier. -/
theorem collaredDuhamel_face_card :
    Fintype.card CollaredAP2FaceGenerator = 180 :=
  by
    change Fintype.card ((Fin 15 × Fin 6) × Fin 2) = 180
    simp

theorem collaredDuhamel_edge_card :
    Fintype.card CollaredAP2EdgeGenerator = 2430 :=
  by
    change
      Fintype.card
          ((Fin 15 × Fin 6) × ((Fin 4 × Fin 6) ⊕ Fin 3)) = 2430
    simp

/-! ## Canonical read preservation -/

theorem collaredDuhamelMellinRead_canonical
    (sigma tau : ℝ) (radius depth carrierDepth : ℕ) :
    collaredDuhamelMellinRead
        (canonicalCollaredDuhamelCurrent sigma tau radius depth)
        carrierDepth = pairedMellinIntegral sigma tau := by
  exact collaredAPFusedMellinRead_canonical
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
    carrierDepth depth

theorem collaredDuhamelXiRead_canonical
    (sigma tau : ℝ) (radius depth carrierDepth : ℕ) :
    collaredDuhamelXiRead
        (canonicalCollaredDuhamelCurrent sigma tau radius depth)
        carrierDepth = nativeXiEEP sigma tau := by
  exact collaredAPFusedXiRead_canonical
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
    carrierDepth depth

theorem collaredDuhamelDtNRead_canonical
    (sigma tau : ℝ) (radius depth : ℕ) :
    collaredDuhamelDtNRead
        (canonicalCollaredDuhamelCurrent sigma tau radius depth) =
      thetaSourceAwareBoundaryResponse
        (carrierThetaSourceAwareCurrent
          (canonicalFusedHodgeThetaCutoffNat sigma tau radius).carrier.tile) := by
  exact collaredAPFusedDtNRead_canonical
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius) depth

theorem collaredDuhamelFiniteWeylRead_canonical
    (sigma tau : ℝ) (radius depth primeCutoff : ℕ)
    (source : InfinitePrimeLogHilbert) (anchor : ℝ) (z : ℂ) :
    collaredDuhamelFiniteWeylRead
        (canonicalCollaredDuhamelCurrent sigma tau radius depth)
        primeCutoff source anchor z =
      finiteFixedSourceWeylDenominator
        primeCutoff source anchor z := by
  exact collaredAPFusedFiniteWeylRead_canonical
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
    depth primeCutoff source anchor z

/-! ## K6.0B certificate -/

structure K60BShallowCarrierCertificate : Prop where
  canonicalPhysical :
    ∀ sigma tau radius depth,
      IsPhysicalCollaredDuhamelCurrent
        (canonicalCollaredDuhamelCurrent sigma tau radius depth)
  forgetCanonical :
    ∀ sigma tau radius depth,
      collaredDuhamelForgetK4
          (canonicalCollaredDuhamelCurrent sigma tau radius depth) =
        canonicalFaceDrivenCollaredAPK4Current
          (canonicalFusedHodgeThetaCutoffNat sigma tau radius) depth
  physicalKernel :
    ∀ {sigma tau} (current : CollaredDuhamelCurrent sigma tau),
      IsPhysicalCollaredDuhamelCurrent current →
        faceDrivenCollaredAPK4 (collaredDuhamelForgetK4 current) = 0
  completeFaceCarrier : Fintype.card CollaredAP2FaceGenerator = 180
  completeEdgeCarrier : Fintype.card CollaredAP2EdgeGenerator = 2430

theorem k60BShallowCarrierCertificate : K60BShallowCarrierCertificate where
  canonicalPhysical := canonicalCollaredDuhamelCurrent_isPhysical
  forgetCanonical := collaredDuhamelForgetK4_canonical
  physicalKernel := fun _ hphysical =>
    faceDrivenCollaredAPK4_forget_eq_zero hphysical
  completeFaceCarrier := collaredDuhamel_face_card
  completeEdgeCarrier := collaredDuhamel_edge_card

end

end NativeCanonicalEulerCollaredAPDuhamelShallowCarrierK60B
end AnalyticEEP
end HatHull
end EEPRH
