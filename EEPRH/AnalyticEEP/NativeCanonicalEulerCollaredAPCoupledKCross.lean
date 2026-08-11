import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPKCrossAntiDiagonal

/-!
# Source-aware collared K-cross revision

This file implements the proposed hierarchy-to-collared cross row using only
the authenticated phase-5 collared face and the already compiled integral
cellular boundary.  The resulting coupling is

`partial_2^coll (phase5Singleton (child - parent))`.

Two different finite questions must then be distinguished.

* The old *silent* anti-diagonal, whose collared profiles are all zero, is
  excluded by the new row.
* The hierarchy anti-diagonal itself is not excluded, because the free edge
  graph variable can equal the forced coboundary.  An exact integral lift is
  constructed below and remains in the kernel.

Thus the cross row is a valid source-aware coboundary constraint and the
canonical current remains in its kernel, but this revision alone does not
pass the full Gate-K4 kernel-exclusion test.  Gate K5 is not entered.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPCoupledKCross

open scoped BigOperators
open NativeCanonicalEulerCollaredAPTwoComplex
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerCollaredAPKCrossAntiDiagonal
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock
open NativeEEPRoleLabelledHyperseam
open NativeContinuousThetaCAPHilbertCarrier
open NativeSpectralHatCoupling

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-! ## Analytic coupled operator -/

/-- The hierarchy difference is inserted at the authenticated phase-5 face
and then sent through the literal collared cellular boundary. -/
def collaredAPHierarchyEdgeCoupling
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    CollaredAPEdgeProfileState :=
  collaredAPBoundaryLinear (canonicalCollaredAPSingleton profile)

@[simp]
theorem collaredAPHierarchyEdgeCoupling_zero :
    collaredAPHierarchyEdgeCoupling
        (0 : ContinuousThetaCAPCoefficientHilbert) = 0 := by
  funext edge
  simp [collaredAPHierarchyEdgeCoupling,
    collaredAPBoundaryLinear, canonicalCollaredAPSingleton]

/-- The expanded current retains its complete K3 current and an explicit
profile-valued parent/child/source hierarchy trace. -/
structure CoupledCollaredAPFusedKCrossCurrent (sigma tau : ℝ) where
  base : CollaredAPFusedKCrossCurrent sigma tau
  hierarchyProfile :
    ThetaSourceAwareCurrent ContinuousThetaCAPCoefficientHilbert

/-- The coupled rows retain the physical source stationarity row and add the
profile-level source stationarity needed to type the cross-row force. -/
@[ext]
structure CoupledCollaredAPFusedKCrossRows where
  physicalSourceStationarity : SpectralHatHilbert
  profileSourceStationarity : ContinuousThetaCAPCoefficientHilbert
  roleGraph : EEPPortRole → CollaredAPRoleProfileState
  cellularGraph : CollaredAPEdgeProfileState

instance : Zero CoupledCollaredAPFusedKCrossRows where
  zero :=
    { physicalSourceStationarity := 0
      profileSourceStationarity := 0
      roleGraph := fun _ _ => 0
      cellularGraph := fun _ => 0 }

/-- The hierarchy boundary potential `child - parent`. -/
def hierarchyBoundaryPotential
    {sigma tau : ℝ}
    (current : CoupledCollaredAPFusedKCrossCurrent sigma tau) :
    ContinuousThetaCAPCoefficientHilbert :=
  current.hierarchyProfile .child - current.hierarchyProfile .parent

/-- The requested source-aware cross-row revision. -/
def coupledCollaredAPFusedKCross
    {sigma tau : ℝ}
    (current : CoupledCollaredAPFusedKCrossCurrent sigma tau) :
    CoupledCollaredAPFusedKCrossRows where
  physicalSourceStationarity :=
    thetaSourceAwareIncidence
      (carrierThetaSourceAwareCurrent current.base.cutoff.carrier.tile)
  profileSourceStationarity :=
    thetaSourceAwareIncidence current.hierarchyProfile
  roleGraph := fun role face =>
    current.base.roleProfile role face -
      collaredAPCrossRoleIncidenceLinear role
        current.base.sourceProfile face
  cellularGraph := fun edge =>
    current.base.edgeProfile edge -
      collaredAPBoundaryLinear current.base.sourceProfile edge -
      collaredAPHierarchyEdgeCoupling
        (hierarchyBoundaryPotential current) edge

/-- Canonical profile-valued hierarchy lift.  It is the zero-parent gauge of
the same fused theta source and satisfies `child + source - parent = 0`. -/
def canonicalCoupledHierarchyProfile
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaSourceAwareCurrent ContinuousThetaCAPCoefficientHilbert
  | .parent => 0
  | .child => -fusedThetaSourceProfile cutoff
  | .source => fusedThetaSourceProfile cutoff

@[simp]
theorem canonicalCoupledHierarchyProfile_stationary
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    thetaSourceAwareIncidence
        (canonicalCoupledHierarchyProfile cutoff) = 0 := by
  simp [thetaSourceAwareIncidence,
    canonicalCoupledHierarchyProfile]

@[simp]
theorem canonicalCoupledHierarchyProfile_boundaryPotential
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    canonicalCoupledHierarchyProfile cutoff .child -
        canonicalCoupledHierarchyProfile cutoff .parent =
      -fusedThetaSourceProfile cutoff := by
  simp [canonicalCoupledHierarchyProfile]

/-- Canonical fused current with its forced coboundary stored in the edge
profile. -/
def canonicalCoupledCollaredAPFusedKCrossCurrent
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) : CoupledCollaredAPFusedKCrossCurrent sigma tau where
  base :=
    { cutoff := cutoff
      sourceProfile := canonicalCollaredAPSourceProfile cutoff depth
      roleProfile := fun role =>
        collaredAPCrossRoleIncidenceLinear role
          (canonicalCollaredAPSourceProfile cutoff depth)
      edgeProfile :=
        collaredAPBoundaryLinear
            (canonicalCollaredAPSourceProfile cutoff depth) +
          collaredAPHierarchyEdgeCoupling
            (-fusedThetaSourceProfile cutoff) }
  hierarchyProfile := canonicalCoupledHierarchyProfile cutoff

/-- Property 1: the canonical fused current remains in the coupled kernel. -/
theorem coupledCollaredAPFusedKCross_canonical_eq_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) :
    coupledCollaredAPFusedKCross
        (canonicalCoupledCollaredAPFusedKCrossCurrent cutoff depth) = 0 := by
  apply CoupledCollaredAPFusedKCrossRows.ext
  · dsimp only [coupledCollaredAPFusedKCross,
      canonicalCoupledCollaredAPFusedKCrossCurrent]
    exact thetaSourceAwareIncidence_carrier_eq_zero cutoff.carrier.tile
  · dsimp only [coupledCollaredAPFusedKCross,
      canonicalCoupledCollaredAPFusedKCrossCurrent]
    exact canonicalCoupledHierarchyProfile_stationary cutoff
  · funext role face
    dsimp only [coupledCollaredAPFusedKCross,
      canonicalCoupledCollaredAPFusedKCrossCurrent]
    exact sub_self _
  · funext edge
    dsimp only [coupledCollaredAPFusedKCross,
      canonicalCoupledCollaredAPFusedKCrossCurrent,
      hierarchyBoundaryPotential]
    rw [canonicalCoupledHierarchyProfile_boundaryPotential]
    change
      (collaredAPBoundaryLinear
            (canonicalCollaredAPSourceProfile cutoff depth) +
          collaredAPHierarchyEdgeCoupling
            (-fusedThetaSourceProfile cutoff)) edge -
        collaredAPBoundaryLinear
            (canonicalCollaredAPSourceProfile cutoff depth) edge -
        collaredAPHierarchyEdgeCoupling
            (-fusedThetaSourceProfile cutoff) edge = 0
    simp

/-! ## Exact integral rerun of Gate K4 -/

private instance : Fintype ThetaSourceAwarePort where
  elems := {.parent, .child, .source}
  complete port := by cases port <;> simp

private instance : Fintype EEPPortRole where
  elems := {.prime, .archimedean, .pole, .collar, .boundary}
  complete role := by cases role <;> simp

/-- Integral phase-5 hierarchy coboundary. -/
def exactHierarchyEdgeCoupling
    (edge : CollaredAP2EdgeGenerator) : ℤ :=
  collaredBoundary2Integral edge canonicalPhase5CollaredAPFace

/-- Coefficient of one hierarchy trace in the new cellular row. -/
def exactHierarchyCouplingCoefficient
    (edge : CollaredAP2EdgeGenerator) :
    ThetaSourceAwarePort → ℤ
  | .parent => exactHierarchyEdgeCoupling edge
  | .child => -exactHierarchyEdgeCoupling edge
  | .source => 0

/-- Exact coupled K-cross matrix.  The added cellular coefficients are
`+coupling` on the parent column and `-coupling` on the child column. -/
def exactCoupledCollaredKCrossMatrix
    (roleIncidence : ExactSourceToRoleBlock) :
    Matrix ExactKCrossRowIndex ExactKCrossColumnIndex ℤ :=
  fun row column =>
    exactCollaredKCrossMatrix roleIncidence row column +
      match row with
      | Sum.inr (Sum.inr edge) =>
          match column with
          | Sum.inl port => exactHierarchyCouplingCoefficient edge port
          | Sum.inr _ => 0
      | _ => 0

private theorem exactSilentPortCouplingSum
    (edge : CollaredAP2EdgeGenerator) :
    (∑ port : ThetaSourceAwarePort,
      exactHierarchyCouplingCoefficient edge port *
        exactAntiDiagonalVector (Sum.inl port)) =
      -exactHierarchyEdgeCoupling edge := by
  classical
  rw [show (Finset.univ : Finset ThetaSourceAwarePort) =
    {.parent, .child, .source} by decide]
  simp [exactHierarchyCouplingCoefficient,
    exactAntiDiagonalVector]

/-- The authenticated phase-5 boundary column is nonzero. -/
theorem exists_exactHierarchyEdgeCoupling_ne_zero :
    ∃ edge : CollaredAP2EdgeGenerator,
      exactHierarchyEdgeCoupling edge ≠ 0 := by
  decide

/-- Exact evaluation of the coupled cellular row on the old silent ghost. -/
theorem exactCoupled_mulVec_silentAntiDiagonal_cellular
    (roleIncidence : ExactSourceToRoleBlock)
    (edge : CollaredAP2EdgeGenerator) :
    Matrix.mulVec (exactCoupledCollaredKCrossMatrix roleIncidence)
        exactAntiDiagonalVector (Sum.inr (Sum.inr edge)) =
      -exactHierarchyEdgeCoupling edge := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [exactCoupledCollaredKCrossMatrix,
    exactCollaredKCrossMatrix, exactAntiDiagonalVector,
    mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  rw [show (Finset.univ : Finset ThetaSourceAwarePort) =
    {.parent, .child, .source} by decide]
  simp [exactHierarchyCouplingCoefficient,
    exactAntiDiagonalVector]

/-- The old all-zero collared representative is genuinely removed. -/
theorem silentAntiDiagonal_not_mem_exactCoupledKernel
    (roleIncidence : ExactSourceToRoleBlock) :
    Matrix.mulVec (exactCoupledCollaredKCrossMatrix roleIncidence)
        exactAntiDiagonalVector ≠ 0 := by
  intro hzero
  obtain ⟨edge, hedge⟩ := exists_exactHierarchyEdgeCoupling_ne_zero
  have hrow := congrFun hzero (Sum.inr (Sum.inr edge))
  rw [exactCoupled_mulVec_silentAntiDiagonal_cellular] at hrow
  exact hedge (neg_eq_zero.mp hrow)

/-- First Boolean: the old *silent* representative is excluded. -/
def silentAntiDiagonalExcluded : Bool :=
  decide (∃ edge : CollaredAP2EdgeGenerator,
    exactHierarchyEdgeCoupling edge ≠ 0)

theorem silentAntiDiagonalExcluded_eq_true :
    silentAntiDiagonalExcluded = true := by
  decide

/-- The forced nonzero edge profile which absorbs the new coboundary. -/
def exactCoupledAntiDiagonalLift : ExactKCrossColumnIndex → ℤ
  | Sum.inl .parent => 0
  | Sum.inl .child => 1
  | Sum.inl .source => -1
  | Sum.inr (Sum.inr (Sum.inr edge)) =>
      exactHierarchyEdgeCoupling edge
  | Sum.inr _ => 0

private theorem exactLiftHierarchySum :
    (∑ port : ThetaSourceAwarePort,
      exactHierarchyIncidenceCoefficient port *
        exactCoupledAntiDiagonalLift (Sum.inl port)) = 0 := by
  classical
  rw [show (Finset.univ : Finset ThetaSourceAwarePort) =
    {.parent, .child, .source} by decide]
  simp [exactHierarchyIncidenceCoefficient,
    exactCoupledAntiDiagonalLift]

private theorem exactLiftPortCouplingSum
    (edge : CollaredAP2EdgeGenerator) :
    (∑ port : ThetaSourceAwarePort,
      exactHierarchyCouplingCoefficient edge port *
        exactCoupledAntiDiagonalLift (Sum.inl port)) =
      -exactHierarchyEdgeCoupling edge := by
  classical
  rw [show (Finset.univ : Finset ThetaSourceAwarePort) =
    {.parent, .child, .source} by decide]
  simp [exactHierarchyCouplingCoefficient,
    exactCoupledAntiDiagonalLift]

/-- The forced lift is still a kernel vector for every role block. -/
theorem exactCoupledAntiDiagonalLift_mem_kernel
    (roleIncidence : ExactSourceToRoleBlock) :
    Matrix.mulVec (exactCoupledCollaredKCrossMatrix roleIncidence)
        exactCoupledAntiDiagonalLift = 0 := by
  classical
  funext row
  change Matrix.mulVec
      (exactCoupledCollaredKCrossMatrix roleIncidence)
        exactCoupledAntiDiagonalLift row = (0 : ℤ)
  rcases row with hierarchyRow | remaining
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [exactCoupledCollaredKCrossMatrix,
      exactCollaredKCrossMatrix, exactCoupledAntiDiagonalLift,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    rw [show (Finset.univ : Finset ThetaSourceAwarePort) =
      {.parent, .child, .source} by decide]
    simp [exactHierarchyIncidenceCoefficient,
      exactCoupledAntiDiagonalLift]
  · rcases remaining with roleRow | edge
    · rcases roleRow with ⟨role, face⟩
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp [exactCoupledCollaredKCrossMatrix,
        exactCollaredKCrossMatrix, exactCoupledAntiDiagonalLift,
        zero_add]
    · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [exactCoupledCollaredKCrossMatrix,
        exactCollaredKCrossMatrix, exactCoupledAntiDiagonalLift,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      rw [show (Finset.univ : Finset ThetaSourceAwarePort) =
        {.parent, .child, .source} by decide]
      simp [exactHierarchyCouplingCoefficient,
        exactCoupledAntiDiagonalLift]

/-- Second Boolean: the substantive hierarchy anti-diagonal is not excluded,
because its forced edge lift remains in the exact kernel. -/
def coupledHierarchyAntiDiagonalExcluded : Bool :=
  decide (¬ Matrix.mulVec
    (exactCoupledCollaredKCrossMatrix exactPreFourierRoleIncidence)
      exactCoupledAntiDiagonalLift = 0)

theorem coupledHierarchyAntiDiagonalExcluded_eq_false :
    coupledHierarchyAntiDiagonalExcluded = false := by
  have hkernel := exactCoupledAntiDiagonalLift_mem_kernel
    exactPreFourierRoleIncidence
  simp [coupledHierarchyAntiDiagonalExcluded, hkernel]

/-- Complete result of the coupled Gate-K4 rerun. -/
structure CoupledCollaredAPKCrossGate4Verdict : Prop where
  canonicalKernel :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau)
      (depth : ℕ),
      coupledCollaredAPFusedKCross
          (canonicalCoupledCollaredAPFusedKCrossCurrent cutoff depth) = 0
  silentGhostRemoved : silentAntiDiagonalExcluded = true
  hierarchyGhostRemains : coupledHierarchyAntiDiagonalExcluded = false

theorem coupledCollaredAPKCrossGate4Verdict :
    CoupledCollaredAPKCrossGate4Verdict where
  canonicalKernel := coupledCollaredAPFusedKCross_canonical_eq_zero
  silentGhostRemoved := silentAntiDiagonalExcluded_eq_true
  hierarchyGhostRemains := coupledHierarchyAntiDiagonalExcluded_eq_false

end

end NativeCanonicalEulerCollaredAPCoupledKCross
end AnalyticEEP
end HatHull
end EEPRH
