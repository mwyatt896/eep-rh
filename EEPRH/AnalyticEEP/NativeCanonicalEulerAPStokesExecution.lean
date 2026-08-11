import EEPRH.AnalyticEEP.NativeCanonicalEulerAnalyticPacket
import EEPRH.AnalyticEEP.NativeCanonicalEulerEndpointSector
import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedRoleOccurrenceRouting
import EEPRH.AnalyticEEP.NativeEulerCAPRelativePorts
import EEPRH.HatHull.APComplex

/-!
# Execution of the canonical Euler AP--Stokes bridge

The proposed endpoint-closing route asks the canonical Euler residual to
become a genuine Anderson--Putnam one-chain whose cohomology class is killed
by an explicit face filling at a completed Xi zero.

This file executes the first chain-level gate against the current authenticated
carrier.  The existing Euler roles are not AP one-chains.  Each role is a
linear combination of the two published *closed AP face currents*.  Hence its
cellular edge boundary is identically zero, role by role and at every depth.
Any weighted sum of these existing cellular boundaries is also zero.

The result is an exact degree obstruction.  The nontrivial endpoint
cohomology observation constructed in `NativeCanonicalEulerEndpointSector`
cannot be recovered by merely applying the published `boundary2` matrix to
the current five-role CAP carrier.  A successful continuation must construct
an additional authenticated role-labelled AP edge chain (or a relative
chain with an exterior collar), and prove that its boundary/filling agrees
with the canonical Euler endpoint residual.  No Xi-zero, centeredness,
passivity, norm inequality, or RH premise is used below.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerAPStokesExecution

open scoped BigOperators QuadraticAlgebra
open NativeCanonicalEulerAnalyticPacket
open NativeCanonicalEulerEndpointSector
open NativeEulerCAPAuthenticatedRoleOccurrenceRouting
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPRelativePorts
open NativeEulerCAPTileFirst
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Cellular Stokes for every relative CAP face current -/

/-- Evaluation of an AP one-cochain on an AP edge chain. -/
def apEdgePairing
    {R : Type*} [CommRing R]
    (cochain chain : AP.Edge → AP.XiCoeff R) :
    AP.XiCoeff R :=
  ∑ edge : AP.Edge, cochain edge * chain edge

/-- Cellular Stokes in the published AP complex: every one-cocycle vanishes
on the exposed edge boundary of every face current.  This applies to
relative face currents as well as closed ones; it uses only the literal
`boundary2` matrix and the cocycle equation. -/
theorem apEdgePairing_faceBoundary_eq_zero
    {R : Type*} [CommRing R]
    (cochain : AP.Edge → AP.XiCoeff R)
    (hcocycle : AP.IsCocycle cochain)
    (faceCurrent : EulerCAPFaceCurrent R) :
    apEdgePairing cochain
        (eulerCAPFaceBoundary faceCurrent) = 0 := by
  unfold apEdgePairing eulerCAPFaceBoundary Matrix.mulVec dotProduct
  calc
    (∑ edge : AP.Edge,
        cochain edge *
          ∑ face : AP.Face,
            AP.boundary2 (R := R) edge face * faceCurrent face) =
        ∑ face : AP.Face,
          (∑ edge : AP.Edge,
            cochain edge * AP.boundary2 (R := R) edge face) *
              faceCurrent face := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro face _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro edge _
        ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro face _
      have hface := congrFun hcocycle face
      change
        (∑ edge : AP.Edge,
          cochain edge * AP.boundary2 (R := R) edge face) = 0 at hface
      rw [hface]
      simp

/-- Consequently the exposed port of every relative Euler/CAP layer is
cohomologically exact.  Keeping the port visible does not turn it into the
missing nontrivial endpoint `H¹` class. -/
theorem apEdgePairing_relativeExposedPort_eq_zero
    {R : Type*} [CommRing R]
    (cochain : AP.Edge → AP.XiCoeff R)
    (hcocycle : AP.IsCocycle cochain)
    (layer : RelativeEulerCAPLayer R) :
    apEdgePairing cochain layer.exposedPort = 0 := by
  exact apEdgePairing_faceBoundary_eq_zero
    cochain hcocycle layer.totalCurrent

/-- The three source-published AP cocycles all vanish on every relative
Euler/CAP exposed port. -/
theorem publishedAPCocycles_vanish_on_relativeExposedPort
    {R : Type*} [CommRing R]
    (layer : RelativeEulerCAPLayer R) :
    apEdgePairing (AP.mu1 (R := R)) layer.exposedPort = 0 ∧
      apEdgePairing (AP.mu2 (R := R)) layer.exposedPort = 0 ∧
      apEdgePairing (AP.mu3 (R := R)) layer.exposedPort = 0 := by
  exact ⟨
    apEdgePairing_relativeExposedPort_eq_zero
      AP.mu1 AP.mu1_cocycle layer,
    apEdgePairing_relativeExposedPort_eq_zero
      AP.mu2 AP.mu2_cocycle layer,
    apEdgePairing_relativeExposedPort_eq_zero
      AP.mu3 AP.mu3_cocycle layer⟩

/-- The scalar component of the first published cocycle evaluation on a
face-derived AP port.  This is the most direct possible attempt to realize
one endpoint cohomology coordinate from the current relative face carrier. -/
def firstPublishedCocycleBoundaryReadout
    (faceCurrent : EulerCAPFaceCurrent PhaseScalar) : PhaseScalar :=
  (apEdgePairing (AP.mu1 (R := PhaseScalar))
    (eulerCAPFaceBoundary faceCurrent)).re

/-- That direct readout is zero for every face current, not merely for the
two closed cycles used by the completed Euler carrier. -/
@[simp]
theorem firstPublishedCocycleBoundaryReadout_zero
    (faceCurrent : EulerCAPFaceCurrent PhaseScalar) :
    firstPublishedCocycleBoundaryReadout faceCurrent = 0 := by
  unfold firstPublishedCocycleBoundaryReadout
  rw [apEdgePairing_faceBoundary_eq_zero
    AP.mu1 AP.mu1_cocycle faceCurrent]
  rfl

/-! ## Existing role cells have zero AP edge boundary -/

/-- The AP edge boundary of one authenticated role cell in any completed
closed Euler/CAP current. -/
def completedRoleCellularBoundaryAt
    (current : CompletedClosedEulerCAPCurrent PhaseScalar)
    (depth : ℕ) (kind : EulerCAPCellKind) :
    AP.Edge → AP.XiCoeff PhaseScalar :=
  eulerCAPFaceBoundary
    ((current.coordinateLayer depth).toLayer.cell kind)

/-- Every role cell of the present closed-coordinate carrier is already a
closed AP face current.  Its edge boundary therefore vanishes separately;
closedness is stronger here than cancellation only after summing roles. -/
@[simp]
theorem completedRoleCellularBoundaryAt_zero
    (current : CompletedClosedEulerCAPCurrent PhaseScalar)
    (depth : ℕ) (kind : EulerCAPCellKind) :
    completedRoleCellularBoundaryAt current depth kind = 0 := by
  unfold completedRoleCellularBoundaryAt
  change
    (AP.boundary2 (R := PhaseScalar)).mulVec
        (closedFaceCurrent
          ((current.coordinateLayer depth).coordinate kind 0)
          ((current.coordinateLayer depth).coordinate kind 1)) = 0
  exact boundary_closedFaceCurrent _ _

/-- The same statement specialized to the all-strip coupled analytic Euler
packet constructed before any zero is inspected. -/
@[simp]
theorem canonicalEulerAnalyticRoleBoundaryAt_zero
    (sigma tau : ℝ) (depth : ℕ) (kind : EulerCAPCellKind) :
    completedRoleCellularBoundaryAt
        (canonicalEulerAnalyticCurrent sigma tau) depth kind = 0 := by
  exact completedRoleCellularBoundaryAt_zero _ _ _

/-- The same statement specialized to the finite source-derived nonlinear
Euler Fold junction. -/
@[simp]
theorem finiteEulerCAPJunctionRoleBoundaryAt_zero
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) (kind : EulerCAPCellKind) :
    completedRoleCellularBoundaryAt
        (finiteEulerCAPJunctionCurrent cutoff s) depth kind = 0 := by
  exact completedRoleCellularBoundaryAt_zero _ _ _

/-! ## No weighted use of the existing boundary map repairs the degree -/

/-- Any role-weighted cellular edge boundary obtainable from the current
five closed face currents.  The weights may depend on arithmetic data; the
claim below does not restrict them. -/
def weightedCompletedRoleBoundaryAt
    (current : CompletedClosedEulerCAPCurrent PhaseScalar)
    (depth : ℕ)
    (weight : EulerCAPCellKind → AP.XiCoeff PhaseScalar) :
    AP.Edge → AP.XiCoeff PhaseScalar :=
  ∑ kind : EulerCAPCellKind,
    fun edge =>
      weight kind * completedRoleCellularBoundaryAt current depth kind edge

/-- Every such weighted boundary chain is identically zero.  Arithmetic
weights cannot create a missing AP one-chain from already closed face
currents. -/
@[simp]
theorem weightedCompletedRoleBoundaryAt_zero
    (current : CompletedClosedEulerCAPCurrent PhaseScalar)
    (depth : ℕ)
    (weight : EulerCAPCellKind → AP.XiCoeff PhaseScalar) :
    weightedCompletedRoleBoundaryAt current depth weight = 0 := by
  funext edge
  simp [weightedCompletedRoleBoundaryAt]

/-! ## Concrete mismatch with the nontrivial canonical endpoint observation -/

/-- Unit variation of the canonical prime source. -/
def unitPrimeVariation : CanonicalEulerPrimitiveVariation :=
  ![1, 0, 0]

/-- Its synthesized endpoint is a genuine member of the proper canonical
Euler sector. -/
def unitPrimeEndpoint (cutoff : ℕ) (s : ℂ) : CanonicalEulerEndpoint :=
  canonicalEulerEndpointSynthesis cutoff s unitPrimeVariation

theorem unitPrimeEndpoint_mem
    (cutoff : ℕ) (s : ℂ) :
    unitPrimeEndpoint cutoff s ∈ canonicalEulerEndpointSector cutoff s := by
  exact canonicalEulerEndpointSynthesis_mem cutoff s unitPrimeVariation

/-- The first Hat-cohomology coordinate of the endpoint observation is
nonzero on this canonical sector element. -/
@[simp]
theorem unitPrimeEndpoint_APObservation_first
    (cutoff : ℕ) (s : ℂ) :
    (canonicalEulerAPObservation (unitPrimeEndpoint cutoff s)).1 0 = 1 := by
  rfl

/-- No assignment of canonical endpoints to the *present* AP face carrier
can realize even the first endpoint cohomology coordinate by taking a
cellular boundary and evaluating the first published cocycle.  The unit
prime variation is a concrete witness. -/
theorem no_faceBoundary_realizes_first_endpointCohomologyCoordinate
    (cutoff : ℕ) (s : ℂ)
    (realize : CanonicalEulerEndpoint →
      EulerCAPFaceCurrent PhaseScalar) :
    ¬ (∀ endpoint : CanonicalEulerEndpoint,
        endpoint ∈ canonicalEulerEndpointSector cutoff s →
          firstPublishedCocycleBoundaryReadout (realize endpoint) =
            (canonicalEulerAPObservation endpoint).1 0) := by
  intro hrealizes
  have hwitness := hrealizes (unitPrimeEndpoint cutoff s)
    (unitPrimeEndpoint_mem cutoff s)
  simp at hwitness

/-- In particular, the nontrivial endpoint observation cannot be the direct
cellular boundary readout of the present role face currents: every such
readout is zero while this authenticated Fold tangent has nonzero first
cohomology coordinate. -/
theorem existingRoleCellularBoundary_does_not_realize_endpointObservation
    (sigma tau : ℝ) (depth cutoff : ℕ) (s : ℂ)
    (weight : EulerCAPCellKind → AP.XiCoeff PhaseScalar) :
    weightedCompletedRoleBoundaryAt
        (canonicalEulerAnalyticCurrent sigma tau) depth weight = 0 ∧
      (canonicalEulerAPObservation (unitPrimeEndpoint cutoff s)).1 0 ≠ 0 := by
  constructor
  · exact weightedCompletedRoleBoundaryAt_zero _ _ _
  · simp

/-! ## Exact construction boundary -/

/-- A future AP--Stokes bridge must add a role-labelled edge/relative-chain
primitive rather than reuse only the existing cellular boundary of the closed
face carrier.  This proposition packages the proved obstruction without
postulating that future primitive. -/
theorem canonicalEulerAPStokes_firstGate_boundary
    (sigma tau : ℝ) (depth cutoff : ℕ) (s : ℂ) :
    (∀ weight : EulerCAPCellKind → AP.XiCoeff PhaseScalar,
        weightedCompletedRoleBoundaryAt
          (canonicalEulerAnalyticCurrent sigma tau) depth weight = 0) ∧
      ∃ endpoint : CanonicalEulerEndpoint,
        endpoint ∈ canonicalEulerEndpointSector cutoff s ∧
          (canonicalEulerAPObservation endpoint).1 ≠ 0 := by
  constructor
  · intro weight
    exact weightedCompletedRoleBoundaryAt_zero _ _ _
  · refine ⟨unitPrimeEndpoint cutoff s, unitPrimeEndpoint_mem cutoff s, ?_⟩
    intro hzero
    have hfirst := congrFun hzero 0
    simp at hfirst

end

end NativeCanonicalEulerAPStokesExecution
end AnalyticEEP
end HatHull
end EEPRH
