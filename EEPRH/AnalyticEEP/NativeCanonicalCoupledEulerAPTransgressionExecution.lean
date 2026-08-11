import EEPRH.AnalyticEEP.NativeCanonicalEulerAPTotalTransgressionExecution

/-!
# Execution of the coupled Euler--Fold AP transgression

The preceding Fold--AP bicomplex proves that the former pole-only Euler AP
path is not a total boundary.  The natural proposed repair is to retain the
complete multiplicative Fold tangent: its primitive pole variation and its
derived exterior-boundary variation live in the same five-role current.

This file carries out that finite test without an analytic limit, a Xi-zero
premise, division by the Euler boundary, passivity, or RH.  It constructs:

* the unit AP cycle on the exterior-boundary role;
* the source-first coupled multiplicative path containing both pole and
  boundary roles; and
* the exact decomposition of that current into the old pole path plus the
  actual finite Euler exterior response times the exterior carrier.

The decisive result is negative.  Subtracting the authentic exterior seam
leaves exactly the already-proved non-boundary pole current.  Therefore the
finite transgression proposed for this canonical Fold tangent does not
exist.  The obstruction occurs before refinement or completion.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalCoupledEulerAPTransgressionExecution

open scoped BigOperators QuadraticAlgebra
open NativeCanonicalEulerAPFillingFactorizationExecution
open NativeCanonicalEulerAPTotalTransgressionExecution
open NativeCanonicalEulerEndpointSector
open NativeCanonicalEulerRoleLabelledAPPathExecution
open NativeEulerAPFoldBicomplexExecution
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPTileFirst
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Linear operations on total degree-one currents -/

/-- Pointwise addition of total degree-one currents. -/
def addTotalRoleAPOne
    (left right : TotalRoleAPOne) : TotalRoleAPOne where
  roleEdge role sector edge :=
    left.roleEdge role sector edge + right.roleEdge role sector edge
  foldVertex fold sector :=
    left.foldVertex fold sector + right.foldVertex fold sector

/-- Pointwise scaling of a total degree-one current. -/
def scaleTotalRoleAPOne
    (coefficient : AP.XiCoeff PhaseScalar)
    (chain : TotalRoleAPOne) : TotalRoleAPOne where
  roleEdge role sector edge :=
    coefficient * chain.roleEdge role sector edge
  foldVertex fold sector := coefficient * chain.foldVertex fold sector

/-- Two total degree-one currents are equal when both of their function-valued
fields agree.  `TotalRoleAPOne` predates the generated `ext` attribute, so the
execution records the fieldwise principle explicitly. -/
theorem totalRoleAPOne_ext
    {left right : TotalRoleAPOne}
    (hrole : left.roleEdge = right.roleEdge)
    (hfold : left.foldVertex = right.foldVertex) :
    left = right := by
  cases left
  cases right
  cases hrole
  cases hfold
  rfl

@[simp]
theorem addTotalRoleAPOne_roleEdge
    (left right : TotalRoleAPOne)
    (role : EulerCAPCellKind) (sector : Fin 2) (edge : AP.Edge) :
    (addTotalRoleAPOne left right).roleEdge role sector edge =
      left.roleEdge role sector edge + right.roleEdge role sector edge :=
  rfl

@[simp]
theorem scaleTotalRoleAPOne_roleEdge
    (coefficient : AP.XiCoeff PhaseScalar)
    (chain : TotalRoleAPOne)
    (role : EulerCAPCellKind) (sector : Fin 2) (edge : AP.Edge) :
    (scaleTotalRoleAPOne coefficient chain).roleEdge role sector edge =
      coefficient * chain.roleEdge role sector edge :=
  rfl

/-! ## The genuine exterior AP carrier -/

/-- One normalized AP cycle in the second chirality sector. -/
def exteriorBoundaryAPCycle
    (sector : Fin 2) (edge : AP.Edge) : AP.XiCoeff PhaseScalar :=
  if sector = 1 then dualAPCycleOne edge else 0

/-- Parameter-independent carrier of the exterior-boundary role. -/
def canonicalEulerExteriorTotalCarrier : TotalRoleAPOne where
  roleEdge role sector edge :=
    if role = boundaryCell then exteriorBoundaryAPCycle sector edge else 0
  foldVertex _ _ := 0

@[simp]
theorem canonicalEulerExteriorTotalCarrier_boundary_one
    (edge : AP.Edge) :
    canonicalEulerExteriorTotalCarrier.roleEdge boundaryCell 1 edge =
      dualAPCycleOne edge := by
  simp [canonicalEulerExteriorTotalCarrier, exteriorBoundaryAPCycle]

@[simp]
theorem canonicalEulerExteriorTotalCarrier_nonboundary
    {role : EulerCAPCellKind} (hrole : role ≠ boundaryCell)
    (sector : Fin 2) (edge : AP.Edge) :
    canonicalEulerExteriorTotalCarrier.roleEdge role sector edge = 0 := by
  simp [canonicalEulerExteriorTotalCarrier, hrole]

/-! ## The source-first coupled multiplicative current -/

/--
The complete role current of the canonical multiplicative Fold tangent.
The primitive pole variation occupies the pole role; its Fold-derived Euler
response occupies the exterior-boundary role.  All other roles vanish for
this particular tangent because prime and Archimedean factors are held fixed.
-/
def canonicalCoupledMultiplicativeEulerTotalPath
    (cutoff : ℕ) (s : ℂ) : TotalRoleAPOne where
  roleEdge role sector edge :=
    if role = poleCell then
      canonicalEulerAPPath
        (canonicalMultiplicativeEulerEndpoint cutoff s) sector edge
    else if role = boundaryCell then
      pureAPCoefficient (junctionBoundarySource cutoff s) *
        exteriorBoundaryAPCycle sector edge
    else
      0
  foldVertex _ _ := 0

@[simp]
theorem canonicalCoupledMultiplicativeEulerTotalPath_pole
    (cutoff : ℕ) (s : ℂ) (sector : Fin 2) (edge : AP.Edge) :
    (canonicalCoupledMultiplicativeEulerTotalPath cutoff s).roleEdge
        poleCell sector edge =
      canonicalEulerAPPath
        (canonicalMultiplicativeEulerEndpoint cutoff s) sector edge := by
  simp [canonicalCoupledMultiplicativeEulerTotalPath,
    poleCell, boundaryCell]

@[simp]
theorem canonicalCoupledMultiplicativeEulerTotalPath_boundary
    (cutoff : ℕ) (s : ℂ) (sector : Fin 2) (edge : AP.Edge) :
    (canonicalCoupledMultiplicativeEulerTotalPath cutoff s).roleEdge
        boundaryCell sector edge =
      pureAPCoefficient (junctionBoundarySource cutoff s) *
        exteriorBoundaryAPCycle sector edge := by
  simp [canonicalCoupledMultiplicativeEulerTotalPath,
    poleCell, boundaryCell]

/-- The coupled current is source-first equivalent to the old pole current
plus the actual finite Euler exterior response on the exterior carrier. -/
theorem canonicalCoupledMultiplicativeEulerTotalPath_decomposition
    (cutoff : ℕ) (s : ℂ) :
    canonicalCoupledMultiplicativeEulerTotalPath cutoff s =
      addTotalRoleAPOne
        (canonicalMultiplicativeEulerTotalPath cutoff s)
        (scaleTotalRoleAPOne
          (phaseXi (junctionBoundarySource cutoff s))
          canonicalEulerExteriorTotalCarrier) := by
  apply totalRoleAPOne_ext
  · funext role sector edge
    fin_cases role <;> fin_cases sector <;> fin_cases edge <;>
      ext <;>
      simp [canonicalCoupledMultiplicativeEulerTotalPath,
        canonicalMultiplicativeEulerTotalPath,
        canonicalEulerExteriorTotalCarrier,
        exteriorBoundaryAPCycle, addTotalRoleAPOne,
        scaleTotalRoleAPOne, phaseXi, pureAPCoefficient,
        poleCell, boundaryCell]
  · funext fold sector
    simp [canonicalCoupledMultiplicativeEulerTotalPath,
      canonicalMultiplicativeEulerTotalPath,
      canonicalEulerExteriorTotalCarrier, addTotalRoleAPOne,
      scaleTotalRoleAPOne]

/-! ## Exact failure of the intended finite transgression -/

/--
The natural source-first five-role current cannot equal a total Fold--AP
boundary plus its authentic exterior Euler seam.  Cancelling the exterior
carrier would make the old nonzero pole path a total boundary.
-/
theorem no_canonicalCoupledMultiplicativeEuler_finiteTransgression
    (cutoff : ℕ) (s : ℂ)
    (hszero : s ≠ 0) (hsone : s ≠ 1) :
    ¬ ∃ filling : TotalRoleAPTwo,
      canonicalCoupledMultiplicativeEulerTotalPath cutoff s =
        addTotalRoleAPOne
          (totalBoundaryTwo cutoff s filling)
          (scaleTotalRoleAPOne
            (phaseXi (junctionBoundarySource cutoff s))
            canonicalEulerExteriorTotalCarrier) := by
  rintro ⟨filling, hfill⟩
  apply canonicalMultiplicativeEulerTotalPath_not_boundary
    cutoff s hszero hsone
  refine ⟨filling, ?_⟩
  rw [canonicalCoupledMultiplicativeEulerTotalPath_decomposition] at hfill
  apply totalRoleAPOne_ext
  · funext role sector edge
    have hcoordinate := congrArg
      (fun chain : TotalRoleAPOne => chain.roleEdge role sector edge) hfill
    change
      (canonicalMultiplicativeEulerTotalPath cutoff s).roleEdge
            role sector edge +
          (phaseXi (junctionBoundarySource cutoff s) *
            canonicalEulerExteriorTotalCarrier.roleEdge role sector edge) =
        (totalBoundaryTwo cutoff s filling).roleEdge role sector edge +
          (phaseXi (junctionBoundarySource cutoff s) *
            canonicalEulerExteriorTotalCarrier.roleEdge role sector edge)
      at hcoordinate
    exact (add_right_cancel hcoordinate).symm
  · funext fold sector
    have hcoordinate := congrArg
      (fun chain : TotalRoleAPOne => chain.foldVertex fold sector) hfill
    change
      (canonicalMultiplicativeEulerTotalPath cutoff s).foldVertex fold sector +
          phaseXi (junctionBoundarySource cutoff s) *
            canonicalEulerExteriorTotalCarrier.foldVertex fold sector =
        (totalBoundaryTwo cutoff s filling).foldVertex fold sector +
          phaseXi (junctionBoundarySource cutoff s) *
            canonicalEulerExteriorTotalCarrier.foldVertex fold sector
      at hcoordinate
    exact (add_right_cancel hcoordinate).symm

/-- At a nonremoved finite Euler zero the coupled current has a closed
exterior seam, yet the proposed finite transgression still fails. -/
theorem coupledFiniteGate_fails_at_nonremovedEulerZero
    (cutoff : ℕ) (s : ℂ)
    (hboundary : junctionBoundarySource cutoff s = 0)
    (hszero : s ≠ 0) (hsone : s ≠ 1) :
    canonicalEulerExteriorSeam
        (canonicalMultiplicativeEulerEndpoint cutoff s) = 0 ∧
      ¬ ∃ filling : TotalRoleAPTwo,
        canonicalCoupledMultiplicativeEulerTotalPath cutoff s =
          addTotalRoleAPOne
            (totalBoundaryTwo cutoff s filling)
            (scaleTotalRoleAPOne
              (phaseXi (junctionBoundarySource cutoff s))
              canonicalEulerExteriorTotalCarrier) := by
  exact ⟨by simpa using hboundary,
    no_canonicalCoupledMultiplicativeEuler_finiteTransgression
      cutoff s hszero hsone⟩

end

end NativeCanonicalCoupledEulerAPTransgressionExecution
end AnalyticEEP
end HatHull
end EEPRH
