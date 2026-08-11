import EEPRH.AnalyticEEP.NativeEulerAPFoldBicomplexExecution

/-!
# Execution of the total-complex Euler AP transgression gate

The Fold--AP bicomplex is a genuine chain complex, but that fact alone does
not show that the canonical multiplicative Euler path is a total boundary.
This file tests precisely that first finite gate.

The AP cocycle pairing of a total boundary is forced to lie in the image of
the two Fold-Jacobian columns.  The boundary role reads the complete
pole--collar Fold-edge period.  Hence if the boundary-role period is zero,
the Fold-edge period is zero; its contribution to the pole role is then zero
as well.  The canonical multiplicative path, however, has zero boundary-role
period and nonzero pole-role period away from `s = 0, 1`.

Therefore the most direct total-complex repair still does not fill the
existing pole-only endpoint path.  A successful transgression must construct
a different arithmetic relative current; it cannot merely place the old
path in the new bicomplex.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerAPTotalTransgressionExecution

open scoped BigOperators QuadraticAlgebra
open NativeCanonicalEulerAPFillingFactorizationExecution
open NativeCanonicalEulerAPStokesExecution
open NativeCanonicalEulerEndpointSector
open NativeCanonicalEulerRoleLabelledAPPathExecution
open NativeEulerAPFoldBicomplexExecution
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPTileFirst
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Cohomology readout of a total boundary -/

/-- Evaluate one AP cocycle on one role and chirality sector of a total
degree-one chain. -/
def totalRoleCocyclePairing
    (cochain : AP.Edge → AP.XiCoeff PhaseScalar)
    (chain : TotalRoleAPOne)
    (role : EulerCAPCellKind) (sector : Fin 2) :
    AP.XiCoeff PhaseScalar :=
  apEdgePairing cochain (chain.roleEdge role sector)

/-- Cellular Stokes removes the AP-face part of a total boundary.  What
remains is exactly the Fold-role boundary of the AP periods carried by its
two Fold edges. -/
theorem totalRoleCocyclePairing_totalBoundaryTwo
    (cochain : AP.Edge → AP.XiCoeff PhaseScalar)
    (hcocycle : AP.IsCocycle cochain)
    (cutoff : ℕ) (s : ℂ) (chain : TotalRoleAPTwo)
    (role : EulerCAPCellKind) (sector : Fin 2) :
    totalRoleCocyclePairing cochain
        (totalBoundaryTwo cutoff s chain) role sector =
      foldRoleBoundary cutoff s
        (fun fold =>
          apEdgePairing cochain (chain.foldEdge fold sector)) role := by
  unfold totalRoleCocyclePairing totalBoundaryTwo
  change
    apEdgePairing cochain
        (fun edge =>
          eulerCAPFaceBoundary (chain.roleFace role sector) edge +
            ∑ fold : EulerFoldCell,
              foldBoundaryCoefficient cutoff s fold role *
                chain.foldEdge fold sector edge) = _
  rw [show
    (fun edge =>
      eulerCAPFaceBoundary (chain.roleFace role sector) edge +
        ∑ fold : EulerFoldCell,
          foldBoundaryCoefficient cutoff s fold role *
            chain.foldEdge fold sector edge) =
      eulerCAPFaceBoundary (chain.roleFace role sector) +
        (fun edge =>
          ∑ fold : EulerFoldCell,
            foldBoundaryCoefficient cutoff s fold role *
              chain.foldEdge fold sector edge) by rfl]
  have pairing_add
      (left right : AP.Edge → AP.XiCoeff PhaseScalar) :
      apEdgePairing cochain (left + right) =
        apEdgePairing cochain left + apEdgePairing cochain right := by
    unfold apEdgePairing
    change
      (∑ edge : AP.Edge,
        cochain edge * (left edge + right edge)) = _
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
  rw [pairing_add,
    apEdgePairing_faceBoundary_eq_zero
      cochain hcocycle (chain.roleFace role sector), zero_add]
  unfold apEdgePairing foldRoleBoundary
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro fold _
  apply Finset.sum_congr rfl
  intro edge _
  ring

/-! ## The old multiplicative endpoint inside the new total complex -/

/-- Put the already-constructed canonical multiplicative AP path in its
primitive pole role.  No Fold-vertex witness is inserted. -/
def canonicalMultiplicativeEulerTotalPath
    (cutoff : ℕ) (s : ℂ) : TotalRoleAPOne where
  roleEdge role sector :=
    if role = poleCell then
      canonicalEulerAPPath
        (canonicalMultiplicativeEulerEndpoint cutoff s) sector
    else
      0
  foldVertex _ _ := 0

@[simp]
theorem canonicalMultiplicativeEulerTotalPath_boundaryRole
    (cutoff : ℕ) (s : ℂ) (sector : Fin 2) :
    (canonicalMultiplicativeEulerTotalPath cutoff s).roleEdge
        boundaryCell sector = 0 := by
  simp [canonicalMultiplicativeEulerTotalPath,
    boundaryCell, poleCell]

@[simp]
theorem canonicalMultiplicativeEulerTotalPath_poleRole
    (cutoff : ℕ) (s : ℂ) (sector : Fin 2) :
    (canonicalMultiplicativeEulerTotalPath cutoff s).roleEdge
        poleCell sector =
      canonicalEulerAPPath
        (canonicalMultiplicativeEulerEndpoint cutoff s) sector := by
  simp [canonicalMultiplicativeEulerTotalPath]

/-- The real first-cocycle reading in the second chirality sector is the
nonzero pole variation. -/
theorem canonicalMultiplicativeEulerTotalPath_pole_mu1_re
    (cutoff : ℕ) (s : ℂ) :
    (totalRoleCocyclePairing
      (AP.mu1 (R := PhaseScalar))
      (canonicalMultiplicativeEulerTotalPath cutoff s)
      poleCell 1).re = junctionPoleSource cutoff s := by
  have hreadout := congrFun
    (canonicalEulerAPPath_readout
      (canonicalMultiplicativeEulerEndpoint cutoff s)) 2
  simpa [totalRoleCocyclePairing,
    normalizedAPPathReadout, normalizedSectorReadout] using hreadout

/-! ## Exact obstruction at the finite transgression gate -/

/-- If the old multiplicative path were a total boundary, its zero boundary
role would force the pole-role AP period to vanish. -/
theorem polePairing_zero_of_oldPath_is_totalBoundary
    (cutoff : ℕ) (s : ℂ)
    (filling : TotalRoleAPTwo)
    (hfill :
      totalBoundaryTwo cutoff s filling =
        canonicalMultiplicativeEulerTotalPath cutoff s) :
    totalRoleCocyclePairing
        (AP.mu1 (R := PhaseScalar))
        (canonicalMultiplicativeEulerTotalPath cutoff s)
        poleCell 1 = 0 := by
  let periods : EulerFoldCell → AP.XiCoeff PhaseScalar :=
    fun fold =>
      apEdgePairing (AP.mu1 (R := PhaseScalar))
        (filling.foldEdge fold 1)
  have hboundaryPair :
      foldRoleBoundary cutoff s periods boundaryCell = 0 := by
    rw [← totalRoleCocyclePairing_totalBoundaryTwo
      AP.mu1 AP.mu1_cocycle cutoff s filling boundaryCell 1,
      hfill]
    simp [totalRoleCocyclePairing, apEdgePairing]
  have hfoldOC : periods foldOC = 0 := by
    simpa using hboundaryPair
  rw [← hfill,
    totalRoleCocyclePairing_totalBoundaryTwo
      AP.mu1 AP.mu1_cocycle cutoff s filling poleCell 1]
  simp [periods, hfoldOC]

/-- Away from the removed points, no total role--AP two-chain fills the old
canonical multiplicative path.  This theorem is independent of a Xi-zero
premise, so in particular the obstruction survives at a closed exterior
seam. -/
theorem canonicalMultiplicativeEulerTotalPath_not_boundary
    (cutoff : ℕ) (s : ℂ)
    (hszero : s ≠ 0) (hsone : s ≠ 1) :
    ¬ ∃ filling : TotalRoleAPTwo,
      totalBoundaryTwo cutoff s filling =
        canonicalMultiplicativeEulerTotalPath cutoff s := by
  rintro ⟨filling, hfill⟩
  have hpolePair :=
    polePairing_zero_of_oldPath_is_totalBoundary
      cutoff s filling hfill
  have hpoleZero : junctionPoleSource cutoff s = 0 := by
    rw [← canonicalMultiplicativeEulerTotalPath_pole_mu1_re cutoff s]
    rw [hpolePair]
    rfl
  exact
    (junctionPoleSource_ne_zero_of_ne_zero_one
      cutoff s hszero hsone) hpoleZero

/-- Bundled finite-gate result: even a closed Euler exterior seam does not
make the old multiplicative path a boundary in the correctly constructed
Fold--AP total complex. -/
theorem oldPath_totalTransgressionGate_fails_at_nonremovedEulerZero
    (cutoff : ℕ) (s : ℂ)
    (hboundary : junctionBoundarySource cutoff s = 0)
    (hszero : s ≠ 0) (hsone : s ≠ 1) :
    canonicalEulerExteriorSeam
        (canonicalMultiplicativeEulerEndpoint cutoff s) = 0 ∧
      ¬ ∃ filling : TotalRoleAPTwo,
        totalBoundaryTwo cutoff s filling =
          canonicalMultiplicativeEulerTotalPath cutoff s := by
  exact ⟨by simpa using hboundary,
    canonicalMultiplicativeEulerTotalPath_not_boundary
      cutoff s hszero hsone⟩

end

end NativeCanonicalEulerAPTotalTransgressionExecution
end AnalyticEEP
end HatHull
end EEPRH
