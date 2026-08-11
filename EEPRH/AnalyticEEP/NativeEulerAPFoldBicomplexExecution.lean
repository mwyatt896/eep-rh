import EEPRH.AnalyticEEP.NativeCanonicalEulerAPFillingFactorizationExecution

/-!
# The linearized Euler Fold--AP total complex

The existing authenticated carrier contains two independent pieces of
structure:

* the Anderson--Putnam cellular boundary `∂AP`; and
* the two nonlinear Euler Fold laws `c = a p` and `b = o c`.

This file puts their linearizations in one chain complex.  The two Fold cells
have boundaries given by the exact Jacobian rows

`δc - p δa - a δp` and `δb - c δo - o δc`.

Tensoring this two-term role complex with the AP face--edge--vertex complex
produces a total differential.  The mixed terms cancel with the Koszul sign,
and `dTotal₁ (dTotal₂ x) = 0` is proved without a zero, Xi, passivity,
critical-line, or RH hypothesis.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPFoldBicomplexExecution

open scoped BigOperators QuadraticAlgebra
open NativeCanonicalEulerAPStokesExecution
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPTileFirst
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The two-term Fold role complex -/

/-- The two Fold cells: `(prime, Archimedean) -> collar` and
`(pole, collar) -> boundary`. -/
abbrev EulerFoldCell := Fin 2

/-- The prime--Archimedean Fold cell. -/
def foldPA : EulerFoldCell := 0

/-- The pole--collar Fold cell. -/
def foldOC : EulerFoldCell := 1

/-- Embed one native phase coefficient into the AP sixth-root ring. -/
def phaseXi (value : PhaseScalar) : AP.XiCoeff PhaseScalar :=
  QuadraticAlgebra.C value

@[simp] theorem phaseXi_zero : phaseXi 0 = 0 := rfl
@[simp] theorem phaseXi_one : phaseXi 1 = 1 := rfl
@[simp] theorem phaseXi_neg (value : PhaseScalar) :
    phaseXi (-value) = -phaseXi value := by
  ext <;> simp [phaseXi]

/-- Boundary coefficient of a Fold cell in the five-role port space.

The first row is `C - p A - a P`; the second is `B - c O - o C`.
The coefficients are read from the canonical source before any spectral zero
is inspected. -/
def foldBoundaryCoefficient
    (cutoff : ℕ) (s : ℂ) :
    EulerFoldCell → EulerCAPCellKind → AP.XiCoeff PhaseScalar :=
  ![
    ![
      -phaseXi (junctionArchimedeanSource cutoff s),
      -phaseXi (junctionPrimeSource cutoff s),
      0,
      1,
      0
    ],
    ![
      0,
      0,
      -phaseXi (junctionCollarSource cutoff s),
      -phaseXi (junctionPoleSource cutoff s),
      1
    ]
  ]

/-- Boundary of a current on the two Fold cells. -/
def foldRoleBoundary
    (cutoff : ℕ) (s : ℂ)
    (current : EulerFoldCell → AP.XiCoeff PhaseScalar) :
    EulerCAPCellKind → AP.XiCoeff PhaseScalar :=
  fun role =>
    ∑ fold : EulerFoldCell,
      foldBoundaryCoefficient cutoff s fold role * current fold

@[simp]
theorem foldRoleBoundary_prime
    (cutoff : ℕ) (s : ℂ)
    (current : EulerFoldCell → AP.XiCoeff PhaseScalar) :
    foldRoleBoundary cutoff s current primeCell =
      -phaseXi (junctionArchimedeanSource cutoff s) * current foldPA := by
  simp [foldRoleBoundary, foldBoundaryCoefficient, foldPA, foldOC,
    primeCell]

@[simp]
theorem foldRoleBoundary_archimedean
    (cutoff : ℕ) (s : ℂ)
    (current : EulerFoldCell → AP.XiCoeff PhaseScalar) :
    foldRoleBoundary cutoff s current archimedeanCell =
      -phaseXi (junctionPrimeSource cutoff s) * current foldPA := by
  simp [foldRoleBoundary, foldBoundaryCoefficient, foldPA, foldOC,
    archimedeanCell]

@[simp]
theorem foldRoleBoundary_pole
    (cutoff : ℕ) (s : ℂ)
    (current : EulerFoldCell → AP.XiCoeff PhaseScalar) :
    foldRoleBoundary cutoff s current poleCell =
      -phaseXi (junctionCollarSource cutoff s) * current foldOC := by
  simp [foldRoleBoundary, foldBoundaryCoefficient, foldPA, foldOC,
    poleCell]

@[simp]
theorem foldRoleBoundary_collar
    (cutoff : ℕ) (s : ℂ)
    (current : EulerFoldCell → AP.XiCoeff PhaseScalar) :
    foldRoleBoundary cutoff s current collarCell =
      current foldPA -
        phaseXi (junctionPoleSource cutoff s) * current foldOC := by
  simp [foldRoleBoundary, foldBoundaryCoefficient, foldPA, foldOC,
    collarCell]
  rfl

@[simp]
theorem foldRoleBoundary_boundary
    (cutoff : ℕ) (s : ℂ)
    (current : EulerFoldCell → AP.XiCoeff PhaseScalar) :
    foldRoleBoundary cutoff s current boundaryCell = current foldOC := by
  simp [foldRoleBoundary, foldBoundaryCoefficient, foldPA, foldOC,
    boundaryCell]

/-! ## AP boundary helpers -/

/-- The surviving AP vertex boundary of an AP edge current. -/
def apBoundaryOne
    (edgeCurrent : AP.Edge → AP.XiCoeff PhaseScalar) :
    AP.XiCoeff PhaseScalar :=
  ∑ edge : AP.Edge, AP.boundary1 edge * edgeCurrent edge

@[simp]
theorem apBoundaryOne_zero : apBoundaryOne (0 : AP.Edge → AP.XiCoeff PhaseScalar) = 0 := by
  simp [apBoundaryOne]

theorem apBoundaryOne_add
    (left right : AP.Edge → AP.XiCoeff PhaseScalar) :
    apBoundaryOne (left + right) =
      apBoundaryOne left + apBoundaryOne right := by
  unfold apBoundaryOne
  change
    (∑ edge : AP.Edge,
      AP.boundary1 edge * (left edge + right edge)) = _
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]

theorem apBoundaryOne_smul
    (coefficient : AP.XiCoeff PhaseScalar)
    (edgeCurrent : AP.Edge → AP.XiCoeff PhaseScalar) :
    apBoundaryOne (fun edge => coefficient * edgeCurrent edge) =
      coefficient * apBoundaryOne edgeCurrent := by
  unfold apBoundaryOne
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro edge _
  ring

/-- The literal published matrices satisfy `∂₁∂₂=0` on every face current. -/
theorem apBoundaryOne_faceBoundary
    (faceCurrent : EulerCAPFaceCurrent PhaseScalar) :
    apBoundaryOne (eulerCAPFaceBoundary faceCurrent) = 0 := by
  unfold apBoundaryOne eulerCAPFaceBoundary Matrix.mulVec dotProduct
  calc
    (∑ edge : AP.Edge,
        AP.boundary1 edge *
          ∑ face : AP.Face,
            AP.boundary2 edge face * faceCurrent face) =
        ∑ face : AP.Face,
          (∑ edge : AP.Edge,
            AP.boundary1 edge * AP.boundary2 edge face) *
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
      have hface :
          (∑ edge : AP.Edge,
            AP.boundary1 edge *
              AP.boundary2 (R := PhaseScalar) edge face) = 0 := by
        simpa [AP.boundaryComposite] using
          (AP.boundary1_boundary2 (R := PhaseScalar) face)
      rw [hface]
      simp

/-! ## The total role--AP complex in degrees two, one and zero -/

/-- A degree-two total chain consists of AP faces carrying roles and AP
edges carrying Fold cells. -/
structure TotalRoleAPTwo where
  roleFace : EulerCAPCellKind → Fin 2 → EulerCAPFaceCurrent PhaseScalar
  foldEdge : EulerFoldCell → Fin 2 → AP.Edge → AP.XiCoeff PhaseScalar

/-- A degree-one total chain consists of role-labelled AP edges and one AP
vertex coefficient for each Fold cell. -/
structure TotalRoleAPOne where
  roleEdge : EulerCAPCellKind → Fin 2 → AP.Edge → AP.XiCoeff PhaseScalar
  foldVertex : EulerFoldCell → Fin 2 → AP.XiCoeff PhaseScalar

/-- Degree-zero total chains are role-labelled AP vertex coefficients. -/
abbrev TotalRoleAPZero :=
  EulerCAPCellKind → Fin 2 → AP.XiCoeff PhaseScalar

/-- Total boundary in degree two.  The negative sign on the Fold-vertex
component is the tensor-product/Koszul sign. -/
def totalBoundaryTwo
    (cutoff : ℕ) (s : ℂ)
    (chain : TotalRoleAPTwo) : TotalRoleAPOne where
  roleEdge role sector edge :=
    eulerCAPFaceBoundary (chain.roleFace role sector) edge +
      ∑ fold : EulerFoldCell,
        foldBoundaryCoefficient cutoff s fold role *
          chain.foldEdge fold sector edge
  foldVertex fold sector :=
    -apBoundaryOne (chain.foldEdge fold sector)

/-- Total boundary in degree one. -/
def totalBoundaryOne
    (cutoff : ℕ) (s : ℂ)
    (chain : TotalRoleAPOne) : TotalRoleAPZero :=
  fun role sector =>
    apBoundaryOne (chain.roleEdge role sector) +
      foldRoleBoundary cutoff s (fun fold => chain.foldVertex fold sector) role

/-- The mixed AP/Fold terms cancel exactly, so the combined construction is
a chain complex. -/
theorem totalBoundaryOne_totalBoundaryTwo
    (cutoff : ℕ) (s : ℂ) (chain : TotalRoleAPTwo) :
    totalBoundaryOne cutoff s (totalBoundaryTwo cutoff s chain) = 0 := by
  funext role sector
  change
    apBoundaryOne
        (fun edge =>
          eulerCAPFaceBoundary (chain.roleFace role sector) edge +
            ∑ fold : EulerFoldCell,
              foldBoundaryCoefficient cutoff s fold role *
                chain.foldEdge fold sector edge) +
      (∑ fold : EulerFoldCell,
        foldBoundaryCoefficient cutoff s fold role *
          (-apBoundaryOne (chain.foldEdge fold sector))) = 0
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
  rw [apBoundaryOne_add,
    apBoundaryOne_faceBoundary]
  simp only [zero_add]
  rw [show
    apBoundaryOne
      (fun edge =>
        ∑ fold : EulerFoldCell,
          foldBoundaryCoefficient cutoff s fold role *
            chain.foldEdge fold sector edge) =
      ∑ fold : EulerFoldCell,
        foldBoundaryCoefficient cutoff s fold role *
          apBoundaryOne (chain.foldEdge fold sector) by
    unfold apBoundaryOne
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro fold _
    apply Finset.sum_congr rfl
    intro edge _
    ring]
  simp

end

end NativeEulerAPFoldBicomplexExecution
end AnalyticEEP
end HatHull
end EEPRH
