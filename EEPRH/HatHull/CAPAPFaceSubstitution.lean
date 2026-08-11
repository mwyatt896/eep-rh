import EEPRH.HatHull.APComplex
import EEPRH.HatHull.CAPSourceDisplacementTable

/-!
# The oriented CAP face substitution as a cellular chain map

The authenticated CAP source table records all twenty-two child occurrences,
including their relative sixfold orientations.  Fourier transforming those
orientations in the `r = ξ` sector gives the face substitution `σ₂` on the
four Anderson--Putnam faces.  This file derives `σ₂` from that occurrence
table and proves the exact cellular identity

`∂₂ σ₂ = σ₁ ∂₂`.

Thus the face substitution used by the CAP hierarchy is not entered as an
additional matrix assumption: it is computed from the typed source
occurrences and checked against the published AP boundary and edge
substitution matrices.
-/

namespace EEPRH
namespace HatHull
namespace CAPAPFaceSubstitution

open MetaTile
open CAPSourceDisplacementTable

noncomputable section

/-- AP face order is `(T,H,P,F)`. -/
def faceMetaTile : AP.Face → MetaTile :=
  ![T, H, P, F]

/-- Inverse conversion from a CAP metatile to the AP face index. -/
def metaTileFace : MetaTile → AP.Face
  | T => 0
  | H => 1
  | P => 2
  | F => 3

@[simp] theorem metaTileFace_faceMetaTile
    (face : AP.Face) :
    metaTileFace (faceMetaTile face) = face := by
  fin_cases face <;> rfl

@[simp] theorem faceMetaTile_metaTileFace
    (tile : MetaTile) :
    faceMetaTile (metaTileFace tile) = tile := by
  cases tile <;> rfl

/--
One entry of the CAP face substitution, obtained by summing `ξ^orientation`
over all typed child occurrences of the requested face inside the parent.
-/
def faceSubstitutionEntry
    (child parent : AP.Face) : AP.XiCoeff ℤ :=
  ∑ slot : ChildSlot (faceMetaTile parent),
    if childType (faceMetaTile parent) slot = faceMetaTile child then
      AP.xi ^ (sourceChildOrientation (faceMetaTile parent) slot).1
    else
      0

/-- The occurrence-derived `r = ξ` face substitution `σ₂`. -/
def faceSubstitution :
    Matrix AP.Face AP.Face (AP.XiCoeff ℤ) :=
  faceSubstitutionEntry

/--
The source occurrence sum reproduces the explicit four-face matrix.  Rows
are child faces and columns are parent faces, both in `(T,H,P,F)` order.
-/
theorem faceSubstitution_eq_displayed :
    faceSubstitution =
      !![
        0, AP.xi ^ 5, 0, 0;
        1, 2 + AP.xi ^ 4, 1 + AP.xi ^ 5, 1 + AP.xi ^ 5;
        0, 1 + AP.xi + AP.xi ^ 2, AP.xi, AP.xi;
        0, 1 + AP.xi ^ 2 + AP.xi ^ 4,
          AP.xi ^ 5 + AP.xi ^ 2,
          1 + AP.xi ^ 5 + AP.xi ^ 2
      ] := by
  funext child parent
  fin_cases child <;> fin_cases parent <;>
    decide

/--
The occurrence-derived face substitution is an exact cellular chain map:
its face boundaries agree with substituting the five AP edges.
-/
theorem boundary2_faceSubstitution :
    (AP.boundary2 (R := ℤ)) * faceSubstitution =
      (AP.substitution1 (R := ℤ)) * (AP.boundary2 (R := ℤ)) := by
  rw [faceSubstitution_eq_displayed]
  funext edge face
  fin_cases edge <;> fin_cases face <;>
    decide

/-! ## The exact closed two-current sector -/

/-- A finite `r = ξ` CAP face current. -/
abbrev FaceCurrent := AP.Face → AP.XiCoeff ℤ

/-- Cellular boundary of a CAP face current. -/
def faceBoundary (current : FaceCurrent) :
    AP.Edge → AP.XiCoeff ℤ :=
  (AP.boundary2 (R := ℤ)).mulVec current

/-- First explicit closed face current. -/
def closedCycleOne : FaceCurrent :=
  ![1, 1, 0, 0]

/-- Second explicit closed face current. -/
def closedCycleTwo : FaceCurrent :=
  ![AP.xi - 1, 0, 1, 0]

/-- Both basis currents have exactly zero cellular boundary. -/
@[simp] theorem faceBoundary_closedCycleOne :
    faceBoundary closedCycleOne = 0 := by
  funext edge
  fin_cases edge <;> decide

@[simp] theorem faceBoundary_closedCycleTwo :
    faceBoundary closedCycleTwo = 0 := by
  funext edge
  fin_cases edge <;> decide

/-- The first closed current remains in the closed two-current sector. -/
theorem faceSubstitution_closedCycleOne :
    faceSubstitution.mulVec closedCycleOne =
      fun face =>
        (3 - AP.xi) * closedCycleOne face +
          (2 * AP.xi) * closedCycleTwo face := by
  funext face
  fin_cases face <;> decide

/-- The second closed current remains in the same closed sector. -/
theorem faceSubstitution_closedCycleTwo :
    faceSubstitution.mulVec closedCycleTwo =
      fun face =>
        closedCycleOne face +
          AP.xi * closedCycleTwo face := by
  funext face
  fin_cases face <;> decide

/-- Coordinate matrix of substitution on the closed-current basis. -/
def closedCycleSubstitution :
    Matrix (Fin 2) (Fin 2) (AP.XiCoeff ℤ) :=
  !![3 - AP.xi, 1; 2 * AP.xi, AP.xi]

/--
The closed-current substitution has characteristic polynomial
`z² - 3z + 1`; its two reciprocal scale roots are the Hat inflation root
and its algebraic conjugate.
-/
theorem closedCycleSubstitution_quadratic :
    closedCycleSubstitution * closedCycleSubstitution -
          3 • closedCycleSubstitution + 1 =
      0 := by
  funext row column
  fin_cases row <;> fin_cases column <;> decide

/-- The closed-current substitution has determinant one. -/
theorem closedCycleSubstitution_det :
    closedCycleSubstitution.det = 1 := by
  decide

/-- Canonical alternating pairing on the two closed-current coordinates. -/
def closedCycleAlternatingForm :
    Matrix (Fin 2) (Fin 2) (AP.XiCoeff ℤ) :=
  !![0, 1; -1, 0]

/--
CAP substitution preserves the alternating closed-current flux exactly.
This is a genuine lossless law, but it is symplectic/indefinite rather than a
positive Hilbert norm.
-/
theorem closedCycleSubstitution_preserves_alternatingForm :
    closedCycleSubstitution.transpose *
          closedCycleAlternatingForm *
          closedCycleSubstitution =
      closedCycleAlternatingForm := by
  funext row column
  fin_cases row <;> fin_cases column <;> decide

/-! ## Exact integral companion normal form -/

/--
The integral companion matrix for multiplication by the Hat inflation unit in
the basis `(1, eta)`.  On column coordinates it sends
`(a,b)` to `(-b,a+3b)`.
-/
def frequencyCompanionSubstitution :
    Matrix (Fin 2) (Fin 2) (AP.XiCoeff ℤ) :=
  !![0, -1; 1, 3]

/--
Change of basis from integral companion coordinates to the two published
closed CAP cycles.  Its columns are the cyclic vector `e₂` and its image
under `closedCycleSubstitution`.
-/
def closedCycleCompanionBasis :
    Matrix (Fin 2) (Fin 2) (AP.XiCoeff ℤ) :=
  !![0, 1; 1, AP.xi]

/-- Explicit inverse of `closedCycleCompanionBasis`. -/
def closedCycleCompanionBasisInv :
    Matrix (Fin 2) (Fin 2) (AP.XiCoeff ℤ) :=
  !![-AP.xi, 1; 1, 0]

/-- The CAP-to-companion change of basis is unimodular. -/
theorem closedCycleCompanionBasis_det :
    closedCycleCompanionBasis.det = -1 := by
  decide

@[simp]
theorem closedCycleCompanionBasis_mul_inv :
    closedCycleCompanionBasis * closedCycleCompanionBasisInv = 1 := by
  funext row column
  fin_cases row <;> fin_cases column <;> decide

@[simp]
theorem closedCycleCompanionBasisInv_mul :
    closedCycleCompanionBasisInv * closedCycleCompanionBasis = 1 := by
  funext row column
  fin_cases row <;> fin_cases column <;> decide

/--
The occurrence-derived CAP substitution intertwines exactly with the integral
Hat frequency companion substitution.
-/
theorem closedCycleSubstitution_companion_intertwining :
    closedCycleSubstitution * closedCycleCompanionBasis =
      closedCycleCompanionBasis * frequencyCompanionSubstitution := by
  funext row column
  fin_cases row <;> fin_cases column <;> decide

/-- Conjugating the occurrence matrix gives the integral companion matrix. -/
theorem closedCycleSubstitution_conj_eq_frequencyCompanion :
    closedCycleCompanionBasisInv * closedCycleSubstitution *
          closedCycleCompanionBasis =
      frequencyCompanionSubstitution := by
  rw [Matrix.mul_assoc,
    closedCycleSubstitution_companion_intertwining,
    ← Matrix.mul_assoc, closedCycleCompanionBasisInv_mul,
    one_mul]

/--
The symmetric bilinear form invariant under the hyperbolic companion matrix.
Its determinant is negative, so it is a Lorentz/signed form rather than a
positive Hilbert energy.
-/
def frequencyCompanionLorentzForm :
    Matrix (Fin 2) (Fin 2) (AP.XiCoeff ℤ) :=
  !![2, 3; 3, 2]

/-- Exact signed conservation law in integral companion coordinates. -/
theorem frequencyCompanion_preserves_lorentzForm :
    frequencyCompanionSubstitution.transpose *
          frequencyCompanionLorentzForm *
          frequencyCompanionSubstitution =
      frequencyCompanionLorentzForm := by
  funext row column
  fin_cases row <;> fin_cases column <;> decide

/-- The invariant symmetric form is indefinite: its determinant is `-5`. -/
theorem frequencyCompanionLorentzForm_det :
    frequencyCompanionLorentzForm.det = -5 := by
  decide

end

end CAPAPFaceSubstitution
end HatHull
end EEPRH
