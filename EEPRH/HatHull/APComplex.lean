import EEPRH.HatHull.Hierarchy
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# The published Hat Anderson--Putnam complex in the `r = ξ` sector

Baake--Gähler--Sadun give the cellular boundary maps of the uncollared Hat
Anderson--Putnam complex over the cyclic rotation ring.  The only
representations contributing to `H¹` are `r = ξ` and its conjugate
`r = ξ⁵`, where `ξ` is a primitive sixth root satisfying
`ξ² - ξ + 1 = 0`.

This file enters the displayed boundary and substitution matrices literally
and checks their algebraic identities over the exact quadratic ring
`R[ξ]/(ξ²-ξ+1)`.  Thus the rank-four cohomology carrier used by EEP is now
connected to the published cellular formulas rather than introduced only as
an unexplained four-coordinate module.
-/

namespace EEPRH
namespace HatHull
namespace AP

open scoped QuadraticAlgebra BigOperators

/-- Exact coefficient ring for a primitive sixth root `ξ`. -/
abbrev XiCoeff (R : Type*) [CommRing R] :=
  QuadraticAlgebra R (-1 : R) (1 : R)

/-- The distinguished sixth-root coordinate. -/
def xi {R : Type*} [CommRing R] : XiCoeff R :=
  QuadraticAlgebra.omega

@[simp]
theorem xi_re {R : Type*} [CommRing R] :
    (xi : XiCoeff R).re = 0 :=
  rfl

@[simp]
theorem xi_im {R : Type*} [CommRing R] :
    (xi : XiCoeff R).im = 1 :=
  rfl

/-- `ξ²-ξ+1=0`. -/
theorem xi_relation {R : Type*} [CommRing R] :
    (xi : XiCoeff R) ^ 2 - xi + 1 = 0 := by
  ext <;> simp [xi, pow_two]

@[simp]
theorem xi_sq {R : Type*} [CommRing R] :
    (xi : XiCoeff R) ^ 2 = xi - 1 := by
  rw [← sub_eq_zero]
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    using xi_relation (R := R)

@[simp]
theorem xi_cube {R : Type*} [CommRing R] :
    (xi : XiCoeff R) ^ 3 = -1 := by
  calc
    (xi : XiCoeff R) ^ 3 = xi ^ 2 * xi := by ring
    _ = (xi - 1) * xi := by rw [xi_sq]
    _ = -1 := by
      ext <;> simp [xi] <;> ring

@[simp]
theorem xi_six {R : Type*} [CommRing R] :
    (xi : XiCoeff R) ^ 6 = 1 := by
  ext <;> simp [xi, pow_succ] <;> ring

abbrev Edge := Fin 5
abbrev Face := Fin 4

/--
The one surviving vertex-row of `∂₁` in the `r=ξ` representation, in edge
order `A,B,X,F,L`.
-/
def boundary1
    {R : Type*} [CommRing R] :
    Edge → XiCoeff R :=
  ![xi ^ 5 - xi ^ 3, 1 - xi ^ 2, -1, 0, 1 - xi ^ 3]

/--
The displayed `5×4` cellular boundary `∂₂`, in face order `T,H,P,F`.
-/
def boundary2
    {R : Type*} [CommRing R] :
    Matrix Edge Face (XiCoeff R) :=
  !![
    xi + xi ^ 5, -1, xi ^ 5, 0;
    -1, xi + xi ^ 5, -xi ^ 5, -xi ^ 5;
    0, 0, (xi - xi ^ 5) * (1 + xi ^ 3), xi ^ 4 - xi ^ 2;
    0, 0, 0, xi - xi ^ 3;
    0, 0, 0, xi ^ 4 + xi ^ 5
  ]

/-- Cellular composition `∂₁∂₂`. -/
def boundaryComposite
    {R : Type*} [CommRing R]
    (face : Face) :
    XiCoeff R :=
  ∑ edge : Edge, boundary1 edge * boundary2 edge face

/-- The published cellular formulas form a chain complex exactly. -/
theorem boundary1_boundary2
    {R : Type*} [CommRing R] :
    ∀ face : Face, boundaryComposite (R := R) face = 0 := by
  intro face
  fin_cases face <;>
    ext <;>
    simp [boundaryComposite, boundary1, boundary2, xi, pow_succ,
      Fin.sum_univ_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;>
    ring

/-- Row-cochain multiplication by a cellular matrix. -/
def rowMul
    {R : Type*} [CommRing R]
    {m n : ℕ}
    (row : Fin m → XiCoeff R)
    (matrix : Matrix (Fin m) (Fin n) (XiCoeff R)) :
    Fin n → XiCoeff R :=
  fun column => ∑ index, row index * matrix index column

/-- A cellular one-cocycle in the `r=ξ` representation. -/
def IsCocycle
    {R : Type*} [CommRing R]
    (cochain : Edge → XiCoeff R) : Prop :=
  rowMul cochain boundary2 = 0

/-- Published cocycle `μ₁`. -/
def mu1
    {R : Type*} [CommRing R] :
    Edge → XiCoeff R :=
  ![1 + xi ^ 5, 1 + xi ^ 5, 1, 0, 0]

/-- Published cocycle `μ₂`. -/
def mu2
    {R : Type*} [CommRing R] :
    Edge → XiCoeff R :=
  ![xi + xi ^ 2, xi + xi ^ 2, 0, 1, 0]

/-- Published cocycle `μ₃`. -/
def mu3
    {R : Type*} [CommRing R] :
    Edge → XiCoeff R :=
  ![1 + xi ^ 5, 1 + xi ^ 5, 0, 0, 1]

theorem mu1_cocycle {R : Type*} [CommRing R] :
    IsCocycle (mu1 (R := R)) := by
  funext face
  fin_cases face <;>
    ext <;>
    simp [rowMul, mu1, boundary2, xi, pow_succ,
      Fin.sum_univ_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;>
    ring

theorem mu2_cocycle {R : Type*} [CommRing R] :
    IsCocycle (mu2 (R := R)) := by
  funext face
  fin_cases face <;>
    ext <;>
    simp [rowMul, mu2, boundary2, xi, pow_succ,
      Fin.sum_univ_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;>
    ring

theorem mu3_cocycle {R : Type*} [CommRing R] :
    IsCocycle (mu3 (R := R)) := by
  funext face
  fin_cases face <;>
    ext <;>
    simp [rowMul, mu3, boundary2, xi, pow_succ,
      Fin.sum_univ_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;>
    ring

/--
The cellular coboundary row is exactly `2μ₃-μ₁`, the relation used in
the published `H¹` quotient.
-/
theorem boundary1_eq_two_mu3_sub_mu1
    {R : Type*} [CommRing R] :
    (boundary1 : Edge → XiCoeff R) =
      fun edge => 2 * mu3 edge - mu1 edge := by
  funext edge
  fin_cases edge <;>
    ext <;>
    simp [boundary1, mu1, mu3, xi, pow_succ] <;>
    ring

/-- The published edge-substitution matrix `σ₁`. -/
def substitution1
    {R : Type*} [CommRing R] :
    Matrix Edge Edge (XiCoeff R) :=
  !![
    0, 1, 0, 0, 0;
    1, 0, 0, 0, 0;
    1 - xi ^ 4, xi - xi ^ 3, 1 + xi ^ 5 - xi ^ 3, 1 - xi ^ 3, 0;
    0, 0, -xi ^ 4, -xi ^ 4, 0;
    0, 0, 1, 1, xi ^ 5
  ]

/-- Published substitution action on `μ₁`. -/
theorem mu1_substitution
    {R : Type*} [CommRing R] :
    rowMul (mu1 (R := R)) substitution1 =
      fun edge =>
        (2 + xi ^ 5) * mu1 edge + 2 * mu2 edge := by
  funext edge
  fin_cases edge <;>
    ext <;>
    simp [rowMul, mu1, mu2, substitution1, xi, pow_succ,
      Fin.sum_univ_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;>
    ring

/-- Published substitution action on `μ₂`. -/
theorem mu2_substitution
    {R : Type*} [CommRing R] :
    rowMul (mu2 (R := R)) substitution1 =
      fun edge => xi * (mu1 edge + mu2 edge) := by
  funext edge
  fin_cases edge <;>
    ext <;>
    simp [rowMul, mu1, mu2, substitution1, xi, pow_succ,
      Fin.sum_univ_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;>
    ring

end AP
end HatHull
end EEPRH
