import EEPRH.AnalyticEEP.NativeEulerAPInflationHolonomyExecution

/-!
# Reversible role--scale transfer for the Euler/AP carrier

The nonlinear Euler Fold is not itself a linear scattering operator.  This
file gives it a parameter-free reversible realization by retaining the
collar and boundary registers as memory.  It also constructs the explicit
inverse of the authenticated two-period AP inflation matrix.

The two pieces are deliberately proved before any spectral parameter,
completed Euler zero, positivity statement, or RH premise is introduced.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPReversibleRoleScaleTransfer

open scoped QuadraticAlgebra
open NativeEulerAPInflationHolonomyExecution
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## A reversible nonlinear Fold on all five arithmetic roles -/

/-- Role order: prime, Archimedean, pole, collar, boundary. -/
abbrev ReversibleRoleState (R : Type*) := Fin 5 → R

/--
The native Fold written as a triangular reversible update.  The primitive
roles are retained.  The collar and boundary registers accumulate the two
Fold products instead of overwriting information.
-/
def reversibleEulerFold
    {R : Type*} [CommRing R]
    (state : ReversibleRoleState R) : ReversibleRoleState R :=
  ![
    state 0,
    state 1,
    state 2,
    state 3 + state 1 * state 0,
    state 4 + state 2 * (state 3 + state 1 * state 0)
  ]

/-- Reverse the two triangular Fold updates. -/
def reversibleEulerUnfold
    {R : Type*} [CommRing R]
    (state : ReversibleRoleState R) : ReversibleRoleState R :=
  ![
    state 0,
    state 1,
    state 2,
    state 3 - state 1 * state 0,
    state 4 - state 2 * state 3
  ]

@[simp]
theorem reversibleEulerUnfold_fold
    {R : Type*} [CommRing R]
    (state : ReversibleRoleState R) :
    reversibleEulerUnfold (reversibleEulerFold state) = state := by
  funext role
  fin_cases role <;>
    simp [reversibleEulerFold, reversibleEulerUnfold] <;>
    ring

@[simp]
theorem reversibleEulerFold_unfold
    {R : Type*} [CommRing R]
    (state : ReversibleRoleState R) :
    reversibleEulerFold (reversibleEulerUnfold state) = state := by
  funext role
  fin_cases role <;>
    simp [reversibleEulerFold, reversibleEulerUnfold] <;>
    ring

/-- The five-role Fold is an actual equivalence once its two output registers
are retained as memory. -/
def reversibleEulerFoldEquiv
    (R : Type*) [CommRing R] :
    ReversibleRoleState R ≃ ReversibleRoleState R where
  toFun := reversibleEulerFold
  invFun := reversibleEulerUnfold
  left_inv := reversibleEulerUnfold_fold
  right_inv := reversibleEulerFold_unfold

/-- Seed containing only the three primitive arithmetic roles. -/
def primitiveEulerRoleSeed
    {R : Type*} [CommRing R]
    (prime archimedean pole : R) : ReversibleRoleState R :=
  ![prime, archimedean, pole, 0, 0]

/-- On a primitive seed, the reversible update computes exactly the two
native nonlinear Fold outputs. -/
theorem reversibleEulerFold_primitiveSeed
    {R : Type*} [CommRing R]
    (prime archimedean pole : R) :
    reversibleEulerFold
        (primitiveEulerRoleSeed prime archimedean pole) =
      ![prime, archimedean, pole,
        archimedean * prime,
        pole * (archimedean * prime)] := by
  funext role
  fin_cases role <;>
    simp [reversibleEulerFold, primitiveEulerRoleSeed]

/-! ## Exact tangent equivalence of the reversible Fold -/

/-- Differential of the reversible Fold at an arbitrary five-role base
state.  This is universal in the base coordinates; it contains no spectral
parameter or zero predicate. -/
def reversibleEulerFoldJacobian
    {R : Type*} [CommRing R]
    (base : ReversibleRoleState R) :
    ReversibleRoleState R →ₗ[R] ReversibleRoleState R where
  toFun variation := ![
    variation 0,
    variation 1,
    variation 2,
    variation 3 + variation 1 * base 0 + base 1 * variation 0,
    variation 4 +
      variation 2 * (base 3 + base 1 * base 0) +
      base 2 *
        (variation 3 + variation 1 * base 0 + base 1 * variation 0)
  ]
  map_add' left right := by
    funext role
    fin_cases role <;>
      simp <;>
      ring
  map_smul' scalar variation := by
    funext role
    fin_cases role <;>
      simp <;>
      ring

/-- Differential of the inverse triangular update. -/
def reversibleEulerUnfoldJacobian
    {R : Type*} [CommRing R]
    (baseAfter : ReversibleRoleState R) :
    ReversibleRoleState R →ₗ[R] ReversibleRoleState R where
  toFun variation := ![
    variation 0,
    variation 1,
    variation 2,
    variation 3 - variation 1 * baseAfter 0 - baseAfter 1 * variation 0,
    variation 4 - variation 2 * baseAfter 3 - baseAfter 2 * variation 3
  ]
  map_add' left right := by
    funext role
    fin_cases role <;>
      simp <;>
      ring
  map_smul' scalar variation := by
    funext role
    fin_cases role <;>
      simp <;>
      ring

@[simp]
theorem reversibleEulerUnfoldJacobian_foldJacobian
    {R : Type*} [CommRing R]
    (base variation : ReversibleRoleState R) :
    reversibleEulerUnfoldJacobian (reversibleEulerFold base)
        (reversibleEulerFoldJacobian base variation) = variation := by
  funext role
  fin_cases role <;>
    simp [reversibleEulerFoldJacobian,
      reversibleEulerUnfoldJacobian, reversibleEulerFold] <;>
    ring

@[simp]
theorem reversibleEulerFoldJacobian_unfoldJacobian
    {R : Type*} [CommRing R]
    (baseAfter variation : ReversibleRoleState R) :
    reversibleEulerFoldJacobian (reversibleEulerUnfold baseAfter)
        (reversibleEulerUnfoldJacobian baseAfter variation) = variation := by
  funext role
  fin_cases role <;>
    simp [reversibleEulerFoldJacobian,
      reversibleEulerUnfoldJacobian, reversibleEulerUnfold] <;>
    ring

/-- The complete Fold tangent is invertible at every base state. -/
def reversibleEulerFoldJacobianEquiv
    {R : Type*} [CommRing R]
    (base : ReversibleRoleState R) :
    ReversibleRoleState R ≃ₗ[R] ReversibleRoleState R where
  toFun := reversibleEulerFoldJacobian base
  invFun := reversibleEulerUnfoldJacobian (reversibleEulerFold base)
  left_inv := reversibleEulerUnfoldJacobian_foldJacobian base
  right_inv := by
    intro variation
    simpa using
      reversibleEulerFoldJacobian_unfoldJacobian
        (reversibleEulerFold base) variation
  map_add' := (reversibleEulerFoldJacobian base).map_add
  map_smul' := (reversibleEulerFoldJacobian base).map_smul

/-! ## Explicit inverse of the authenticated AP holonomy action -/

/-- Inverse of the determinant-one AP holonomy matrix. -/
def apInflationHolonomyInverseMatrix :
    Matrix (Fin 2) (Fin 2) (AP.XiCoeff PhaseScalar) :=
  !![
    AP.xi, -2;
    -AP.xi, 2 + AP.xi ^ 5
  ]

/-- Left inverse identity for AP inflation holonomy. -/
theorem apInflationHolonomyInverseMatrix_mul :
    apInflationHolonomyInverseMatrix * apInflationHolonomyMatrix = 1 := by
  apply Matrix.ext
  intro row column
  fin_cases row <;> fin_cases column <;>
    apply QuadraticAlgebra.ext <;>
    apply phaseToRaw.injective <;>
    apply QuadraticAlgebra.ext <;>
    simp [apInflationHolonomyInverseMatrix,
      apInflationHolonomyMatrix, Matrix.mul_apply,
      Fin.sum_univ_succ, AP.xi, pow_succ,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
    ring_nf

/-- Right inverse identity for AP inflation holonomy. -/
theorem apInflationHolonomyMatrix_mul_inverse :
    apInflationHolonomyMatrix * apInflationHolonomyInverseMatrix = 1 := by
  apply Matrix.ext
  intro row column
  fin_cases row <;> fin_cases column <;>
    apply QuadraticAlgebra.ext <;>
    apply phaseToRaw.injective <;>
    apply QuadraticAlgebra.ext <;>
    simp [apInflationHolonomyInverseMatrix,
      apInflationHolonomyMatrix, Matrix.mul_apply,
      Fin.sum_univ_succ, AP.xi, pow_succ,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
    ring_nf

/-- Inverse transport on one pair of AP periods. -/
def deflateAPHolonomy
    (holonomy : APHolonomyPair) : APHolonomyPair :=
  apInflationHolonomyInverseMatrix.mulVec holonomy

/-- AP deflation after inflation recovers the complete period pair. -/
@[simp]
theorem deflateAPHolonomy_inflateAPHolonomy
    (holonomy : APHolonomyPair) :
    deflateAPHolonomy
        (apInflationHolonomyMatrix.mulVec holonomy) = holonomy := by
  unfold deflateAPHolonomy
  rw [Matrix.mulVec_mulVec,
    apInflationHolonomyInverseMatrix_mul,
    Matrix.one_mulVec]

/-- AP inflation after deflation likewise recovers the complete period pair. -/
@[simp]
theorem inflateAPHolonomy_deflateAPHolonomy
    (holonomy : APHolonomyPair) :
    apInflationHolonomyMatrix.mulVec (deflateAPHolonomy holonomy) =
      holonomy := by
  unfold deflateAPHolonomy
  rw [Matrix.mulVec_mulVec,
    apInflationHolonomyMatrix_mul_inverse,
    Matrix.one_mulVec]

end

end NativeEulerAPReversibleRoleScaleTransfer
end AnalyticEEP
end HatHull
end EEPRH
