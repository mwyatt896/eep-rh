import EEPRH.HatHull.APComplex
import EEPRH.HatCohomology

/-!
# Exact bridge from the published AP basis to the EEP `H¹` basis

`HatCohomology.lean` uses the deterministic integral four-coordinate basis
computed from the refined Hat complex.  `APComplex.lean` uses the
Baake--Gähler--Sadun `μ` basis in the two sixth-root sectors.

This file records the exact change-of-basis matrix (over `Q(ξ)`), proves an
explicit two-sided inverse, and proves that the substitution square commutes.
It is the formal connection between the source cellular complex and the
four-coordinate substitution used by the EEP cup/Fold construction.
-/

namespace EEPRH
namespace HatHull
namespace APBridge

open scoped Matrix BigOperators QuadraticAlgebra
open AP

abbrev K := XiCoeff ℚ
abbrev H1K := Fin 4 → K

/-- Exact constructor `a+bξ`. -/
def qxi (a b : ℚ) : K :=
  ⟨a, b⟩

/-- Published substitution in the four-class `μ,conj(μ)` basis. -/
def publishedSubstitution : Matrix (Fin 4) (Fin 4) K :=
  !![
    2 + xi ^ 5, xi, 0, 0;
    2, xi, 0, 0;
    0, 0, 2 + xi, xi ^ 5;
    0, 0, 2, xi ^ 5
  ]

/-- Integral substitution in the deterministic EEP basis. -/
def deterministicSubstitution : Matrix (Fin 4) (Fin 4) K :=
  !![
    2, 1, -2, 0;
    -1, 3, 0, -2;
    -1, 1, 1, -1;
    -1, 0, 1, 0
  ]

/--
Exact deterministic-to-published basis change reconstructed from the
published cellular representatives.
-/
def basisChange : Matrix (Fin 4) (Fin 4) K :=
  !![
    qxi 0 (-1/6), qxi (-1/6) (1/6), qxi (1/6) (1/6), qxi (1/6) (-1/3);
    qxi 0 0, qxi 0 0, qxi (-1/3) (1/3), qxi (1/3) 0;
    qxi (-1/6) (1/6), qxi 0 (-1/6), qxi (1/3) (-1/6), qxi (-1/6) (1/3);
    qxi 0 0, qxi 0 0, qxi 0 (-1/3), qxi (1/3) 0
  ]

/-- Explicit inverse of `basisChange`. -/
def basisChangeInv : Matrix (Fin 4) (Fin 4) K :=
  !![
    qxi (-4) 2, qxi 0 (-3), qxi (-2) (-2), qxi (-3) 3;
    qxi (-2) (-2), qxi 3 (-3), qxi (-4) 2, qxi 0 3;
    qxi 0 0, qxi 1 (-2), qxi 0 0, qxi (-1) 2;
    qxi 0 0, qxi 2 (-1), qxi 0 0, qxi 1 1
  ]

theorem basisChange_mul_inverse :
    basisChange * basisChangeInv = 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    ext <;>
    simp [basisChange, basisChangeInv, qxi, Matrix.mul_apply,
      Fin.sum_univ_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;>
    norm_num

theorem inverse_mul_basisChange :
    basisChangeInv * basisChange = 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    ext <;>
    simp [basisChange, basisChangeInv, qxi, Matrix.mul_apply,
      Fin.sum_univ_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;>
    norm_num

/--
The exact substitution comparison square:

`B · S_deterministic = S_published · B`.
-/
theorem substitution_intertwines :
    basisChange * deterministicSubstitution =
      publishedSubstitution * basisChange := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    ext <;>
    simp [basisChange, deterministicSubstitution, publishedSubstitution,
      qxi, AP.xi, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
    norm_num <;>
    ring

/-- The deterministic matrix acts exactly as `Hat.subst`. -/
theorem deterministic_mulVec_eq_subst (x : H1K) :
    deterministicSubstitution *ᵥ x = Hat.subst x := by
  funext i
  fin_cases i <;>
    simp [deterministicSubstitution, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Hat.subst] <;>
    ring

end APBridge
end HatHull
end EEPRH
