import EEPRH.EEPFiniteSpectrum
import EEPRH.HatCohomology
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# A Hermitian normal form for native Hat inflation

The integral substitution acting on the rank-four Hat `H¹` carrier satisfies
`S² - 3S + 1 = 0`.  This file gives an explicit unimodular change of basis
which conjugates that published substitution matrix to two copies of the
real-symmetric matrix

`[[1, 1], [1, 2]]`.

Thus the finite Hat inflation operator itself has a source-derived Hermitian
presentation.  This proves the finite self-adjoint part of the EEP spectral
program without selecting arbitrary eigenvalues.

It does not assert that the growing determinants of these finite scale
operators converge to `eepXi`; that analytic identification is separate.
-/

namespace EEPRH
namespace Hat

open Matrix
open NormedSpace

/-- The published integral Hat substitution in the deterministic `H¹` basis. -/
def hatSubstitutionMatrix :
    Matrix (Fin 4) (Fin 4) ℂ :=
  !![
    2, 1, -2, 0;
    -1, 3, 0, -2;
    -1, 1, 1, -1;
    -1, 0, 1, 0
  ]

/-- The explicit integral change from the published basis to a symmetric one. -/
def hatScaleBasis :
    Matrix (Fin 4) (Fin 4) ℂ :=
  !![
    1, 2, 0, 0;
    -1, -1, -2, -2;
    -1, -1, -1, -1;
    -1, -1, -1, 0
  ]

/-- Explicit inverse of `hatScaleBasis`. -/
def hatScaleBasisInv :
    Matrix (Fin 4) (Fin 4) ℂ :=
  !![
    -1, 2, -4, 0;
    1, -1, 2, 0;
    0, -1, 2, -1;
    0, 0, -1, 1
  ]

/-- Two identical symmetric Hat inflation blocks. -/
def hatSymmetricScale :
    Matrix (Fin 4) (Fin 4) ℂ :=
  !![
    1, 1, 0, 0;
    1, 2, 0, 0;
    0, 0, 1, 1;
    0, 0, 1, 2
  ]

theorem hatScaleBasis_mul_inverse :
    hatScaleBasis * hatScaleBasisInv = 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [hatScaleBasis, hatScaleBasisInv, Matrix.mul_apply,
      Fin.sum_univ_succ] <;>
    norm_num

theorem hatScaleBasis_inverse_mul :
    hatScaleBasisInv * hatScaleBasis = 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [hatScaleBasis, hatScaleBasisInv, Matrix.mul_apply,
      Fin.sum_univ_succ] <;>
    norm_num

/-- Exact intertwining of published Hat inflation with its symmetric form. -/
theorem hatSubstitution_intertwines_symmetric :
    hatSubstitutionMatrix * hatScaleBasis =
      hatScaleBasis * hatSymmetricScale := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [hatSubstitutionMatrix, hatScaleBasis, hatSymmetricScale,
      Matrix.mul_apply, Fin.sum_univ_succ] <;>
    norm_num

/-- The published substitution is explicitly similar to the symmetric form. -/
theorem hatSubstitution_similar_symmetric :
    hatScaleBasisInv * hatSubstitutionMatrix * hatScaleBasis =
      hatSymmetricScale := by
  calc
    hatScaleBasisInv * hatSubstitutionMatrix * hatScaleBasis =
        hatScaleBasisInv *
          (hatSubstitutionMatrix * hatScaleBasis) := by
      rw [Matrix.mul_assoc]
    _ = hatScaleBasisInv *
          (hatScaleBasis * hatSymmetricScale) := by
      rw [hatSubstitution_intertwines_symmetric]
    _ = (hatScaleBasisInv * hatScaleBasis) *
          hatSymmetricScale := by
      rw [Matrix.mul_assoc]
    _ = hatSymmetricScale := by
      rw [hatScaleBasis_inverse_mul, one_mul]

/-- Native Hat inflation has a Hermitian matrix in the explicit scale basis. -/
theorem hatSymmetricScale_isHermitian :
    hatSymmetricScale.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hatSymmetricScale, Matrix.conjTranspose_apply]

/-- The symmetric matrix still realizes the Hat polynomial. -/
theorem hatSymmetricScale_quadratic :
    hatSymmetricScale * hatSymmetricScale =
      3 • hatSymmetricScale - 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [hatSymmetricScale, Matrix.mul_apply,
      Fin.sum_univ_succ] <;>
    norm_num

/-- The finite spectral determinant of native Hat inflation. -/
noncomputable def hatScaleSpectralDet (s : ℂ) : ℂ :=
  finiteSpectralDet
    hatSymmetricScale
    hatSymmetricScale_isHermitian
    s

/-- Every zero of the native finite Hat scale determinant is critical. -/
theorem hatScaleSpectralDet_zero_re
    {s : ℂ}
    (hzero : hatScaleSpectralDet s = 0) :
    s.re = (1 / 2 : ℝ) :=
  finiteSpectralDet_zero_re
    hatSymmetricScale
    hatSymmetricScale_isHermitian
    hzero

/-!
## The intrinsic unitary scale flow

The substitution matrix itself is an expanding positive operator, not a
unitary matrix.  Its Hermitian normal form nevertheless defines the canonical
unitary phase flow `exp (-i t H)`.  This is the precise finite-dimensional
version of the "lossless Hat scale evolution" statement: it follows from the
source-derived Hat operator and does not assume anything about zeta zeros.
-/

/-- The skew-Hermitian generator associated with native Hat scale. -/
noncomputable def hatScalePhaseGenerator (t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (((-(t : ℂ)) * Complex.I) • hatSymmetricScale)

/-- The phase generator is skew-Hermitian. -/
theorem hatScalePhaseGenerator_skewHermitian (t : ℝ) :
    Matrix.conjTranspose (hatScalePhaseGenerator t) =
      -(hatScalePhaseGenerator t) := by
  rw [hatScalePhaseGenerator, Matrix.conjTranspose_smul]
  rw [hatSymmetricScale_isHermitian.eq]
  ext i j
  simp

/-- The canonical phase flow generated by native Hat scale. -/
noncomputable def hatUnitaryScaleFlow (t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  exp (hatScalePhaseGenerator t)

/--
The native Hat phase flow is exactly unitary at every real scale time.

This proves lossless finite scale transport.  It does not identify the Euler
state with a vector or determinant transported by this flow.
-/
theorem hatUnitaryScaleFlow_mem_unitaryGroup (t : ℝ) :
    hatUnitaryScaleFlow t ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  rw [hatUnitaryScaleFlow, ← Matrix.exp_conjTranspose,
    hatScalePhaseGenerator_skewHermitian]
  rw [Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))

end Hat
end EEPRH
