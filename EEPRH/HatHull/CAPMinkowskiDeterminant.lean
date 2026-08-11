import EEPRH.HatHull.CAPMinkowskiTorus
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Determinant of the published CAP Minkowski basis

The published CAP basis

`(φ,1,φξ,ξ)`

has four real Minkowski images.  This file places those images in the
columns of a `4 × 4` real matrix and computes its determinant exactly.
The result is `15/4`, so the published columns span the full real
Minkowski ambient space.

This is an algebraic full-rank result.  It does not by itself assert
discreteness, cocompactness, or identify the algebraic quotient with the
maximal equicontinuous factor of a completed Hat hull.
-/

namespace EEPRH
namespace HatHull
namespace CAPMinkowskiDeterminant

open scoped Matrix
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule
open CAPReturnFourierModule
open CAPMinkowskiTorus

noncomputable section

/--
The real matrix whose columns are the Minkowski images of the published
integral basis `(φ,1,φξ,ξ)`.
-/
def publishedMinkowskiBasisMatrix :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![
    etaReal - 1, 1,
      (etaReal - 1) / 2, 1 / 2;
    0, 0,
      (Real.sqrt 3 / 2) * (etaReal - 1),
      Real.sqrt 3 / 2;
    etaConjReal - 1, 1,
      (etaConjReal - 1) / 2, 1 / 2;
    0, 0,
      -(Real.sqrt 3 / 2) * (etaConjReal - 1),
      -(Real.sqrt 3 / 2)
  ]

/-- Standard integral coordinate vector in the published basis. -/
def publishedIntegralBasisVector
    (column : Fin 4) : CAPPublishedCoordinates :=
  Pi.single column 1

/--
Each matrix column is exactly the Minkowski image of the corresponding
published integral basis element.
-/
theorem publishedMinkowskiBasisMatrix_column
    (column : Fin 4) :
    (fun row => publishedMinkowskiBasisMatrix row column) =
      publishedMinkowskiMap
        (publishedIntegralBasisVector column) := by
  ext row
  fin_cases column <;>
    fin_cases row <;>
    simp [publishedMinkowskiBasisMatrix,
      publishedIntegralBasisVector,
      publishedMinkowskiMap, publishedCAPCoeff,
      capMinkowskiEmbedding,
      physicalRealEmbedding, physicalImagEmbedding,
      internalRealEmbedding, internalImagEmbedding,
      capRealFrequency, capXiFrequency,
      expandingCoordinate, contractingCoordinate,
      capMk] <;> ring

/--
Exact oriented covolume of the published CAP Minkowski basis in the column
order `(φ,1,φξ,ξ)`.
-/
theorem publishedMinkowskiBasisMatrix_det :
    publishedMinkowskiBasisMatrix.det = 15 / 4 := by
  have hsqrtThreeSq :
      (Real.sqrt 3) ^ 2 = 3 := by
    norm_num
  have hsqrtFiveSq :
      (Real.sqrt 5) ^ 2 = 5 := by
    norm_num
  unfold publishedMinkowskiBasisMatrix
  rw [etaReal, etaConjReal]
  simp [Matrix.det_succ_row_zero,
    Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.succAbove]
  ring_nf
  rw [hsqrtThreeSq, hsqrtFiveSq]
  norm_num

/-- The absolute determinant, hence the unoriented covolume, is `15/4`. -/
theorem abs_publishedMinkowskiBasisMatrix_det :
    |publishedMinkowskiBasisMatrix.det| = 15 / 4 := by
  rw [publishedMinkowskiBasisMatrix_det]
  norm_num

/-- The published real Minkowski basis is nonsingular. -/
theorem publishedMinkowskiBasisMatrix_det_ne_zero :
    publishedMinkowskiBasisMatrix.det ≠ 0 := by
  rw [publishedMinkowskiBasisMatrix_det]
  norm_num

/--
The published basis matrix determines a real-linear automorphism of the
four-dimensional Minkowski ambient space.
-/
def publishedMinkowskiLinearEquiv :
    CAPMinkowskiSpace ≃ₗ[ℝ] CAPMinkowskiSpace :=
  publishedMinkowskiBasisMatrix.toLinearEquiv
    (Pi.basisFun ℝ (Fin 4))
    (isUnit_iff_ne_zero.mpr
      publishedMinkowskiBasisMatrix_det_ne_zero)

/-- The columns of the published matrix span all of real Minkowski space. -/
theorem publishedMinkowskiBasisMatrix_span_eq_top :
    Submodule.span ℝ
        (Set.range publishedMinkowskiBasisMatrix.col) =
      (⊤ : Submodule ℝ CAPMinkowskiSpace) := by
  rw [← publishedMinkowskiBasisMatrix.range_toLin']
  exact LinearMap.range_eq_top.mpr
    publishedMinkowskiLinearEquiv.surjective

/--
Equivalently, the real span of the four actual published Minkowski images
is the whole ambient `ℝ⁴`.
-/
theorem publishedMinkowskiImages_span_eq_top :
    Submodule.span ℝ
        (Set.range
          (fun column : Fin 4 =>
            publishedMinkowskiMap
              (publishedIntegralBasisVector column))) =
      (⊤ : Submodule ℝ CAPMinkowskiSpace) := by
  have hcolumns :
      publishedMinkowskiBasisMatrix.col =
        (fun column : Fin 4 =>
          publishedMinkowskiMap
            (publishedIntegralBasisVector column)) := by
    funext column
    exact publishedMinkowskiBasisMatrix_column column
  rw [← hcolumns]
  exact publishedMinkowskiBasisMatrix_span_eq_top

end

end CAPMinkowskiDeterminant
end HatHull
end EEPRH
