import EEPRH.HatHull.CAPMinkowskiDeterminant
import EEPRH.HatHull.CAPPolygonalSupportBoundary

/-!
# The exact algebraic CAP density ledger

The model-set conclusion in the published CAP argument compares two
densities:

* lattice density times total internal-window area; and
* normalized control-point density obtained from metatile frequencies and
  polygonal metatile areas.

This file packages the exact algebra common to that comparison.  It proves
that both printed expressions reduce to

`(2 / 5) * √3 * φ²`.

This is deliberately not yet a point-set density theorem.  In particular,
it does not prove existence of natural densities, identify the compact IFS
attractor with the published regular hexagon, or identify a completed CAP
control set with a regular model set.
-/

namespace EEPRH
namespace HatHull
namespace CAPDensityAlgebra

open MetaTile
open AnalyticEEP
open CAPReturnFourierModule
open CAPControlPointSource
open CAPPolygonalSupportBoundary
open CAPMinkowskiDeterminant

noncomputable section

/-! ## Expanding real evaluation of exact Hat coefficients -/

/--
The expanding real evaluation of a rational Hat coefficient.

It sends the exact coordinate `a+bη` to `a+bη₊`, where `η₊=etaReal`.
This is a ring homomorphism because `η₊²-3η₊+1=0`.
-/
def capRationalHatExpandingEvaluation :
    Hat.Coeff ℚ →+* ℝ where
  toFun value :=
    (value.re : ℝ) + (value.im : ℝ) * etaReal
  map_zero' := by
    simp
  map_one' := by
    change
      (((1 : ℚ) : ℝ) +
          ((0 : ℚ) : ℝ) * etaReal) =
        1
    norm_num
  map_add' left right := by
    simp
    ring
  map_mul' left right := by
    rcases left with ⟨a, b⟩
    rcases right with ⟨c, d⟩
    change
      (((Hat.mk a b : Hat.Coeff ℚ) *
          Hat.mk c d).re : ℝ) +
            (((Hat.mk a b : Hat.Coeff ℚ) *
              Hat.mk c d).im : ℝ) * etaReal =
        ((a : ℝ) + (b : ℝ) * etaReal) *
          ((c : ℝ) + (d : ℝ) * etaReal)
    rw [Hat.mk_mul_mk]
    simp only [Hat.mk_re, Hat.mk_im, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
    linear_combination
      -(b : ℝ) * (d : ℝ) * etaReal_relation

@[simp] theorem capRationalHatExpandingEvaluation_mk
    (a b : ℚ) :
    capRationalHatExpandingEvaluation (Hat.mk a b) =
      (a : ℝ) + (b : ℝ) * etaReal :=
  rfl

@[simp] theorem capRationalHatExpandingEvaluation_eta :
    capRationalHatExpandingEvaluation
        (Hat.eta : Hat.Coeff ℚ) =
      etaReal := by
  simp [capRationalHatExpandingEvaluation, Hat.eta]

/--
The expanding real evaluation of an integral Hat coefficient.

This is obtained by coefficientwise inclusion `ℤ → ℚ`, followed by the
rational expanding evaluation above.
-/
def capIntegralHatExpandingEvaluation :
    Hat.Coeff ℤ →+* ℝ :=
  capRationalHatExpandingEvaluation.comp
    (Hat.coeffMap (Int.castRingHom ℚ))

@[simp] theorem capIntegralHatExpandingEvaluation_mk
    (a b : ℤ) :
    capIntegralHatExpandingEvaluation (Hat.mk a b) =
      (a : ℝ) + (b : ℝ) * etaReal := by
  change
    (((a : ℚ) : ℝ) +
        ((b : ℚ) : ℝ) * etaReal) =
      (a : ℝ) + (b : ℝ) * etaReal
  norm_num

@[simp] theorem capIntegralHatExpandingEvaluation_eta :
    capIntegralHatExpandingEvaluation
        (Hat.eta : Hat.Coeff ℤ) =
      etaReal := by
  simp [capIntegralHatExpandingEvaluation]

/-- The positive real golden coordinate `φ=η₊-1`. -/
def capPhiReal : ℝ :=
  etaReal - 1

theorem capPhiReal_relation :
    capPhiReal ^ 2 = capPhiReal + 1 := by
  rw [capPhiReal]
  nlinarith [etaReal_relation]

theorem capPhiReal_pos :
    0 < capPhiReal := by
  rw [capPhiReal, etaReal]
  have hsqrtFiveSq :
      (Real.sqrt 5) ^ 2 = 5 :=
    Real.sq_sqrt (by norm_num)
  have hsqrtFiveNonneg :
      0 ≤ Real.sqrt 5 :=
    Real.sqrt_nonneg 5
  have hsqrtFive : 1 < Real.sqrt 5 := by
    nlinarith
  nlinarith

/--
Published normalized metatile frequencies, obtained by expanding-real
evaluation of the exact source-authenticated frequency vector.
-/
def capMetatileFrequencyReal :
    MetaTile → ℝ :=
  fun tile =>
    capRationalHatExpandingEvaluation
      (capMetatileFrequency tile)

/--
Published polygon-area coordinates, obtained by expanding-real evaluation
of the exact shoelace-authenticated integral area coordinate.
-/
def capPolygonAreaCoordinateReal :
    MetaTile → ℝ :=
  fun tile =>
    capIntegralHatExpandingEvaluation
      (capPolygonAreaCoordinate tile)

/--
Cross-authentication of every real frequency with the exact rational Hat
coefficient in `CAPControlPointSource`.
-/
theorem capMetatileFrequencyReal_eq_source
    (tile : MetaTile) :
    capMetatileFrequencyReal tile =
      capRationalHatExpandingEvaluation
        (capMetatileFrequency tile) :=
  rfl

/--
Exhaustive evaluation of the four source-authenticated frequency
coordinates.
-/
theorem capMetatileFrequencyReal_values
    (tile : MetaTile) :
    capMetatileFrequencyReal tile =
      match tile with
      | H => 1 / 3
      | T => 5 / 3 - capPhiReal
      | P => 2 * capPhiReal - 3
      | F => 2 - capPhiReal := by
  cases tile <;>
    simp [capMetatileFrequencyReal,
      capMetatileFrequency, frequencyPhi,
      capPhiReal, map_ofNat]

/--
Cross-authentication of every real polygon-area coordinate with the exact
integral shoelace coordinate in `CAPPolygonalSupportBoundary`.
-/
theorem capPolygonAreaCoordinateReal_eq_source
    (tile : MetaTile) :
    capPolygonAreaCoordinateReal tile =
      capIntegralHatExpandingEvaluation
        (capPolygonAreaCoordinate tile) :=
  rfl

/--
Exhaustive evaluation of the four shoelace-authenticated polygon-area
coordinates.
-/
theorem capPolygonAreaCoordinateReal_values
    (tile : MetaTile) :
    capPolygonAreaCoordinateReal tile =
      match tile with
      | H => 15 + 27 * capPhiReal
      | T => 9 + 9 * capPhiReal
      | P => 14 + 22 * capPhiReal
      | F => 15 + 23 * capPhiReal := by
  cases tile <;>
    simp [capPolygonAreaCoordinateReal,
      capPolygonAreaCoordinate,
      capPhiReal] <;>
    ring

@[simp] theorem capMetatileFrequencyReal_H :
    capMetatileFrequencyReal H = 1 / 3 := by
  simpa using capMetatileFrequencyReal_values H

@[simp] theorem capMetatileFrequencyReal_T :
    capMetatileFrequencyReal T =
      5 / 3 - capPhiReal := by
  simpa using capMetatileFrequencyReal_values T

@[simp] theorem capMetatileFrequencyReal_P :
    capMetatileFrequencyReal P =
      2 * capPhiReal - 3 := by
  simpa using capMetatileFrequencyReal_values P

@[simp] theorem capMetatileFrequencyReal_F :
    capMetatileFrequencyReal F =
      2 - capPhiReal := by
  simpa using capMetatileFrequencyReal_values F

@[simp] theorem capPolygonAreaCoordinateReal_H :
    capPolygonAreaCoordinateReal H =
      15 + 27 * capPhiReal := by
  simpa using capPolygonAreaCoordinateReal_values H

@[simp] theorem capPolygonAreaCoordinateReal_T :
    capPolygonAreaCoordinateReal T =
      9 + 9 * capPhiReal := by
  simpa using capPolygonAreaCoordinateReal_values T

@[simp] theorem capPolygonAreaCoordinateReal_P :
    capPolygonAreaCoordinateReal P =
      14 + 22 * capPhiReal := by
  simpa using capPolygonAreaCoordinateReal_values P

@[simp] theorem capPolygonAreaCoordinateReal_F :
    capPolygonAreaCoordinateReal F =
      15 + 23 * capPhiReal := by
  simpa using capPolygonAreaCoordinateReal_values F

/-- Frequency-weighted mean area of one unnormalized polygonal CAP tile. -/
def capMeanPolygonArea : ℝ :=
  (Real.sqrt 3 / 4) *
    (capMetatileFrequencyReal H *
        capPolygonAreaCoordinateReal H +
      capMetatileFrequencyReal T *
        capPolygonAreaCoordinateReal T +
      capMetatileFrequencyReal P *
        capPolygonAreaCoordinateReal P +
      capMetatileFrequencyReal F *
        capPolygonAreaCoordinateReal F)

/-- The weighted area coordinate collapses to `20φ²`. -/
theorem capWeightedPolygonAreaCoordinate :
    capMetatileFrequencyReal H *
          capPolygonAreaCoordinateReal H +
        capMetatileFrequencyReal T *
          capPolygonAreaCoordinateReal T +
        capMetatileFrequencyReal P *
          capPolygonAreaCoordinateReal P +
        capMetatileFrequencyReal F *
          capPolygonAreaCoordinateReal F =
      20 * capPhiReal ^ 2 := by
  rw [capMetatileFrequencyReal_H,
    capMetatileFrequencyReal_T,
    capMetatileFrequencyReal_P,
    capMetatileFrequencyReal_F,
    capPolygonAreaCoordinateReal_H,
    capPolygonAreaCoordinateReal_T,
    capPolygonAreaCoordinateReal_P,
    capPolygonAreaCoordinateReal_F]
  nlinarith [capPhiReal_relation]

theorem capMeanPolygonArea_eq :
    capMeanPolygonArea =
      5 * Real.sqrt 3 * capPhiReal ^ 2 := by
  rw [capMeanPolygonArea,
    capWeightedPolygonAreaCoordinate]
  ring

/--
Squared direct-space normalization factor
`|3φ+2-ξ|² = 6(2+3φ)`.
-/
def capControlPointAreaNormalization : ℝ :=
  6 * (2 + 3 * capPhiReal)

/-- The normalization factor is also `6φ⁴`. -/
theorem capControlPointAreaNormalization_eq :
    capControlPointAreaNormalization =
      6 * capPhiReal ^ 4 := by
  rw [capControlPointAreaNormalization]
  nlinarith [capPhiReal_relation]

/--
The direct-space normalization is exactly the squared Euclidean norm of the
source-authenticated return generator `t₀=3φ+2-ξ` under the repository's
physical CAP realization.
-/
theorem capControlPointAreaNormalization_eq_physical_t0_normSq :
    capControlPointAreaNormalization =
      Complex.normSq
        (physicalCAPCoeff t0) := by
  rw [Complex.normSq_apply, t0_coordinates]
  simp [physicalCAPCoeff, physicalHatCoeff,
    physicalXi, capMk,
    capControlPointAreaNormalization,
    capPhiReal]
  have hsqrtThreeSq :
      (Real.sqrt 3) ^ 2 = 3 := by
    norm_num
  nlinarith [etaReal_relation]

/-- Algebraic control-point density after the published normalization. -/
def capControlPointDensityExpression : ℝ :=
  capControlPointAreaNormalization /
    capMeanPolygonArea

theorem capMeanPolygonArea_ne_zero :
    capMeanPolygonArea ≠ 0 := by
  rw [capMeanPolygonArea_eq]
  have hsqrtThree : Real.sqrt 3 ≠ 0 := by
    positivity
  have hphi : capPhiReal ≠ 0 :=
    ne_of_gt capPhiReal_pos
  positivity

/-- The source-side density expression has the published closed form. -/
theorem capControlPointDensityExpression_eq :
    capControlPointDensityExpression =
      (2 / 5) * Real.sqrt 3 *
        capPhiReal ^ 2 := by
  rw [capControlPointDensityExpression,
    capControlPointAreaNormalization_eq,
    capMeanPolygonArea_eq]
  have hsqrtThreeSq :
      (Real.sqrt 3) ^ 2 = 3 := by
    norm_num
  have hsqrtThree :
      Real.sqrt 3 ≠ 0 := by
    positivity
  have hphi :
      capPhiReal ≠ 0 :=
    ne_of_gt capPhiReal_pos
  field_simp
  nlinarith [hsqrtThreeSq]

/-- Published total regular-hexagon window area. -/
def capTotalWindowAreaExpression : ℝ :=
  (3 / 2) * capPhiReal ^ 2 *
    Real.sqrt 3

/--
Lattice density, defined as the reciprocal of the exact determinant of the
published Minkowski basis.
-/
def capMinkowskiLatticeDensityExpression : ℝ :=
  (publishedMinkowskiBasisMatrix.det)⁻¹

/--
The determinant theorem `det=15/4` gives the published lattice density
`4/15`.
-/
theorem capMinkowskiLatticeDensityExpression_eq :
    capMinkowskiLatticeDensityExpression =
      4 / 15 := by
  rw [capMinkowskiLatticeDensityExpression,
    publishedMinkowskiBasisMatrix_det]
  norm_num

/-- Density times the exact oriented covolume is one. -/
theorem capMinkowskiLatticeDensity_mul_det :
    capMinkowskiLatticeDensityExpression *
        publishedMinkowskiBasisMatrix.det =
      1 := by
  rw [capMinkowskiLatticeDensityExpression_eq,
    publishedMinkowskiBasisMatrix_det]
  norm_num

/-- Algebraic model-set density: lattice density times window area. -/
def capModelSetDensityExpression : ℝ :=
  capMinkowskiLatticeDensityExpression *
    capTotalWindowAreaExpression

/-- The model-set-side expression has the same published closed form. -/
theorem capModelSetDensityExpression_eq :
    capModelSetDensityExpression =
      (2 / 5) * Real.sqrt 3 *
        capPhiReal ^ 2 := by
  rw [capModelSetDensityExpression,
    capMinkowskiLatticeDensityExpression_eq,
    capTotalWindowAreaExpression]
  ring

/-- Exact algebraic equality of the two CAP density ledgers. -/
theorem capDensityExpressions_agree :
    capControlPointDensityExpression =
      capModelSetDensityExpression := by
  rw [capControlPointDensityExpression_eq,
    capModelSetDensityExpression_eq]

end

end CAPDensityAlgebra
end HatHull
end EEPRH
