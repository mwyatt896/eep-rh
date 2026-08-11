import EEPRH.HatHull.CAPWindowVolumeEquations
import EEPRH.HatHull.CAPFWindowSynchronousContactFinite
import EEPRH.HatHull.CAPFWindowCollisionCarryBounds

/-!
# Exact reduction of the sibling geometric-contact classification

The volume argument asks that every nonempty intersection of two distinct
incoming sibling pieces descend to `GeometricContact`.  In the current
geometric-contact interface every typed support is the same closed ball, so
the geometric conclusion has an exact metric characterization: the two
centres are at distance at most twice the authenticated polygonal-envelope
radius.

This file proves both directions symbolically and isolates the remaining
one-level source-table check as a finite predicate on pairs of incoming CAP
occurrences.  No internal-window approximation and no all-depth search is
involved in that remaining predicate.
-/

namespace EEPRH
namespace HatHull
namespace CAPSiblingGeometricContactClassification

open scoped BigOperators
open Set
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPMinkowskiTorus
open CAPControlPointSource
open CAPDisplacementDerivation
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPGeometricContactBound
open CAPWindowVolumeEquations
open CAPFWindowSynchronousContactFinite
open CAPFWindowCollisionCarryBounds
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Closed-ball contact is exactly a centre-distance inequality -/

/--
Two equal closed balls in a real normed vector space meet whenever their
centres are at distance at most twice the common nonnegative radius.  The
midpoint is an explicit witness.
-/
theorem closedBall_inter_closedBall_nonempty_of_dist_le_two_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (left right : E) (radius : ℝ)
    (_hradius : 0 ≤ radius)
    (hcentres : dist left right ≤ 2 * radius) :
    (Metric.closedBall left radius ∩
      Metric.closedBall right radius).Nonempty := by
  let midpoint : E := (2 : ℝ)⁻¹ • (left + right)
  refine ⟨midpoint, ?_, ?_⟩
  · rw [Metric.mem_closedBall]
    have hhalf : ‖(2 : ℝ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
    calc
      dist midpoint left = (2 : ℝ)⁻¹ * dist left right := by
        rw [dist_eq_norm, show midpoint - left =
          (2 : ℝ)⁻¹ • (right - left) by
            simp [midpoint]
            module]
        rw [norm_smul, hhalf, dist_eq_norm]
        rw [norm_sub_rev]
      _ ≤ (2 : ℝ)⁻¹ * (2 * radius) := by
        gcongr
      _ = radius := by ring
  · rw [Metric.mem_closedBall]
    have hhalf : ‖(2 : ℝ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
    calc
      dist midpoint right = (2 : ℝ)⁻¹ * dist left right := by
        rw [dist_eq_norm, show midpoint - right =
          (2 : ℝ)⁻¹ • (left - right) by
            simp [midpoint]
            module]
        rw [norm_smul, hhalf, dist_eq_norm]
      _ ≤ (2 : ℝ)⁻¹ * (2 * radius) := by
        gcongr
      _ = radius := by ring

/-- The safe CAP support-envelope relation is exactly its physical norm bound. -/
theorem geometricContact_iff_physical_shift_norm_le
    (state : CAPWindowContactState) :
    GeometricContact state ↔
      ‖capPhysicalProjection state.shift‖ ≤
        2 * capPolygonalEnvelopeRadius := by
  constructor
  · exact physical_shift_norm_le_two_radius_of_geometricContact state
  · intro hbound
    change
      (Metric.closedBall
          (capPhysicalProjection state.shift)
          capPolygonalEnvelopeRadius ∩
        Metric.closedBall
          (capPhysicalProjection (0 : CAPCoeff))
          capPolygonalEnvelopeRadius).Nonempty
    rw [map_zero]
    apply closedBall_inter_closedBall_nonempty_of_dist_le_two_mul
      _ _ _ capPolygonalEnvelopeRadius_nonnegative
    simpa [dist_zero_right] using hbound

/-! ## The exact finite remaining predicate -/

/--
The source-table condition sufficient for sibling classification.  It asks
only for the physical norm of the one-step descended zero shift.  All
quantifiers range over the finite 24-colour/132-oriented-occurrence ledger.
-/
def AllSiblingDescendedPhysicalBounds : Prop :=
  ∀ (target : CAPWindowClass)
    (leftEdge rightEdge : IncomingEdge target),
    leftEdge ≠ rightEdge →
      ‖capPhysicalProjection
          (descendShift 0 leftEdge.1 rightEdge.1)‖ ≤
        2 * capPolygonalEnvelopeRadius

/-- The finite physical source-table predicate closes the semantic premise. -/
theorem nonemptyDistinctSiblingClassification_of_physicalBounds
    (hbound : AllSiblingDescendedPhysicalBounds) :
    NonemptyDistinctSiblingClassification := by
  intro target leftEdge rightEdge hne _hnonempty
  rw [geometricContact_iff_physical_shift_norm_le]
  exact hbound target leftEdge rightEdge hne

/--
Expanded physical-coordinate form of the remaining finite comparison.  This
is useful for a future exact table certificate: no window point or infinite
address occurs in the expression.
-/
theorem siblingDescendedPhysicalBound_iff
    {target : CAPWindowClass}
    (leftEdge rightEdge : IncomingEdge target) :
    ‖capPhysicalProjection
        (descendShift 0 leftEdge.1 rightEdge.1)‖ ≤
          2 * capPolygonalEnvelopeRadius ↔
      ‖etaConjReal •
          (capPhysicalProjection
              (edgeCoefficientTranslation rightEdge.1) -
            capPhysicalProjection
              (edgeCoefficientTranslation leftEdge.1))‖ ≤
        2 * capPolygonalEnvelopeRadius := by
  rw [capPhysicalProjection_descendShift]
  simp

/-! ## A symbolic coarse lower bound for the safe radius -/

/-- One explicit far boundary vertex of the reference `F⁰` metatile. -/
def radiusWitnessVertex : CAPOrientedBoundaryVertex :=
  ⟨(MetaTile.F, ⟨0, by decide⟩), ⟨5, by decide⟩⟩

def radiusWitnessVertexFour : CAPOrientedBoundaryVertex :=
  ⟨(MetaTile.F, ⟨0, by decide⟩), ⟨4, by decide⟩⟩

def radiusWitnessVertexSix : CAPOrientedBoundaryVertex :=
  ⟨(MetaTile.F, ⟨0, by decide⟩), ⟨6, by decide⟩⟩

/-- Exact integral coordinate of the selected source boundary offset. -/
theorem radiusWitnessOffsetCoefficient_eq :
    orientedBoundaryOffsetCoefficient radiusWitnessVertex =
      capMk 1 1 1 (-4) := by
  decide

theorem radiusWitnessOffsetCoefficientFour_eq :
    orientedBoundaryOffsetCoefficient radiusWitnessVertexFour =
      capMk 0 1 2 (-4) := by
  decide

theorem radiusWitnessOffsetCoefficientSix_eq :
    orientedBoundaryOffsetCoefficient radiusWitnessVertexSix =
      capMk 0 2 2 (-4) := by
  decide

/-- Explicit real physical coordinates of any integral CAP coefficient. -/
theorem capPhysicalProjection_capMk_eq
    (a b c d : ℤ) :
    capPhysicalProjection (capMk a b c d) =
      ((a : ℝ) + (b : ℝ) * etaReal +
          (1 / 2 : ℝ) * ((c : ℝ) + (d : ℝ) * etaReal),
        Real.sqrt 3 / 2 *
          ((c : ℝ) + (d : ℝ) * etaReal)) := by
  apply Prod.ext
  · simpa using congrFun (capMinkowskiEmbedding_capMk a b c d) 0
  · simpa using congrFun (capMinkowskiEmbedding_capMk a b c d) 1

theorem thirteen_fifths_lt_etaReal :
    (13 : ℝ) / 5 < etaReal := by
  have hsqrtSq : (Real.sqrt 5) ^ 2 = (5 : ℝ) := by norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  rw [etaReal]
  nlinarith

theorem six_le_abs_large_imaginary_coordinate :
    6 ≤ |Real.sqrt 3 / 2 * (1 - 4 * etaReal)| := by
  have hsqrtSq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsqrtLower : (3 : ℝ) / 2 < Real.sqrt 3 := by
    nlinarith
  have hsqrtDivLower : (3 : ℝ) / 4 < Real.sqrt 3 / 2 := by
    linarith
  have hfactorPos : 0 < 4 * etaReal - 1 := by
    linarith [thirteen_fifths_lt_etaReal]
  have hfactorLower : (9 : ℝ) < 4 * etaReal - 1 := by
    linarith [thirteen_fifths_lt_etaReal]
  have hleft :
      (3 / 4 : ℝ) * 9 < (3 / 4 : ℝ) * (4 * etaReal - 1) :=
    mul_lt_mul_of_pos_left hfactorLower (by norm_num)
  have hright :
      (3 / 4 : ℝ) * (4 * etaReal - 1) <
        (Real.sqrt 3 / 2) * (4 * etaReal - 1) :=
    mul_lt_mul_of_pos_right hsqrtDivLower hfactorPos
  rw [show
    Real.sqrt 3 / 2 * (1 - 4 * etaReal) =
      -(Real.sqrt 3 / 2 * (4 * etaReal - 1)) by ring,
    abs_neg, abs_of_nonneg]
  · nlinarith
  · positivity

theorem six_le_abs_second_large_imaginary_coordinate :
    6 ≤ |Real.sqrt 3 / 2 * (2 - 4 * etaReal)| := by
  have hsqrtSq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsqrtLower : (3 : ℝ) / 2 < Real.sqrt 3 := by
    nlinarith
  have hfactorPos : 0 < 2 * etaReal - 1 := by
    linarith [thirteen_fifths_lt_etaReal]
  have hfactorLower : (4 : ℝ) < 2 * etaReal - 1 := by
    linarith [thirteen_fifths_lt_etaReal]
  have hleft :
      (3 / 2 : ℝ) * 4 < (3 / 2 : ℝ) * (2 * etaReal - 1) :=
    mul_lt_mul_of_pos_left hfactorLower (by norm_num)
  have hright :
      (3 / 2 : ℝ) * (2 * etaReal - 1) <
        Real.sqrt 3 * (2 * etaReal - 1) :=
    mul_lt_mul_of_pos_right hsqrtLower hfactorPos
  rw [show
    Real.sqrt 3 / 2 * (2 - 4 * etaReal) =
      -(Real.sqrt 3 * (2 * etaReal - 1)) by ring,
    abs_neg, abs_of_nonneg]
  · nlinarith
  · positivity

/-- The selected offset alone puts the safe envelope radius above six. -/
theorem six_le_norm_radiusWitnessOffset :
    6 ≤ ‖orientedBoundaryOffset radiusWitnessVertex‖ := by
  rw [orientedBoundaryOffset, radiusWitnessOffsetCoefficient_eq,
    capPhysicalProjection_apply, Prod.norm_def]
  refine le_trans ?_ (le_max_right _ _)
  have himag :
      physicalImagEmbedding (capMk 1 1 1 (-4)) =
        Real.sqrt 3 / 2 * (1 + (-4 : ℝ) * etaReal) := by
    have hcoordinates :=
      congrFun (capMinkowskiEmbedding_capMk 1 1 1 (-4)) 1
    simpa using hcoordinates
  rw [himag, Real.norm_eq_abs]
  rw [show
    Real.sqrt 3 / 2 * (1 + (-4 : ℝ) * etaReal) =
      Real.sqrt 3 / 2 * (1 - 4 * etaReal) by ring]
  exact six_le_abs_large_imaginary_coordinate

theorem six_le_norm_radiusWitnessOffsetFour :
    6 ≤ ‖orientedBoundaryOffset radiusWitnessVertexFour‖ := by
  rw [orientedBoundaryOffset, radiusWitnessOffsetCoefficientFour_eq,
    capPhysicalProjection_apply, Prod.norm_def]
  refine le_trans ?_ (le_max_right _ _)
  have himag :
      physicalImagEmbedding (capMk 0 1 2 (-4)) =
        Real.sqrt 3 / 2 * (2 + (-4 : ℝ) * etaReal) := by
    have hcoordinates :=
      congrFun (capMinkowskiEmbedding_capMk 0 1 2 (-4)) 1
    simpa using hcoordinates
  rw [himag, Real.norm_eq_abs]
  rw [show
    Real.sqrt 3 / 2 * (2 + (-4 : ℝ) * etaReal) =
      Real.sqrt 3 / 2 * (2 - 4 * etaReal) by ring]
  exact six_le_abs_second_large_imaginary_coordinate

theorem six_le_norm_radiusWitnessOffsetSix :
    6 ≤ ‖orientedBoundaryOffset radiusWitnessVertexSix‖ := by
  rw [orientedBoundaryOffset, radiusWitnessOffsetCoefficientSix_eq,
    capPhysicalProjection_apply, Prod.norm_def]
  refine le_trans ?_ (le_max_right _ _)
  have himag :
      physicalImagEmbedding (capMk 0 2 2 (-4)) =
        Real.sqrt 3 / 2 * (2 + (-4 : ℝ) * etaReal) := by
    have hcoordinates :=
      congrFun (capMinkowskiEmbedding_capMk 0 2 2 (-4)) 1
    simpa using hcoordinates
  rw [himag, Real.norm_eq_abs]
  rw [show
    Real.sqrt 3 / 2 * (2 + (-4 : ℝ) * etaReal) =
      Real.sqrt 3 / 2 * (2 - 4 * etaReal) by ring]
  exact six_le_abs_second_large_imaginary_coordinate

/-- The full authenticated sum is at least the selected offset. -/
theorem six_le_capPolygonalEnvelopeRadius :
    6 ≤ capPolygonalEnvelopeRadius :=
  six_le_norm_radiusWitnessOffset.trans
    (norm_orientedBoundaryOffset_le_radius radiusWitnessVertex)

/-- Three distinct exact boundary witnesses certify a radius of at least 18. -/
def radiusWitnessSet : Finset CAPOrientedBoundaryVertex :=
  {radiusWitnessVertexFour, radiusWitnessVertex, radiusWitnessVertexSix}

theorem eighteen_le_capPolygonalEnvelopeRadius :
    18 ≤ capPolygonalEnvelopeRadius := by
  have hFourNotMem :
      radiusWitnessVertexFour ∉
        ({radiusWitnessVertex, radiusWitnessVertexSix} :
          Finset CAPOrientedBoundaryVertex) := by
    decide
  have hMiddleNotMem :
      radiusWitnessVertex ∉
        ({radiusWitnessVertexSix} :
          Finset CAPOrientedBoundaryVertex) := by
    decide
  have hwitness :
      18 ≤ ∑ vertex ∈ radiusWitnessSet,
        ‖orientedBoundaryOffset vertex‖ := by
    rw [show radiusWitnessSet =
      {radiusWitnessVertexFour, radiusWitnessVertex,
        radiusWitnessVertexSix} by rfl]
    rw [Finset.sum_insert hFourNotMem,
      Finset.sum_insert hMiddleNotMem, Finset.sum_singleton]
    nlinarith [six_le_norm_radiusWitnessOffsetFour,
      six_le_norm_radiusWitnessOffset,
      six_le_norm_radiusWitnessOffsetSix]
  exact hwitness.trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ radiusWitnessSet) (by
        intro vertex _ _
        positivity))

/-! ## Coarse symbolic upper bound for one sibling descent -/

theorem sqrt_three_div_two_lt_one :
    Real.sqrt 3 / 2 < (1 : ℝ) := by
  have hsqrtSq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

/-- Every authenticated source edge lies in the open physical ball of radius 32. -/
theorem norm_physical_edgeCoefficientTranslation_lt_32
    (edge : CAPWindowEdge) :
    ‖capPhysicalProjection (edgeCoefficientTranslation edge)‖ < 32 := by
  rw [capPhysicalProjection_apply, Prod.norm_def, max_lt_iff]
  constructor
  · rw [Real.norm_eq_abs]
    change
      |expandingCoordinate
          (capRealFrequency (edgeCoefficientTranslation edge)) +
        (1 / 2 : ℝ) *
          expandingCoordinate
            (capXiFrequency (edgeCoefficientTranslation edge))| < 32
    have hreal := abs_expandingCoordinate_edge_real_lt edge
    have hxi := abs_expandingCoordinate_edge_xi_lt edge
    calc
      |expandingCoordinate
          (capRealFrequency (edgeCoefficientTranslation edge)) +
        (1 / 2 : ℝ) *
          expandingCoordinate
            (capXiFrequency (edgeCoefficientTranslation edge))| ≤
          |expandingCoordinate
            (capRealFrequency (edgeCoefficientTranslation edge))| +
          |(1 / 2 : ℝ) *
            expandingCoordinate
              (capXiFrequency (edgeCoefficientTranslation edge))| :=
        abs_add_le _ _
      _ =
          |expandingCoordinate
            (capRealFrequency (edgeCoefficientTranslation edge))| +
          (1 / 2 : ℝ) *
            |expandingCoordinate
              (capXiFrequency (edgeCoefficientTranslation edge))| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ < 21 + (1 / 2 : ℝ) * 21 := by
        gcongr
      _ < 32 := by norm_num
  · rw [Real.norm_eq_abs]
    change
      |Real.sqrt 3 / 2 *
        expandingCoordinate
          (capXiFrequency (edgeCoefficientTranslation edge))| < 32
    have hxi := abs_expandingCoordinate_edge_xi_lt edge
    have hscaleNonneg : 0 ≤ Real.sqrt 3 / 2 := by positivity
    calc
      |Real.sqrt 3 / 2 *
        expandingCoordinate
          (capXiFrequency (edgeCoefficientTranslation edge))| =
          (Real.sqrt 3 / 2) *
            |expandingCoordinate
              (capXiFrequency (edgeCoefficientTranslation edge))| := by
        rw [abs_mul, abs_of_nonneg hscaleNonneg]
      _ ≤ (1 : ℝ) *
          |expandingCoordinate
            (capXiFrequency (edgeCoefficientTranslation edge))| :=
        mul_le_mul_of_nonneg_right sqrt_three_div_two_lt_one.le
          (abs_nonneg _)
      _ < (1 : ℝ) * 21 := by
        exact mul_lt_mul_of_pos_left hxi (by norm_num)
      _ < 32 := by norm_num

/-- A zero shift descended through any sibling pair has physical norm below 26. -/
theorem norm_physical_descendShift_zero_lt_26
    (leftEdge rightEdge : CAPWindowEdge) :
    ‖capPhysicalProjection (descendShift 0 leftEdge rightEdge)‖ < 26 := by
  rw [capPhysicalProjection_descendShift]
  simp only [map_zero, zero_add]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos etaConjReal_pos]
  have htriangle := norm_sub_le
    (capPhysicalProjection (edgeCoefficientTranslation rightEdge))
    (capPhysicalProjection (edgeCoefficientTranslation leftEdge))
  have hright := norm_physical_edgeCoefficientTranslation_lt_32 rightEdge
  have hleft := norm_physical_edgeCoefficientTranslation_lt_32 leftEdge
  have hdiff :
      ‖capPhysicalProjection (edgeCoefficientTranslation rightEdge) -
        capPhysicalProjection (edgeCoefficientTranslation leftEdge)‖ < 64 :=
    by linarith
  calc
    etaConjReal *
        ‖capPhysicalProjection (edgeCoefficientTranslation rightEdge) -
          capPhysicalProjection (edgeCoefficientTranslation leftEdge)‖ ≤
        (2 / 5 : ℝ) *
          ‖capPhysicalProjection (edgeCoefficientTranslation rightEdge) -
            capPhysicalProjection (edgeCoefficientTranslation leftEdge)‖ :=
      mul_le_mul_of_nonneg_right etaConjReal_lt_two_fifths.le
        (norm_nonneg _)
    _ < (2 / 5 : ℝ) * 64 :=
      mul_lt_mul_of_pos_left hdiff (by norm_num)
    _ < 26 := by norm_num

/-- The complete one-level sibling bound, discharged without pair enumeration. -/
theorem exactAllSiblingDescendedPhysicalBounds :
    AllSiblingDescendedPhysicalBounds := by
  intro target leftEdge rightEdge _hne
  have hshift :=
    norm_physical_descendShift_zero_lt_26 leftEdge.1 rightEdge.1
  nlinarith [eighteen_le_capPolygonalEnvelopeRadius]

/-- Exact nonempty-distinct sibling classification for the CAP source table. -/
theorem exactNonemptyDistinctSiblingClassification :
    NonemptyDistinctSiblingClassification :=
  nonemptyDistinctSiblingClassification_of_physicalBounds
    exactAllSiblingDescendedPhysicalBounds

end
end CAPSiblingGeometricContactClassification
end HatHull
end EEPRH
