import EEPRH.HatHull.CAPSiblingGeometricContactClassification

/-!
# Exact productive branch closure from the physical envelope

This file strengthens the exact envelope-radius certificate and combines it
with the unconditional component-window graph-directed equation.  The goal
is to show symbolically that every branch selected through a productive
overlap point remains a geometric contact after one descent.
-/

namespace EEPRH
namespace HatHull
namespace CAPFrontierProductiveBranchClosureExact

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
open CAPFiniteContactAutomaton
open CAPWindowVolumeEquations
open CAPFWindowSynchronousContactFinite
open CAPFWindowCollisionCarryBounds
open CAPSiblingGeometricContactClassification
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

def fourthRadiusWitnessVertex : CAPOrientedBoundaryVertex :=
  ⟨(MetaTile.F, ⟨0, by decide⟩), ⟨7, by decide⟩⟩

theorem fourthRadiusWitnessOffsetCoefficient_eq :
    orientedBoundaryOffsetCoefficient fourthRadiusWitnessVertex =
      capMk (-1) 2 2 (-3) := by
  decide

theorem four_le_abs_fourth_imaginary_coordinate :
    4 ≤ |Real.sqrt 3 / 2 * (2 - 3 * etaReal)| := by
  have hsqrtSq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsqrtLower : (3 : ℝ) / 2 < Real.sqrt 3 := by
    nlinarith
  have hsqrtDivLower : (3 : ℝ) / 4 < Real.sqrt 3 / 2 := by
    linarith
  have hfactorPos : 0 < 3 * etaReal - 2 := by
    linarith [thirteen_fifths_lt_etaReal]
  have hfactorLower : (16 : ℝ) / 3 < 3 * etaReal - 2 := by
    linarith [thirteen_fifths_lt_etaReal]
  have hleft :
      (3 / 4 : ℝ) * (16 / 3 : ℝ) <
        (3 / 4 : ℝ) * (3 * etaReal - 2) :=
    mul_lt_mul_of_pos_left hfactorLower (by norm_num)
  have hright :
      (3 / 4 : ℝ) * (3 * etaReal - 2) <
        (Real.sqrt 3 / 2) * (3 * etaReal - 2) :=
    mul_lt_mul_of_pos_right hsqrtDivLower hfactorPos
  rw [show
    Real.sqrt 3 / 2 * (2 - 3 * etaReal) =
      -(Real.sqrt 3 / 2 * (3 * etaReal - 2)) by ring,
    abs_neg, abs_of_nonneg]
  · nlinarith
  · positivity

theorem four_le_norm_fourthRadiusWitnessOffset :
    4 ≤ ‖orientedBoundaryOffset fourthRadiusWitnessVertex‖ := by
  rw [orientedBoundaryOffset, fourthRadiusWitnessOffsetCoefficient_eq,
    capPhysicalProjection_apply, Prod.norm_def]
  refine le_trans ?_ (le_max_right _ _)
  have himag :
      physicalImagEmbedding (capMk (-1) 2 2 (-3)) =
        Real.sqrt 3 / 2 * (2 + (-3 : ℝ) * etaReal) := by
    have hcoordinates :=
      congrFun (capMinkowskiEmbedding_capMk (-1) 2 2 (-3)) 1
    simpa using hcoordinates
  rw [himag, Real.norm_eq_abs]
  rw [show
    Real.sqrt 3 / 2 * (2 + (-3 : ℝ) * etaReal) =
      Real.sqrt 3 / 2 * (2 - 3 * etaReal) by ring]
  exact four_le_abs_fourth_imaginary_coordinate

def strongRadiusWitnessSet : Finset CAPOrientedBoundaryVertex :=
  insert fourthRadiusWitnessVertex radiusWitnessSet

theorem eighteen_le_radiusWitnessSet_sum :
    18 ≤ ∑ vertex ∈ radiusWitnessSet,
      ‖orientedBoundaryOffset vertex‖ := by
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
  rw [show radiusWitnessSet =
    {radiusWitnessVertexFour, radiusWitnessVertex,
      radiusWitnessVertexSix} by rfl]
  rw [Finset.sum_insert hFourNotMem,
    Finset.sum_insert hMiddleNotMem, Finset.sum_singleton]
  nlinarith [six_le_norm_radiusWitnessOffsetFour,
    six_le_norm_radiusWitnessOffset,
    six_le_norm_radiusWitnessOffsetSix]

/-- Four distinct exact boundary vertices put the envelope radius above 22. -/
theorem twenty_two_le_capPolygonalEnvelopeRadius :
    22 ≤ capPolygonalEnvelopeRadius := by
  have hFourthNotMem :
      fourthRadiusWitnessVertex ∉ radiusWitnessSet := by
    decide
  have hstrong :
      22 ≤ ∑ vertex ∈ strongRadiusWitnessSet,
        ‖orientedBoundaryOffset vertex‖ := by
    rw [show strongRadiusWitnessSet =
      insert fourthRadiusWitnessVertex radiusWitnessSet by rfl]
    rw [Finset.sum_insert hFourthNotMem]
    nlinarith [four_le_norm_fourthRadiusWitnessOffset,
      eighteen_le_radiusWitnessSet_sum]
  exact hstrong.trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ strongRadiusWitnessSet) (by
        intro vertex _ _
        positivity))

/-! ## Physical productivity is invariant under every selected descent -/

theorem norm_parent_plus_edgeDifference_lt
    (state : CAPWindowContactState)
    (leftEdge : IncomingEdge state.left)
    (rightEdge : IncomingEdge state.right)
    (hcontact : GeometricContact state) :
    ‖capPhysicalProjection state.shift +
        capPhysicalProjection
          (edgeCoefficientTranslation rightEdge.1) -
        capPhysicalProjection
          (edgeCoefficientTranslation leftEdge.1)‖ <
      2 * capPolygonalEnvelopeRadius + 64 := by
  have hparent :=
    physical_shift_norm_le_two_radius_of_geometricContact state hcontact
  have hright :=
    norm_physical_edgeCoefficientTranslation_lt_32 rightEdge.1
  have hleft :=
    norm_physical_edgeCoefficientTranslation_lt_32 leftEdge.1
  have hadd := norm_add_le
    (capPhysicalProjection state.shift)
    (capPhysicalProjection (edgeCoefficientTranslation rightEdge.1))
  have hsub := norm_sub_le
    (capPhysicalProjection state.shift +
      capPhysicalProjection (edgeCoefficientTranslation rightEdge.1))
    (capPhysicalProjection (edgeCoefficientTranslation leftEdge.1))
  linarith

theorem descendContact_geometricContact
    (state : CAPWindowContactState)
    (leftEdge : IncomingEdge state.left)
    (rightEdge : IncomingEdge state.right)
    (hcontact : GeometricContact state) :
    GeometricContact (descendContact state leftEdge rightEdge) := by
  rw [geometricContact_iff_physical_shift_norm_le]
  change
    ‖capPhysicalProjection
      (descendShift state.shift leftEdge.1 rightEdge.1)‖ ≤
        2 * capPolygonalEnvelopeRadius
  rw [capPhysicalProjection_descendShift, norm_smul,
    Real.norm_eq_abs, abs_of_pos etaConjReal_pos]
  have hinside :=
    norm_parent_plus_edgeDifference_lt state leftEdge rightEdge hcontact
  apply le_of_lt
  calc
    etaConjReal *
        ‖capPhysicalProjection state.shift +
          capPhysicalProjection
            (edgeCoefficientTranslation rightEdge.1) -
          capPhysicalProjection
            (edgeCoefficientTranslation leftEdge.1)‖ ≤
      (2 / 5 : ℝ) *
        ‖capPhysicalProjection state.shift +
          capPhysicalProjection
            (edgeCoefficientTranslation rightEdge.1) -
          capPhysicalProjection
            (edgeCoefficientTranslation leftEdge.1)‖ :=
      mul_le_mul_of_nonneg_right etaConjReal_lt_two_fifths.le
        (norm_nonneg _)
    _ < (2 / 5 : ℝ) *
        (2 * capPolygonalEnvelopeRadius + 64) :=
      mul_lt_mul_of_pos_left hinside (by norm_num)
    _ ≤ 2 * capPolygonalEnvelopeRadius := by
      nlinarith [twenty_two_le_capPolygonalEnvelopeRadius]

/-! ## Exact productive branch closure -/

theorem exactProductiveBranchClosure :
    ProductiveBranchClosure := by
  intro state point hpoint
  have hbranches :
      point ∈
        ⋃ leftEdge : IncomingEdge state.1.left,
          ⋃ rightEdge : IncomingEdge state.1.right,
            ContactBranchLocus state.1 leftEdge rightEdge := by
    rw [← componentWindowOverlapLocus_graphDirected state.1]
    exact hpoint
  rw [mem_iUnion] at hbranches
  rcases hbranches with ⟨leftEdge, hbranches⟩
  rw [mem_iUnion] at hbranches
  rcases hbranches with ⟨rightEdge, hbranch⟩
  refine ⟨leftEdge, rightEdge, hbranch, ?_⟩
  exact descendContact_geometricContact state.1 leftEdge rightEdge state.2.2

end
end CAPFrontierProductiveBranchClosureExact
end HatHull
end EEPRH
