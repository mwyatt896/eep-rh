import EEPRH.HatHull.CAPFWindowFirstReturnPacking

/-!
# Sharp geometric meaning of first-return barycentric packing

The existing first-return packing theorem proves that

`1 ≤ ∑ i, max (lowerᵤ i) (lowerᵥ i)`

is sufficient for two parallel source-triangle cylinders to have disjoint
interiors.  This file proves the converse.

Each first-return cylinder is a positive homothetic copy of the same affine
simplex.  In source barycentric coordinates its interior is therefore exactly
the region strictly above the three lower-coordinate barriers.  If the sum of
the coordinatewise maxima is below one, distributing the remaining mass
equally among the three coordinates constructs an explicit point in both
interiors.

Consequently the all-depth barycentric packing proposition is *equivalent* to
the genuine first-return triangle interior-separation proposition.  The
remaining contact calculation therefore loses no geometric information.
-/

namespace EEPRH.HatHull.CAPFWindowFirstReturnPackingSharp

open Set
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPFWindowTriangleVertices
open CAPFWindowTriangleUpperBound
open CAPFWindowTriangleReturnCover
open CAPFWindowFirstReturn
open CAPFWindowFirstReturnTopology
open CAPFWindowFirstReturnTriangleFixedPoint
open CAPFWindowFirstReturnPacking
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/--
Exact interior-membership criterion for one first-return source triangle:
all three source barycentric coordinates are strictly above the lower vector
of the return word.
-/
theorem mem_interior_firstReturnTriangle_iff
    (word : CAPF0FirstReturnWord)
    (point : CAPProjectionPlane) :
    point ∈ interior (firstReturnTriangle word) ↔
      ∀ index : Fin 3,
        firstReturnBarycentricLower index word <
          f0SourceAffineBasis.coord index point := by
  constructor
  · intro membership index
    exact
      firstReturnBarycentricLower_lt_coord_of_mem_interior
        word membership index
  · intro coordinateLower
    let scale : ℝ := etaConjReal ^ word.1
    have scalePositive : 0 < scale :=
      pow_pos etaConjReal_pos word.1
    let weight : Fin 3 → ℝ :=
      fun index =>
        (f0SourceAffineBasis.coord index point -
            firstReturnBarycentricLower index word) /
          scale
    have weightPositive :
        ∀ index : Fin 3, 0 < weight index := by
      intro index
      exact div_pos (sub_pos.mpr (coordinateLower index))
        scalePositive
    have weightSum :
        ∑ index : Fin 3, weight index = 1 := by
      dsimp [weight, scale]
      rw [← Finset.sum_div, Finset.sum_sub_distrib,
        f0SourceAffineBasis.sum_coord_apply_eq_one,
        sum_firstReturnBarycentricLower]
      rw [show
        1 - (1 - etaConjReal ^ word.1) =
          etaConjReal ^ word.1 by ring]
      exact div_self (ne_of_gt scalePositive)
    let sourcePoint : CAPProjectionPlane :=
      Finset.univ.affineCombination ℝ
        f0SourceAffineBasis weight
    have sourceInterior :
        sourcePoint ∈
          interior (convexHull ℝ f0SourceTriangle) := by
      have rangeIdentity :
          Set.range f0SourceAffineBasis =
            f0SourceTriangle := by
        change
          Set.range f0SourceVertexFamily =
            f0SourceTriangle
        exact f0SourceVertexFamily_range
      rw [← rangeIdentity,
        f0SourceAffineBasis.interior_convexHull]
      intro index
      rw [
        f0SourceAffineBasis.coord_apply_combination_of_mem
          (Finset.mem_univ index) weightSum]
      exact weightPositive index
    have affineIdentity :
        firstReturnAffine word sourcePoint = point := by
      apply f0SourceAffineBasis.ext_elem
      intro index
      rw [
        f0SourceAffineBasis_coord_firstReturnAffine
          index word sourcePoint]
      have sourceCoordinate :
          f0SourceAffineBasis.coord index sourcePoint =
            weight index := by
        exact
          f0SourceAffineBasis.coord_apply_combination_of_mem
            (Finset.mem_univ index) weightSum
      rw [sourceCoordinate]
      have scaledWeight :
          scale * weight index =
            f0SourceAffineBasis.coord index point -
              firstReturnBarycentricLower index word := by
        dsimp [weight]
        rw [mul_comm,
          div_mul_cancel₀ _ (ne_of_gt scalePositive)]
      rw [show etaConjReal ^ word.1 = scale from rfl,
        scaledWeight]
      ring
    rw [interior_firstReturnTriangle]
    exact ⟨sourcePoint, sourceInterior, affineIdentity⟩

/--
If the sharp max-barrier sum is below one, the two return-triangle interiors
meet.  The common point is the affine combination whose coordinates are the
maximal lower barriers plus one third of the unused mass.
-/
theorem not_disjoint_firstReturnTriangle_interiors_of_sum_max_lt_one
    (left right : CAPF0FirstReturnWord)
    (hsum :
      (∑ index : Fin 3,
        max
          (firstReturnBarycentricLower index left)
          (firstReturnBarycentricLower index right)) < 1) :
    ¬ Disjoint
        (interior (firstReturnTriangle left))
        (interior (firstReturnTriangle right)) := by
  let barrier : Fin 3 → ℝ :=
    fun index =>
      max
        (firstReturnBarycentricLower index left)
        (firstReturnBarycentricLower index right)
  let slack : ℝ :=
    (1 - ∑ index : Fin 3, barrier index) / 3
  have slackPositive : 0 < slack := by
    dsimp [slack, barrier]
    positivity
  let weight : Fin 3 → ℝ :=
    fun index => barrier index + slack
  have weightSum :
      ∑ index : Fin 3, weight index = 1 := by
    dsimp [weight, slack]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  let point : CAPProjectionPlane :=
    Finset.univ.affineCombination ℝ
      f0SourceAffineBasis weight
  have pointCoordinate :
      ∀ index : Fin 3,
        f0SourceAffineBasis.coord index point =
          weight index := by
    intro index
    exact
      f0SourceAffineBasis.coord_apply_combination_of_mem
        (Finset.mem_univ index) weightSum
  have pointInLeft :
      point ∈ interior (firstReturnTriangle left) := by
    rw [mem_interior_firstReturnTriangle_iff]
    intro index
    rw [pointCoordinate]
    dsimp [weight, barrier]
    exact
      lt_of_le_of_lt
        (le_max_left _ _)
        (lt_add_of_pos_right _ slackPositive)
  have pointInRight :
      point ∈ interior (firstReturnTriangle right) := by
    rw [mem_interior_firstReturnTriangle_iff]
    intro index
    rw [pointCoordinate]
    dsimp [weight, barrier]
    exact
      lt_of_le_of_lt
        (le_max_right _ _)
        (lt_add_of_pos_right _ slackPositive)
  rw [Set.not_disjoint_iff]
  exact ⟨point, pointInLeft, pointInRight⟩

/-- The max-barrier inequality is exactly equivalent to disjoint interiors. -/
theorem firstReturnTriangle_interiors_disjoint_iff_sum_max_lower
    (left right : CAPF0FirstReturnWord) :
    Disjoint
        (interior (firstReturnTriangle left))
        (interior (firstReturnTriangle right)) ↔
      1 ≤
        ∑ index : Fin 3,
          max
            (firstReturnBarycentricLower index left)
            (firstReturnBarycentricLower index right) := by
  constructor
  · intro disjoint
    by_contra hnot
    have hlt :
        (∑ index : Fin 3,
          max
            (firstReturnBarycentricLower index left)
            (firstReturnBarycentricLower index right)) < 1 :=
      lt_of_not_ge hnot
    exact
      (not_disjoint_firstReturnTriangle_interiors_of_sum_max_lt_one
        left right hlt) disjoint
  · exact
      firstReturnTriangle_interiors_disjoint_of_sum_max_lower
        left right

/--
The algebraic all-depth packing proposition and the geometric first-return
interior-separation proposition are equivalent.
-/
theorem firstReturnBarycentricPacking_iff_interiorSeparation :
    FirstReturnBarycentricPacking ↔
      FirstReturnInteriorSeparation := by
  constructor
  · exact firstReturnInteriorSeparation_of_barycentricPacking
  · intro separation left right distinct
    exact
      (firstReturnTriangle_interiors_disjoint_iff_sum_max_lower
        left right).mp
        (separation left right distinct)

end

end EEPRH.HatHull.CAPFWindowFirstReturnPackingSharp
