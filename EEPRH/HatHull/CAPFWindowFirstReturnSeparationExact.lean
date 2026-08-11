import EEPRH.HatHull.CAPFWindowFirstReturn
import EEPRH.HatHull.CAPFWindowFirstReturnTopology
import EEPRH.HatHull.CAPWindowPrimitivity
import EEPRH.HatHull.CAPWindowFiniteCoefficientCoding

/-!
# Exact barycentric tests for `F⁰` first-return triangles

This file develops the coordinate test needed for the exact first-return
separation calculation.  In particular, it checks directly from the
authenticated source table that the depth-one `F⁰` loop and the apparent
depth-two `H⁰` route are separated.  This rules out a tempting numerical
counterexample and records the reusable barycentric mechanism for the
all-depth contact induction.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowFirstReturnSeparationExact

open Set
open MetaTile
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPFWindowTriangleVertices
open CAPFWindowTriangleUpperBound
open CAPFWindowFirstReturn
open CAPFWindowFirstReturnTopology
open CAPWindowFiniteCoefficientCoding
open CAPInternalHierarchyPhase
open CAPAncestryPhaseCocycle
open CAPSourceDisplacementTable
open CAPReturnFourierModule
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Concrete lower-coordinate calculations -/

/-- Every source-triangle barycentric coordinate is nonnegative. -/
theorem f0SourceAffineBasis_coord_nonneg_of_mem
    (point : CAPProjectionPlane)
    (membership :
      point ∈ convexHull ℝ f0SourceTriangle)
    (index : Fin 3) :
    0 ≤ f0SourceAffineBasis.coord index point := by
  have hrange :
      Set.range f0SourceAffineBasis =
        f0SourceTriangle := by
    change Set.range f0SourceVertexFamily =
      f0SourceTriangle
    exact f0SourceVertexFamily_range
  have rangeMembership :
      point ∈
        convexHull ℝ (Set.range f0SourceAffineBasis) := by
    rw [hrange]
    exact membership
  rw [f0SourceAffineBasis.convexHull_eq_nonneg_coord]
    at rangeMembership
  exact rangeMembership index

/-- Every source-triangle barycentric coordinate is at most one. -/
theorem f0SourceAffineBasis_coord_le_one_of_mem
    (point : CAPProjectionPlane)
    (membership :
      point ∈ convexHull ℝ f0SourceTriangle)
    (index : Fin 3) :
    f0SourceAffineBasis.coord index point ≤ 1 := by
  have hsum :=
    f0SourceAffineBasis.sum_coord_apply_eq_one point
  have hnonnegative :
      ∀ other : Fin 3,
        0 ≤ f0SourceAffineBasis.coord other point :=
    f0SourceAffineBasis_coord_nonneg_of_mem point membership
  have h₀ := hnonnegative 0
  have h₁ := hnonnegative 1
  have h₂ := hnonnegative 2
  simp only [Fin.sum_univ_succ] at hsum
  norm_num at hsum
  have hle0 :
      f0SourceAffineBasis.coord 0 point ≤ 1 := by
    linarith
  have hle1 :
      f0SourceAffineBasis.coord 1 point ≤ 1 := by
    linarith
  have hle2 :
      f0SourceAffineBasis.coord 2 point ≤ 1 := by
    linarith
  fin_cases index
  · exact hle0
  · exact hle1
  · simpa using hle2

/-! ## The literal depth-one/depth-two source-table pair -/

/-- Source slot three of `F⁰`, whose child is `H⁰`. -/
def f0ToH0Edge : CAPWindowEdge :=
  ⟨(F, 0), ⟨3, by decide⟩⟩

@[simp] theorem f0ToH0Edge_source :
    edgeSource f0ToH0Edge = (F, 0) :=
  rfl

@[simp] theorem f0ToH0Edge_target :
    edgeTarget f0ToH0Edge = (H, 0) := by
  decide

/-- The immediate `F⁰` self-return. -/
def depthOneF0LoopPassage :
    CAPF0FirstPassageWord 1 (F, 0) :=
  .finish f0LoopEdge
    f0LoopEdge_target f0LoopEdge_source

def depthOneF0LoopReturn : CAPF0FirstReturnWord :=
  ⟨1, depthOneF0LoopPassage⟩

/--
The depth-two route `H⁰ → F⁰`, followed backwards by `F⁰ → H⁰`.
-/
def f0ToH0FirstPassage :
    CAPF0FirstPassageWord 1 (H, 0) :=
  .finish f0ToH0Edge
    f0ToH0Edge_target f0ToH0Edge_source

def depthTwoH0Passage :
    CAPF0FirstPassageWord 2 (F, 0) :=
  .step (next := (H, 0)) h0ToF0Edge
    h0ToF0Edge_target h0ToF0Edge_source
    (by decide) f0ToH0FirstPassage

def depthTwoH0Return : CAPF0FirstReturnWord :=
  ⟨2, depthTwoH0Passage⟩

@[simp] theorem depthOneF0LoopReturn_coefficient :
    windowWordCoefficient
        (firstReturnFiniteWord depthOneF0LoopReturn) =
      capMk (-1) 2 2 (-7) := by
  decide

@[simp] theorem depthTwoH0Return_coefficient :
    windowWordCoefficient
        (firstReturnFiniteWord depthTwoH0Return) =
      capMk (-4) 8 8 (-22) := by
  decide

theorem depthOneF0LoopReturn_code :
    windowWordCode
        (firstReturnFiniteWord depthOneF0LoopReturn) =
      capInternalProjection (capMk (-1) 2 2 (-7)) := by
  rw [← capInternalProjection_windowWordCoefficient,
    depthOneF0LoopReturn_coefficient]

theorem depthTwoH0Return_code :
    windowWordCode
        (firstReturnFiniteWord depthTwoH0Return) =
      capInternalProjection (capMk (-4) 8 8 (-22)) := by
  rw [← capInternalProjection_windowWordCoefficient,
    depthTwoH0Return_coefficient]

theorem depthOneF0LoopReturn_ne_depthTwoH0Return :
    depthOneF0LoopReturn ≠ depthTwoH0Return := by
  intro equality
  have := congrArg Sigma.fst equality
  norm_num [depthOneF0LoopReturn,
    depthTwoH0Return] at this

/--
The loop triangle has first barycentric coordinate at most `η₋`.
-/
theorem coord_zero_le_eta_on_depthOneF0LoopReturn
    {point : CAPProjectionPlane}
    (membership :
      point ∈ firstReturnTriangle depthOneF0LoopReturn) :
    f0SourceAffineBasis.coord 0 point ≤ etaConjReal := by
  rcases membership with
    ⟨sourcePoint, sourceMembership, rfl⟩
  rw [f0SourceAffineBasis_coord_firstReturnAffine]
  have hsource :=
    f0SourceAffineBasis_coord_le_one_of_mem
      sourcePoint sourceMembership 0
  have hlower :
      firstReturnBarycentricLower
          0 depthOneF0LoopReturn = 0 := by
    rw [firstReturnBarycentricLower, div_eq_zero_iff]
    left
    rw [depthOneF0LoopReturn_code]
    simp [depthOneF0LoopReturn,
      f0BarycentricDirection,
      f0TriangleComponentSupportBound_F0_eq_vertexSupport,
      f0TriangleSupport,
      internalDet,
      f0LeftToRight_eq,
      f0LeftToTop_eq,
      rightVertex_eq,
      topVertex_eq,
      contractingCoordinate,
      etaConjLinear,
      capMk,
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency]
    have he2 :
        etaConjReal ^ 2 = 3 * etaConjReal - 1 := by
      nlinarith [etaConjReal_relation]
    have he3 :
        etaConjReal ^ 3 = 8 * etaConjReal - 3 := by
      calc
        etaConjReal ^ 3 =
            etaConjReal * etaConjReal ^ 2 := by ring
        _ = etaConjReal * (3 * etaConjReal - 1) := by
          rw [he2]
        _ = 8 * etaConjReal - 3 := by
          nlinarith [he2]
    ring_nf
    try rw [he3]
    ring_nf
    rw [he2]
    ring
  rw [hlower]
  norm_num [depthOneF0LoopReturn]
  nlinarith [etaConjReal_pos]

/--
The depth-two `H⁰` route has first barycentric coordinate at least
`1 - η₋`.
-/
theorem one_sub_eta_le_coord_zero_on_depthTwoH0Return
    {point : CAPProjectionPlane}
    (membership :
      point ∈ firstReturnTriangle depthTwoH0Return) :
    1 - etaConjReal ≤
      f0SourceAffineBasis.coord 0 point := by
  rcases membership with
    ⟨sourcePoint, sourceMembership, rfl⟩
  rw [f0SourceAffineBasis_coord_firstReturnAffine]
  have hsource :=
    f0SourceAffineBasis_coord_nonneg_of_mem
      sourcePoint sourceMembership 0
  have hlower :
      firstReturnBarycentricLower
          0 depthTwoH0Return = 1 - etaConjReal := by
    rw [firstReturnBarycentricLower,
      div_eq_iff f0VertexDeterminant_ne_zero]
    rw [depthTwoH0Return_code]
    simp [depthTwoH0Return,
      f0BarycentricDirection,
      f0TriangleComponentSupportBound_F0_eq_vertexSupport,
      f0TriangleSupport,
      internalDet,
      f0LeftToRight_eq,
      f0LeftToTop_eq,
      leftVertex_eq,
      rightVertex_eq,
      contractingCoordinate,
      etaConjLinear,
      capMk,
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency]
    rw [f0VertexDeterminant_eq]
    have he2 :
        etaConjReal ^ 2 = 3 * etaConjReal - 1 := by
      nlinarith [etaConjReal_relation]
    have he3 :
        etaConjReal ^ 3 = 8 * etaConjReal - 3 := by
      calc
        etaConjReal ^ 3 =
            etaConjReal * etaConjReal ^ 2 := by ring
        _ = etaConjReal * (3 * etaConjReal - 1) := by
          rw [he2]
        _ = 8 * etaConjReal - 3 := by
          nlinarith [he2]
    have he4 :
        etaConjReal ^ 4 = 21 * etaConjReal - 8 := by
      calc
        etaConjReal ^ 4 =
            etaConjReal * etaConjReal ^ 3 := by ring
        _ = etaConjReal * (8 * etaConjReal - 3) := by
          rw [he3]
        _ = 21 * etaConjReal - 8 := by
          nlinarith [he2]
    ring_nf
    try rw [he4]
    ring_nf
    try rw [he3]
    ring_nf
    rw [he2]
    ring
  rw [hlower]
  norm_num [depthTwoH0Return]
  positivity

/-- The contracting Hat root is strictly below one half. -/
theorem etaConjReal_lt_one_half :
    etaConjReal < (1 : ℝ) / 2 := by
  nlinarith [etaConjReal_relation,
    etaConjReal_pos, etaConjReal_lt_one]

/-! ## Exact audit of the apparent depth-three overlap -/

/-- The first incoming edge of the apparent depth-three overlap. -/
def depthThreeEdgeOne : CAPWindowEdge :=
  ⟨(F, 1), ⟨0, by decide⟩⟩

/-- The middle incoming edge of the apparent depth-three overlap. -/
def depthThreeEdgeTwo : CAPWindowEdge :=
  ⟨(H, 5), ⟨7, by decide⟩⟩

/-- The terminal incoming edge of the apparent depth-three overlap. -/
def depthThreeEdgeThree : CAPWindowEdge :=
  ⟨(F, 0), ⟨1, by decide⟩⟩

def depthThreeTail :
    CAPF0FirstPassageWord 1 (H, 5) :=
  .finish depthThreeEdgeThree (by decide) (by rfl)

def depthThreeMiddle :
    CAPF0FirstPassageWord 2 (F, 1) :=
  .step (next := (H, 5)) depthThreeEdgeTwo
    (by decide) (by rfl) (by decide) depthThreeTail

def depthThreePassage :
    CAPF0FirstPassageWord 3 (F, 0) :=
  .step (next := (F, 1)) depthThreeEdgeOne
    (by decide) (by rfl) (by decide) depthThreeMiddle

def depthThreeReturn : CAPF0FirstReturnWord :=
  ⟨3, depthThreePassage⟩

@[simp] theorem depthThreeReturn_coefficient :
    windowWordCoefficient
        (firstReturnFiniteWord depthThreeReturn) =
      capMk (-3) 6 12 (-33) := by
  decide

theorem depthThreeReturn_code :
    windowWordCode
        (firstReturnFiniteWord depthThreeReturn) =
      capInternalProjection (capMk (-3) 6 12 (-33)) := by
  rw [← capInternalProjection_windowWordCoefficient,
    depthThreeReturn_coefficient]

/-- Exact powers of the contracting root used by the finite audit. -/
theorem etaConjReal_pow_three :
    etaConjReal ^ 3 = 8 * etaConjReal - 3 := by
  have he2 :
      etaConjReal ^ 2 = 3 * etaConjReal - 1 := by
    nlinarith [etaConjReal_relation]
  calc
    etaConjReal ^ 3 =
        etaConjReal * etaConjReal ^ 2 := by ring
    _ = etaConjReal * (3 * etaConjReal - 1) := by rw [he2]
    _ = 8 * etaConjReal - 3 := by nlinarith [he2]

theorem etaConjReal_pow_four :
    etaConjReal ^ 4 = 21 * etaConjReal - 8 := by
  calc
    etaConjReal ^ 4 =
        etaConjReal * etaConjReal ^ 3 := by ring
    _ = etaConjReal * (8 * etaConjReal - 3) := by
      rw [etaConjReal_pow_three]
    _ = 21 * etaConjReal - 8 := by
      nlinarith [etaConjReal_relation]

theorem etaConjReal_pow_five :
    etaConjReal ^ 5 = 55 * etaConjReal - 21 := by
  calc
    etaConjReal ^ 5 =
        etaConjReal * etaConjReal ^ 4 := by ring
    _ = etaConjReal * (21 * etaConjReal - 8) := by
      rw [etaConjReal_pow_four]
    _ = 55 * etaConjReal - 21 := by
      nlinarith [etaConjReal_relation]

/--
The exact lower barycentric vector of the immediate `F⁰` loop.
-/
theorem firstReturnBarycentricLower_depthOneF0LoopReturn
    (index : Fin 3) :
    firstReturnBarycentricLower index depthOneF0LoopReturn =
      ![0, 0, 1 - etaConjReal] index := by
  have hzero :
      firstReturnBarycentricLower
          0 depthOneF0LoopReturn = 0 := by
    rw [firstReturnBarycentricLower, div_eq_zero_iff]
    left
    rw [depthOneF0LoopReturn_code]
    simp [depthOneF0LoopReturn,
      f0BarycentricDirection,
      f0TriangleComponentSupportBound_F0_eq_vertexSupport,
      f0TriangleSupport,
      internalDet,
      f0LeftToRight_eq,
      f0LeftToTop_eq,
      leftVertex_eq,
      rightVertex_eq,
      topVertex_eq,
      contractingCoordinate,
      etaConjLinear,
      capMk,
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency]
    ring_nf
    rw [etaConjReal_pow_three]
    ring_nf
    have he2 :
        etaConjReal ^ 2 =
          3 * etaConjReal - 1 := by
      nlinarith [etaConjReal_relation]
    rw [he2]
    ring
  have hone :
      firstReturnBarycentricLower
          1 depthOneF0LoopReturn = 0 := by
    rw [firstReturnBarycentricLower, div_eq_zero_iff]
    left
    rw [depthOneF0LoopReturn_code]
    simp [depthOneF0LoopReturn,
      f0BarycentricDirection,
      f0TriangleComponentSupportBound_F0_eq_vertexSupport,
      f0TriangleSupport,
      internalDet,
      f0LeftToRight_eq,
      f0LeftToTop_eq,
      leftVertex_eq,
      rightVertex_eq,
      topVertex_eq,
      contractingCoordinate,
      etaConjLinear,
      capMk,
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency]
    ring_nf
    rw [etaConjReal_pow_three]
    ring_nf
    have he2 :
        etaConjReal ^ 2 =
          3 * etaConjReal - 1 := by
      nlinarith [etaConjReal_relation]
    rw [he2]
    ring
  have htwo :
      firstReturnBarycentricLower
          2 depthOneF0LoopReturn =
        1 - etaConjReal := by
    have hsum :=
      sum_firstReturnBarycentricLower
        depthOneF0LoopReturn
    simp only [Fin.sum_univ_succ] at hsum
    have hdepth :
        depthOneF0LoopReturn.1 = 1 := rfl
    rw [hdepth, pow_one] at hsum
    norm_num at hsum
    rw [hzero, hone] at hsum
    norm_num at hsum
    exact hsum
  fin_cases index
  · exact hzero
  · exact hone
  · exact htwo

/--
The exact lower barycentric vector of the depth-three word.  This is derived
from the literal integral word coefficient, not from floating-point geometry.
-/
theorem firstReturnBarycentricLower_depthThreeReturn
    (index : Fin 3) :
    firstReturnBarycentricLower index depthThreeReturn =
      ![3 - 7 * etaConjReal,
        -1 + 3 * etaConjReal,
        2 - 4 * etaConjReal] index := by
  fin_cases index <;>
    rw [firstReturnBarycentricLower,
      div_eq_iff f0VertexDeterminant_ne_zero,
      depthThreeReturn_code]
  all_goals
    simp [depthThreeReturn,
      f0BarycentricDirection,
      f0TriangleComponentSupportBound_F0_eq_vertexSupport,
      f0TriangleSupport,
      internalDet,
      f0LeftToRight_eq,
      f0LeftToTop_eq,
      leftVertex_eq,
      rightVertex_eq,
      topVertex_eq,
      contractingCoordinate,
      etaConjLinear,
      capMk,
      capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency]
  all_goals
    rw [f0VertexDeterminant_eq]
    ring_nf
    try rw [etaConjReal_pow_five]
    ring_nf
    try rw [etaConjReal_pow_four]
    ring_nf
    try rw [etaConjReal_pow_three]
    ring_nf
  case «0» =>
    linear_combination
      120 * Real.sqrt 3 * etaConjReal_relation
  case «1» =>
    linear_combination
      (-75 / 2 : ℝ) * Real.sqrt 3 *
        etaConjReal_relation
  case «2» =>
    linear_combination
      (-6 : ℝ) * Real.sqrt 3 *
        etaConjReal_relation

/-- Every point of a return triangle lies above its lower coordinates. -/
theorem firstReturnBarycentricLower_le_coord_of_mem
    (word : CAPF0FirstReturnWord)
    {point : CAPProjectionPlane}
    (membership : point ∈ firstReturnTriangle word)
    (index : Fin 3) :
    firstReturnBarycentricLower index word ≤
      f0SourceAffineBasis.coord index point := by
  rcases membership with
    ⟨sourcePoint, sourceMembership, rfl⟩
  rw [f0SourceAffineBasis_coord_firstReturnAffine]
  have hsource :=
    f0SourceAffineBasis_coord_nonneg_of_mem
      sourcePoint sourceMembership index
  have hscale :
      0 ≤ etaConjReal ^ word.1 :=
    pow_nonneg etaConjReal_pos.le _
  nlinarith [mul_nonneg hscale hsource]

/-- A slightly sharper rational upper bound needed by the contact audit. -/
theorem etaConjReal_lt_two_fifths :
    etaConjReal < (2 : ℝ) / 5 := by
  nlinarith [etaConjReal_relation,
    etaConjReal_pos, etaConjReal_lt_one]

/--
The apparent depth-one/depth-three overlap is impossible.  The exact lower
coordinates already sum to more than one once the stronger third coordinate
from the depth-one loop is imposed.
-/
theorem depthOne_depthThree_closedTriangles_disjoint :
    Disjoint
      (firstReturnTriangle depthOneF0LoopReturn)
      (firstReturnTriangle depthThreeReturn) := by
  rw [Set.disjoint_left]
  intro point hOne hThree
  have hThreeZero :=
    firstReturnBarycentricLower_le_coord_of_mem
      depthThreeReturn hThree 0
  have hThreeOne :=
    firstReturnBarycentricLower_le_coord_of_mem
      depthThreeReturn hThree 1
  have hOneTwo :=
    firstReturnBarycentricLower_le_coord_of_mem
      depthOneF0LoopReturn hOne 2
  rw [firstReturnBarycentricLower_depthThreeReturn] at hThreeZero hThreeOne
  norm_num at hThreeZero hThreeOne
  have hOneLowerTwo :
      firstReturnBarycentricLower
          2 depthOneF0LoopReturn =
        1 - etaConjReal := by
    exact firstReturnBarycentricLower_depthOneF0LoopReturn 2
  rw [hOneLowerTwo] at hOneTwo
  have hcoordSum :=
    f0SourceAffineBasis.sum_coord_apply_eq_one point
  rw [Fin.sum_univ_succ] at hcoordSum
  norm_num at hcoordSum
  nlinarith [etaConjReal_lt_two_fifths]

theorem depthOne_depthThree_interiors_disjoint :
    Disjoint
      (interior
        (firstReturnTriangle depthOneF0LoopReturn))
      (interior
        (firstReturnTriangle depthThreeReturn)) :=
  depthOne_depthThree_closedTriangles_disjoint.mono
    interior_subset interior_subset

/--
The literal source-table depth-one/depth-two pair has disjoint closed
triangles, hence certainly disjoint interiors.  The numerical quantity
`≈ 0.110606528` seen on a side normal is a separating gap, not overlap.
-/
theorem depthOne_depthTwo_closedTriangles_disjoint :
    Disjoint
      (firstReturnTriangle depthOneF0LoopReturn)
      (firstReturnTriangle depthTwoH0Return) := by
  rw [Set.disjoint_left]
  intro point hleft hright
  have leftBound :=
    coord_zero_le_eta_on_depthOneF0LoopReturn hleft
  have rightBound :=
    one_sub_eta_le_coord_zero_on_depthTwoH0Return hright
  linarith [etaConjReal_lt_one_half]

theorem depthOne_depthTwo_interiors_disjoint :
    Disjoint
      (interior
        (firstReturnTriangle depthOneF0LoopReturn))
      (interior
        (firstReturnTriangle depthTwoH0Return)) :=
  depthOne_depthTwo_closedTriangles_disjoint.mono
    interior_subset interior_subset

end
end CAPFWindowFirstReturnSeparationExact
end HatHull
end EEPRH
