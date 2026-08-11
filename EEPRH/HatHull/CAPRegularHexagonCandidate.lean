import EEPRH.HatHull.CAPTotalInternalWindow
import EEPRH.HatHull.CAPDensityAlgebra
import EEPRH.HatHull.CAPAncestryPhaseCocycle
import Mathlib.Analysis.Convex.Topology

/-!
# The published regular-hexagon candidate in the CAP internal plane

This file defines, independently of the graph-directed attractor, the centered
regular hexagon of Euclidean edge length `φ` in the actual CAP internal/star
coordinate plane `ℝ × ℝ`.  Its orientation is chosen so that the existing
clockwise sixty-degree star rotation permutes its vertices and preserves its
six defining half-planes.

The point-set geometry established here includes:

* an exact six-half-plane description;
* the six explicit vertices and their Euclidean squared edge lengths;
* nonemptiness, closedness, compactness, convexity, and nonempty interior;
* invariance under the CAP sixty-degree internal/star rotation; and
* agreement of its declared regular-polygon area formula with the exact
  algebraic expression `capTotalWindowAreaExpression`.

This does **not** identify the candidate with `capTotalInternalWindow`.  That
identification remains a separate IFS theorem and is recorded below only as a
proposition to be proved.
-/

namespace EEPRH
namespace HatHull
namespace CAPRegularHexagonCandidate

open Set
open CAPCutAndProjectDensity
open CAPAncestryPhaseCocycle
open CAPDensityAlgebra
open CAPTotalInternalWindow

noncomputable section

/-! ## Exact half-plane and vertex descriptions -/

/-- The vertical apothem of the flat-topped edge-`φ` regular hexagon. -/
def capHexagonApothem : ℝ :=
  Real.sqrt 3 * capPhiReal / 2

/-- The common diagonal half-plane bound. -/
def capHexagonDiagonalBound : ℝ :=
  Real.sqrt 3 * capPhiReal

/--
The centered regular-hexagon candidate in the CAP internal coordinate plane.

The three symmetric strips are written as six linear half-planes.  This
form, rather than a picture or an ambient-metric ball, is the exact coordinate
geometry used by the later proofs.
-/
def capRegularHexagonCandidate :
    Set CAPProjectionPlane :=
  {point |
    -capHexagonApothem ≤ point.2 ∧
      point.2 ≤ capHexagonApothem ∧
      -capHexagonDiagonalBound ≤
        Real.sqrt 3 * point.1 + point.2 ∧
      Real.sqrt 3 * point.1 + point.2 ≤
        capHexagonDiagonalBound ∧
      -capHexagonDiagonalBound ≤
        Real.sqrt 3 * point.1 - point.2 ∧
      Real.sqrt 3 * point.1 - point.2 ≤
        capHexagonDiagonalBound}

/-- Exact membership theorem exposing all six closed half-planes. -/
theorem mem_capRegularHexagonCandidate_iff
    (point : CAPProjectionPlane) :
    point ∈ capRegularHexagonCandidate ↔
      -capHexagonApothem ≤ point.2 ∧
      point.2 ≤ capHexagonApothem ∧
      -capHexagonDiagonalBound ≤
        Real.sqrt 3 * point.1 + point.2 ∧
      Real.sqrt 3 * point.1 + point.2 ≤
        capHexagonDiagonalBound ∧
      -capHexagonDiagonalBound ≤
        Real.sqrt 3 * point.1 - point.2 ∧
      Real.sqrt 3 * point.1 - point.2 ≤
        capHexagonDiagonalBound :=
  Iff.rfl

/-- Equivalent three-strip description of the same candidate. -/
theorem mem_capRegularHexagonCandidate_iff_abs
    (point : CAPProjectionPlane) :
    point ∈ capRegularHexagonCandidate ↔
      |point.2| ≤ capHexagonApothem ∧
      |Real.sqrt 3 * point.1 + point.2| ≤
        capHexagonDiagonalBound ∧
      |Real.sqrt 3 * point.1 - point.2| ≤
        capHexagonDiagonalBound := by
  rw [mem_capRegularHexagonCandidate_iff]
  constructor
  · rintro ⟨hy₁, hy₂, hp₁, hp₂, hm₁, hm₂⟩
    exact
      ⟨(abs_le).2 ⟨hy₁, hy₂⟩,
        (abs_le).2 ⟨hp₁, hp₂⟩,
        (abs_le).2 ⟨hm₁, hm₂⟩⟩
  · rintro ⟨hy, hp, hm⟩
    rcases (abs_le).1 hy with ⟨hy₁, hy₂⟩
    rcases (abs_le).1 hp with ⟨hp₁, hp₂⟩
    rcases (abs_le).1 hm with ⟨hm₁, hm₂⟩
    exact ⟨hy₁, hy₂, hp₁, hp₂, hm₁, hm₂⟩

/-- The six vertices, numbered clockwise from the positive horizontal axis. -/
def capRegularHexagonVertex :
    Fin 6 → CAPProjectionPlane
  | ⟨0, _⟩ => (capPhiReal, 0)
  | ⟨1, _⟩ =>
      (capPhiReal / 2,
        -(Real.sqrt 3 * capPhiReal / 2))
  | ⟨2, _⟩ =>
      (-capPhiReal / 2,
        -(Real.sqrt 3 * capPhiReal / 2))
  | ⟨3, _⟩ => (-capPhiReal, 0)
  | ⟨4, _⟩ =>
      (-capPhiReal / 2,
        Real.sqrt 3 * capPhiReal / 2)
  | ⟨5, _⟩ =>
      (capPhiReal / 2,
        Real.sqrt 3 * capPhiReal / 2)

/-- Cyclic successor on the six vertices. -/
def nextHexagonVertex (index : Fin 6) : Fin 6 :=
  ⟨(index.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩

/--
Euclidean squared distance in the published coordinate chart.

This is stated explicitly because the product topology's default product
metric is not the Euclidean norm used in the regular-polygon edge formula.
-/
def capEuclideanSquaredDistance
    (left right : CAPProjectionPlane) : ℝ :=
  (left.1 - right.1) ^ 2 +
    (left.2 - right.2) ^ 2

/-- Every listed vertex lies in all six defining half-planes. -/
theorem capRegularHexagonVertex_mem
    (index : Fin 6) :
    capRegularHexagonVertex index ∈
      capRegularHexagonCandidate := by
  have hsqrtSq : (Real.sqrt 3) ^ 2 = 3 := by
    norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 3 :=
    Real.sqrt_nonneg 3
  have hphi := capPhiReal_pos
  have hsqrtPhiPos :
      0 < Real.sqrt 3 * capPhiReal := by
    positivity
  rw [mem_capRegularHexagonCandidate_iff]
  fin_cases index
  all_goals
    dsimp [capRegularHexagonVertex,
      capHexagonApothem,
      capHexagonDiagonalBound]
  all_goals
    repeat' apply And.intro
  all_goals
    nlinarith

/-- Consecutive listed vertices have Euclidean squared distance `φ²`. -/
theorem capRegularHexagonVertex_edge_sq
    (index : Fin 6) :
    capEuclideanSquaredDistance
        (capRegularHexagonVertex index)
        (capRegularHexagonVertex
          (nextHexagonVertex index)) =
      capPhiReal ^ 2 := by
  have hsqrtSq : (Real.sqrt 3) ^ 2 = 3 := by
    norm_num
  fin_cases index <;>
    simp [capEuclideanSquaredDistance,
      capRegularHexagonVertex,
      nextHexagonVertex] <;>
    nlinarith

/-! ## Basic point-set geometry -/

/-- The origin lies in the regular-hexagon candidate. -/
theorem zero_mem_capRegularHexagonCandidate :
    (0 : CAPProjectionPlane) ∈
      capRegularHexagonCandidate := by
  have hsqrtNonneg : 0 ≤ Real.sqrt 3 :=
    Real.sqrt_nonneg 3
  have hphi := capPhiReal_pos
  simp [capRegularHexagonCandidate,
    capHexagonApothem,
    capHexagonDiagonalBound]
  constructor <;> positivity

/-- In particular, the regular-hexagon candidate is nonempty. -/
theorem capRegularHexagonCandidate_nonempty :
    capRegularHexagonCandidate.Nonempty :=
  ⟨0, zero_mem_capRegularHexagonCandidate⟩

/-- The six-half-plane intersection is closed. -/
theorem isClosed_capRegularHexagonCandidate :
    IsClosed capRegularHexagonCandidate := by
  change IsClosed
    ({point : CAPProjectionPlane |
        -capHexagonApothem ≤ point.2} ∩
      ({point : CAPProjectionPlane |
          point.2 ≤ capHexagonApothem} ∩
        ({point : CAPProjectionPlane |
            -capHexagonDiagonalBound ≤
              Real.sqrt 3 * point.1 + point.2} ∩
          ({point : CAPProjectionPlane |
              Real.sqrt 3 * point.1 + point.2 ≤
                capHexagonDiagonalBound} ∩
            ({point : CAPProjectionPlane |
                -capHexagonDiagonalBound ≤
                  Real.sqrt 3 * point.1 - point.2} ∩
              {point : CAPProjectionPlane |
                Real.sqrt 3 * point.1 - point.2 ≤
                  capHexagonDiagonalBound})))))
  apply IsClosed.inter
  · apply isClosed_le <;> fun_prop
  apply IsClosed.inter
  · apply isClosed_le <;> fun_prop
  apply IsClosed.inter
  · apply isClosed_le <;> fun_prop
  apply IsClosed.inter
  · apply isClosed_le <;> fun_prop
  apply IsClosed.inter <;>
    apply isClosed_le <;> fun_prop

/-- Coordinate box containing the candidate. -/
theorem capRegularHexagonCandidate_subset_box :
    capRegularHexagonCandidate ⊆
      (Set.Icc (-capPhiReal) capPhiReal ×ˢ
        Set.Icc (-capHexagonApothem)
          capHexagonApothem) := by
  intro point hpoint
  rw [mem_capRegularHexagonCandidate_iff] at hpoint
  rcases hpoint with
    ⟨hy₁, hy₂, hp₁, hp₂, hm₁, hm₂⟩
  have hsqrtPos : 0 < Real.sqrt 3 := by positivity
  have hxLowerScaled :
      Real.sqrt 3 * (-capPhiReal) ≤
        Real.sqrt 3 * point.1 := by
    dsimp [capHexagonDiagonalBound] at hp₁ hp₂ hm₁ hm₂
    nlinarith
  have hxUpperScaled :
      Real.sqrt 3 * point.1 ≤
        Real.sqrt 3 * capPhiReal := by
    dsimp [capHexagonDiagonalBound] at hp₁ hp₂ hm₁ hm₂
    nlinarith
  constructor
  · exact
      ⟨le_of_mul_le_mul_left
          hxLowerScaled hsqrtPos,
        le_of_mul_le_mul_left
          hxUpperScaled hsqrtPos⟩
  · exact ⟨hy₁, hy₂⟩

/-- The candidate is compact in the actual CAP internal plane. -/
theorem isCompact_capRegularHexagonCandidate :
    IsCompact capRegularHexagonCandidate := by
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc.prod isCompact_Icc)
    isClosed_capRegularHexagonCandidate
    capRegularHexagonCandidate_subset_box

/-- The six-half-plane candidate is convex. -/
theorem convex_capRegularHexagonCandidate :
    Convex ℝ capRegularHexagonCandidate := by
  let vertical : CAPProjectionPlane → ℝ :=
    fun point => point.2
  let plusDiagonal : CAPProjectionPlane → ℝ :=
    fun point =>
      Real.sqrt 3 * point.1 + point.2
  let minusDiagonal : CAPProjectionPlane → ℝ :=
    fun point =>
      Real.sqrt 3 * point.1 - point.2
  have hvertical : IsLinearMap ℝ vertical :=
    .mk (by
      intro left right
      simp [vertical])
      (by
        intro scalar point
        simp [vertical])
  have hplus : IsLinearMap ℝ plusDiagonal :=
    .mk (by
      intro left right
      simp [plusDiagonal]
      ring)
      (by
        intro scalar point
        simp [plusDiagonal]
        ring)
  have hminus : IsLinearMap ℝ minusDiagonal :=
    .mk (by
      intro left right
      simp [minusDiagonal]
      ring)
      (by
        intro scalar point
        simp [minusDiagonal]
        ring)
  change Convex ℝ
    ({point : CAPProjectionPlane |
        -capHexagonApothem ≤ vertical point} ∩
      ({point : CAPProjectionPlane |
          vertical point ≤ capHexagonApothem} ∩
        ({point : CAPProjectionPlane |
            -capHexagonDiagonalBound ≤
              plusDiagonal point} ∩
          ({point : CAPProjectionPlane |
              plusDiagonal point ≤
                capHexagonDiagonalBound} ∩
            ({point : CAPProjectionPlane |
                -capHexagonDiagonalBound ≤
                  minusDiagonal point} ∩
              {point : CAPProjectionPlane |
                minusDiagonal point ≤
                  capHexagonDiagonalBound})))))
  exact
    (convex_halfSpace_ge hvertical
      (-capHexagonApothem)).inter
    ((convex_halfSpace_le hvertical
      capHexagonApothem).inter
    ((convex_halfSpace_ge hplus
      (-capHexagonDiagonalBound)).inter
    ((convex_halfSpace_le hplus
      capHexagonDiagonalBound).inter
    ((convex_halfSpace_ge hminus
      (-capHexagonDiagonalBound)).inter
      (convex_halfSpace_le hminus
        capHexagonDiagonalBound)))))

/-- A small open coordinate box around zero lies inside the hexagon. -/
theorem capOpenBox_subset_candidate :
    (Set.Ioo (-capPhiReal / 8) (capPhiReal / 8) ×ˢ
      Set.Ioo (-capPhiReal / 8) (capPhiReal / 8)) ⊆
      capRegularHexagonCandidate := by
  intro point hpoint
  rcases hpoint with ⟨hx, hy⟩
  rw [mem_capRegularHexagonCandidate_iff]
  have hsqrtPos : 0 < Real.sqrt 3 := by positivity
  have hsqrtOne : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_nonneg 3]
  have hphi := capPhiReal_pos
  rcases hx with ⟨hx₁, hx₂⟩
  rcases hy with ⟨hy₁, hy₂⟩
  have hsxLower :
      Real.sqrt 3 * (-capPhiReal / 8) <
        Real.sqrt 3 * point.1 :=
    (mul_lt_mul_of_pos_left hx₁ hsqrtPos)
  have hsxUpper :
      Real.sqrt 3 * point.1 <
        Real.sqrt 3 * (capPhiReal / 8) :=
    (mul_lt_mul_of_pos_left hx₂ hsqrtPos)
  simp only [capHexagonApothem,
    capHexagonDiagonalBound]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;>
    nlinarith

/-- The origin is an interior point of the candidate. -/
theorem zero_mem_interior_capRegularHexagonCandidate :
    (0 : CAPProjectionPlane) ∈
      interior capRegularHexagonCandidate := by
  apply
    (interior_maximal
      capOpenBox_subset_candidate
      (isOpen_Ioo.prod isOpen_Ioo))
  constructor <;>
    constructor <;>
    norm_num <;>
    nlinarith [capPhiReal_pos]

/-- The regular-hexagon candidate has nonempty interior. -/
theorem interior_capRegularHexagonCandidate_nonempty :
    (interior capRegularHexagonCandidate).Nonempty :=
  ⟨0, zero_mem_interior_capRegularHexagonCandidate⟩

/-! ## Compatibility with the sixfold internal/star rotation -/

/-- One clockwise star rotation preserves membership in the candidate. -/
theorem mem_internalStarRotate60_iff
    (point : CAPProjectionPlane) :
    internalStarRotate60 point ∈
        capRegularHexagonCandidate ↔
      point ∈ capRegularHexagonCandidate := by
  rw [mem_capRegularHexagonCandidate_iff,
    mem_capRegularHexagonCandidate_iff]
  have hsqrtSq : (Real.sqrt 3) ^ 2 = 3 := by
    norm_num
  rcases point with ⟨x, y⟩
  simp only [internalStarRotate60]
  dsimp [capHexagonApothem,
    capHexagonDiagonalBound] at *
  constructor
  · rintro ⟨hy₁, hy₂, hp₁, hp₂, hm₁, hm₂⟩
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor <;>
      nlinarith
  · rintro ⟨hy₁, hy₂, hp₁, hp₂, hm₁, hm₂⟩
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor <;>
      nlinarith

/-- Every finite iterate of the star rotation preserves candidate membership. -/
theorem mem_internalStarRotateBy_iff
    (orientation : ℕ)
    (point : CAPProjectionPlane) :
    internalStarRotateBy orientation point ∈
        capRegularHexagonCandidate ↔
      point ∈ capRegularHexagonCandidate := by
  induction orientation with
  | zero =>
      rfl
  | succ orientation ih =>
      rw [internalStarRotateBy_succ,
        mem_internalStarRotate60_iff, ih]

/--
The candidate is exactly invariant as a set under the CAP clockwise
sixty-degree internal/star rotation.
-/
theorem internalStarRotate60_image_candidate :
    internalStarRotate60 ''
        capRegularHexagonCandidate =
      capRegularHexagonCandidate := by
  apply Set.Subset.antisymm
  · rintro point ⟨source, hsource, rfl⟩
    exact
      (mem_internalStarRotate60_iff source).2
        hsource
  · intro point hpoint
    refine
      ⟨internalStarRotateBy 5 point, ?_, ?_⟩
    · exact
        (mem_internalStarRotateBy_iff 5 point).2
          hpoint
    · have hsix :=
        internalStarRotateBy_six point
      rw [internalStarRotateBy_succ] at hsix
      exact hsix

/-! ## Declared area expression and the remaining attractor theorem -/

/-- Standard Euclidean area formula for a regular hexagon of edge `φ`. -/
def capRegularHexagonCandidateAreaExpression : ℝ :=
  (3 * Real.sqrt 3 / 2) * capPhiReal ^ 2

/--
The candidate's declared regular-polygon area expression is exactly the
published total-window area expression already derived algebraically.
-/
theorem capRegularHexagonCandidateAreaExpression_eq :
    capRegularHexagonCandidateAreaExpression =
      capTotalWindowAreaExpression := by
  rw [capRegularHexagonCandidateAreaExpression,
    capTotalWindowAreaExpression]
  ring

/--
The exact point-set equality still required to identify the abstract IFS
attractor with the regular-hexagon candidate.

This is a proposition, not an assumption or a proved theorem.
-/
def CAPTotalAttractorIsRegularHexagon : Prop :=
  (capTotalInternalWindow :
      Set CAPProjectionPlane) =
    capRegularHexagonCandidate

/-- Unfolded statement of the remaining equality goal. -/
theorem capTotalAttractorIsRegularHexagon_iff :
    CAPTotalAttractorIsRegularHexagon ↔
      (capTotalInternalWindow :
          Set CAPProjectionPlane) =
        capRegularHexagonCandidate :=
  Iff.rfl

end
end CAPRegularHexagonCandidate
end HatHull
end EEPRH
