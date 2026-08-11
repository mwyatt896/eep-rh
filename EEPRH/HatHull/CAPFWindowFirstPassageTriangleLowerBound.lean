import EEPRH.HatHull.CAPFWindowFirstPassageTerminalPacking
import EEPRH.HatHull.CAPFWindowTriangleUpperBound
import EEPRH.HatHull.CAPFWindowTriangleReturnCover
import EEPRH.HatHull.CAPSourceDisplacementTable

/-!
# Exact first-passage lower supports in the source-triangle normals

The outer six-direction CAP carrier is too coarse for several genuine
one-sided stopped states.  This file uses the three normals of the exact
source triangle instead.  A discounted Bellman table is solved for the
*first-passage* language (edges from `F⁰` terminate rather than continue).

The finite table proves lower support bounds for every first-passage word at
every depth.  Its first concrete consequence is the formerly problematic
zero-shift `H¹/F⁰` state: every `H¹ → F⁰` residual cylinder lies on the
nonpositive side of the top barycentric coordinate, whereas every point in
the source-triangle interior has strictly positive top coordinate.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageTriangleLowerBound

open Set
open MetaTile
open CAPReturnFourierModule
open CAPSourceDisplacementTable
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPFWindowTriangleReturnCover
open CAPFWindowTriangleVertices
open CAPFWindowTriangleUpperBound
open CAPFWindowFirstReturn
open CAPFWindowFiniteTerminalPacking
open CAPFWindowFirstPassageTerminalPacking
open CAPInternalHierarchyPhase
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## The finite discounted lower-support table -/

/-- Exact reference-orientation lower supports of the stopped first-passage
language.  The table is indexed by all six rotated source-triangle normals;
global directions use the even reference indices selected by
`f0TriangleReferenceDirection`. -/
def f0FirstPassageReferenceLowerValue
    (kind : MetaTile)
    (direction : Fin 6) : ℝ :=
  match kind with
  | H =>
      ![etaConjLinear (-6) 15,
        etaConjLinear 0 0,
        etaConjLinear 0 0,
        etaConjLinear 0 0,
        etaConjLinear (-3) 6,
        etaConjLinear (-3) 6] direction
  | T =>
      ![etaConjLinear 0 0,
        etaConjLinear (-3) 6,
        etaConjLinear (-3) 6,
        etaConjLinear (-6) 15,
        etaConjLinear (-3) 9,
        etaConjLinear (-12) 33] direction
  | P =>
      ![etaConjLinear 0 0,
        etaConjLinear 0 0,
        etaConjLinear 3 (-9),
        etaConjLinear (-3) 6,
        etaConjLinear (-6) 15,
        etaConjLinear 0 0] direction
  | F =>
      ![etaConjLinear 6 (-15),
        etaConjLinear 6 (-15),
        etaConjLinear 3 (-9),
        etaConjLinear (-3) 6,
        etaConjLinear (-3) 6,
        etaConjLinear 0 0] direction

/-- Lower support assigned to one oriented first-passage automaton state. -/
def f0FirstPassageLowerBound
    (component : CAPWindowClass)
    (direction : Fin 3) : ℝ :=
  Real.sqrt 3 *
    f0FirstPassageReferenceLowerValue component.1
      (f0TriangleReferenceDirection component.2 direction)

/-- Exact lower support of the terminal source triangle in each of its three
native side-normal directions. -/
def f0SourceTriangleLowerBound
    (direction : Fin 3) : ℝ :=
  ![Real.sqrt 3 * etaConjLinear 6 (-15),
    Real.sqrt 3 * etaConjLinear 3 (-9),
    Real.sqrt 3 * etaConjLinear (-3) 6] direction

/-- The three source-triangle support functionals sum identically to zero. -/
theorem sum_f0TriangleSupport_eq_zero
    (point : CAPProjectionPlane) :
    f0TriangleSupport 0 point +
        f0TriangleSupport 1 point +
      f0TriangleSupport 2 point = 0 := by
  simp [f0TriangleSupport, internalDet]
  ring

/-- Every source-triangle point lies above the exact terminal lower table. -/
theorem f0SourceTriangleLowerBound_le
    (direction : Fin 3)
    (point : CAPProjectionPlane)
    (point_mem : point ∈ sourceT) :
    f0SourceTriangleLowerBound direction ≤
      f0TriangleSupport direction point := by
  have upper :
      point ∈ f0TriangleComponentUpperRegion f0WindowClass := by
    rw [f0WindowClass,
      f0TriangleComponentUpperRegion_F0_eq_convexHull]
    exact point_mem
  have hsum := sum_f0TriangleSupport_eq_zero point
  have hphi := etaConjReal_relation
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h₀ := upper 0
  have h₁ := upper 1
  have h₂ := upper 2
  norm_num [f0TriangleComponentSupportBound,
    f0TriangleReferenceSupportValue,
    f0TriangleReferenceDirection,
    f0WindowClass, etaConjLinear] at h₀ h₁ h₂
  fin_cases direction
  · norm_num [f0SourceTriangleLowerBound, etaConjLinear]
    nlinarith [h₁, h₂, hsum]
  · norm_num [f0SourceTriangleLowerBound, etaConjLinear]
    nlinarith [h₀, h₂, hsum]
  · change
      Real.sqrt 3 * etaConjLinear (-3) 6 ≤
        f0TriangleSupport (2 : Fin 3) point
    simp only [etaConjLinear]
    have pair_upper :
        f0TriangleSupport 0 point +
            f0TriangleSupport 1 point ≤
          Real.sqrt 3 * (3 - 6 * etaConjReal) := by
      linarith
    calc
      Real.sqrt 3 *
            (((-3 : ℤ) : ℝ) + ((6 : ℤ) : ℝ) * etaConjReal) =
          -(Real.sqrt 3 * (3 - 6 * etaConjReal)) := by
        ring
      _ ≤
          -(f0TriangleSupport 0 point +
            f0TriangleSupport 1 point) :=
        neg_le_neg pair_upper
      _ = f0TriangleSupport 2 point := by
        linarith

/-! ## Exact edgewise Bellman inequalities -/

/-! A nonterminal first-passage edge preserves the finite lower table. -/
set_option maxHeartbeats 4000000 in
theorem edge_firstPassageLower_Bellman
    (edge : CAPWindowEdge)
    (source_ne : edgeSource edge ≠ f0WindowClass)
    (direction : Fin 3) :
    f0FirstPassageLowerBound (edgeTarget edge) direction ≤
      f0TriangleSupport direction
          (edgeInternalTranslation edge) +
        etaConjReal *
          f0FirstPassageLowerBound (edgeSource edge) direction := by
  rcases edge with ⟨⟨kind, orientation⟩, slot⟩
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := by norm_num
  have hsqrt3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsqrt]
  have hetaSquare : etaConjReal ^ 2 = 3 * etaConjReal - 1 := by
    nlinarith [etaConjReal_relation]
  cases kind <;>
    fin_cases orientation <;>
    fin_cases slot <;>
    fin_cases direction <;>
    simp only [edgeSource, f0WindowClass] at source_ne <;>
    dsimp [f0FirstPassageLowerBound,
      f0FirstPassageReferenceLowerValue,
      f0TriangleReferenceDirection,
      f0TriangleSupport, etaConjLinear,
      internalDet, edgeSource, edgeTarget, orientedChildClass,
      edgeInternalTranslation, childType, substitutionWord,
      sourceChildOrientation, sourceChildDisplacementCoefficient,
      capQCoefficient, capMk, addOrientation] at * <;>
    simp only [f0LeftToRight_eq, f0LeftToTop_eq] at * <;>
    norm_num [capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency,
      contractingCoordinate,
      CAPReturnFourierModule.capXi, AP.xi,
      QuadraticAlgebra.omega, pow_succ] at * <;>
    ring_nf at * <;>
    simp only [hsqrt, hsqrt3, hetaSquare] at * <;>
    (try simp only [etaConjReal_relation] at *) <;>
    (try ring_nf at *) <;>
    nlinarith [etaConjReal_relation, etaConjReal_pos,
      etaConjReal_lt_one,
      Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-! A finishing edge, whose source is exactly `F⁰`, transports the terminal
source-triangle lower support into the first-passage lower table. -/
set_option maxHeartbeats 2500000 in
theorem edge_firstPassageFinishLower_Bellman
    (edge : CAPWindowEdge)
    (source_eq : edgeSource edge = f0WindowClass)
    (direction : Fin 3) :
    f0FirstPassageLowerBound (edgeTarget edge) direction ≤
      f0TriangleSupport direction
          (edgeInternalTranslation edge) +
        etaConjReal * f0SourceTriangleLowerBound direction := by
  rcases edge with ⟨⟨kind, orientation⟩, slot⟩
  change (kind, orientation) = (F, 0) at source_eq
  injection source_eq with kind_eq orientation_eq
  subst kind
  subst orientation
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := by norm_num
  have hsqrt3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsqrt]
  have hetaSquare : etaConjReal ^ 2 = 3 * etaConjReal - 1 := by
    nlinarith [etaConjReal_relation]
  fin_cases slot <;>
    fin_cases direction <;>
    dsimp [f0FirstPassageLowerBound,
      f0FirstPassageReferenceLowerValue,
      f0SourceTriangleLowerBound,
      f0TriangleReferenceDirection,
      f0TriangleSupport, etaConjLinear,
      internalDet, edgeSource, edgeTarget, orientedChildClass,
      edgeInternalTranslation, childType, substitutionWord,
      sourceChildOrientation, sourceChildDisplacementCoefficient,
      capQCoefficient, capMk, addOrientation] at * <;>
    simp only [f0LeftToRight_eq, f0LeftToTop_eq] at * <;>
    norm_num [capInternalProjection_apply,
      CAPMinkowskiTorus.internalRealEmbedding,
      CAPMinkowskiTorus.internalImagEmbedding,
      CAPMinkowskiTorus.capRealFrequency,
      CAPMinkowskiTorus.capXiFrequency,
      contractingCoordinate,
      CAPReturnFourierModule.capXi, AP.xi,
      QuadraticAlgebra.omega, pow_succ] at * <;>
    ring_nf at * <;>
    simp only [hsqrt, hsqrt3, hetaSquare] at * <;>
    (try simp only [etaConjReal_relation] at *) <;>
    (try ring_nf at *) <;>
    nlinarith [etaConjReal_relation, etaConjReal_pos,
      etaConjReal_lt_one,
      Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-! ## Structural induction over every first-passage word -/

/-- The finite Bellman table bounds every point of every finite
first-passage cylinder, with no depth cutoff. -/
theorem firstPassageLowerBound_le
    {depth : ℕ}
    {initial : CAPWindowClass}
    (word : CAPF0FirstPassageWord depth initial)
    (direction : Fin 3)
    (point : CAPProjectionPlane)
    (point_mem : point ∈ sourceT) :
    f0FirstPassageLowerBound initial direction ≤
      f0TriangleSupport direction
        (windowWordAffine word.toFiniteWord point) := by
  induction word with
  | @finish initial edge target_eq source_eq =>
      change
        f0FirstPassageLowerBound initial direction ≤
          f0TriangleSupport direction
            (edgeAffine edge point)
      rw [edgeAffine,
        f0TriangleSupport_add, f0TriangleSupport_smul]
      have source_lower :=
        f0SourceTriangleLowerBound_le direction point point_mem
      have bellman :=
        edge_firstPassageFinishLower_Bellman
          edge source_eq direction
      rw [target_eq] at bellman
      apply bellman.trans
      calc
        f0TriangleSupport direction
              (edgeInternalTranslation edge) +
            etaConjReal *
              f0SourceTriangleLowerBound direction ≤
            f0TriangleSupport direction
                (edgeInternalTranslation edge) +
              etaConjReal *
                f0TriangleSupport direction point :=
          add_le_add_right
            (mul_le_mul_of_nonneg_left
              source_lower etaConjReal_pos.le)
            _
        _ =
            etaConjReal *
                f0TriangleSupport direction point +
              f0TriangleSupport direction
                (edgeInternalTranslation edge) := by
          ring
  | @step tailDepth initial next edge target_eq source_eq
      next_ne_f0 tail inductionHypothesis =>
      change
        f0FirstPassageLowerBound initial direction ≤
          f0TriangleSupport direction
            (edgeAffine edge
              (windowWordAffine tail.toFiniteWord point))
      rw [edgeAffine, f0TriangleSupport_add,
        f0TriangleSupport_smul]
      have bellman :=
        edge_firstPassageLower_Bellman edge
          (fun source_f0 =>
            next_ne_f0 (source_eq.symm.trans source_f0))
          direction
      rw [target_eq, source_eq] at bellman
      apply bellman.trans
      calc
        f0TriangleSupport direction
              (edgeInternalTranslation edge) +
            etaConjReal *
              f0FirstPassageLowerBound next direction ≤
            f0TriangleSupport direction
                (edgeInternalTranslation edge) +
              etaConjReal *
                f0TriangleSupport direction
                  (windowWordAffine tail.toFiniteWord point) :=
          add_le_add_right
            (mul_le_mul_of_nonneg_left
              inductionHypothesis etaConjReal_pos.le)
            _
        _ =
            etaConjReal *
                f0TriangleSupport direction
                  (windowWordAffine tail.toFiniteWord point) +
              f0TriangleSupport direction
                (edgeInternalTranslation edge) := by
          ring

/-! ## The exact `H¹/F⁰` terminal separator -/

/-- The native first-passage lower table at `H¹` in the top-coordinate
normal is exactly zero. -/
@[simp] theorem hOne_directionOne_lowerBound :
    f0FirstPassageLowerBound (H, 1) 1 = 0 := by
  simp [f0FirstPassageLowerBound,
    f0FirstPassageReferenceLowerValue,
    f0TriangleReferenceDirection, etaConjLinear]

/-- Every `H¹ → F⁰` first-passage cylinder lies at nonnegative support in
the normal opposite the top barycentric coordinate. -/
theorem zero_le_hOne_firstPassage_support
    {depth : ℕ}
    (word : CAPF0FirstPassageWord depth (H, 1))
    (point : CAPProjectionPlane)
    (point_mem : point ∈ sourceT) :
    0 ≤ f0TriangleSupport 1
      (windowWordAffine word.toFiniteWord point) := by
  simpa using firstPassageLowerBound_le
    word 1 point point_mem

/-- Hence every point of such a cylinder has nonpositive top barycentric
coordinate. -/
theorem hOne_firstPassage_coord_two_nonpos
    {depth : ℕ}
    (word : CAPF0FirstPassageWord depth (H, 1))
    (point : CAPProjectionPlane)
    (point_mem : point ∈ sourceT) :
    f0SourceAffineBasis.coord 2
        (windowWordAffine word.toFiniteWord point) ≤ 0 := by
  have support_nonneg :=
    zero_le_hOne_firstPassage_support word point point_mem
  have hdet := f0VertexDeterminant_pos
  have direction_eq :
      f0BarycentricDirection (2 : Fin 3) = 1 := rfl
  have upper_eq :
      f0TriangleComponentSupportBound (F, 0) 1 = 0 := by
    norm_num [
    f0TriangleComponentSupportBound,
    f0TriangleReferenceSupportValue,
    f0TriangleReferenceDirection,
      etaConjLinear]
  rw [f0SourceAffineBasis_coord_eq, direction_eq, upper_eq]
  exact div_nonpos_of_nonpos_of_nonneg
    (by linarith) hdet.le

/-- Every point in the open source triangle has strictly positive top
barycentric coordinate. -/
theorem sourceT_interior_coord_two_pos
    (point : CAPProjectionPlane)
    (point_mem : point ∈ interior sourceT) :
    0 < f0SourceAffineBasis.coord 2 point := by
  have vertexRange :
      Set.range f0SourceAffineBasis = f0SourceTriangle := by
    change Set.range f0SourceVertexFamily = f0SourceTriangle
    exact f0SourceVertexFamily_range
  unfold sourceT at point_mem
  rw [← vertexRange,
    f0SourceAffineBasis.interior_convexHull] at point_mem
  exact point_mem 2

/-- Exact all-depth no-contact theorem for the zero-shift `H¹/F⁰`
one-sided stopped state. -/
theorem zero_hOne_fZero_rightExhausted_noContact :
    ¬ RightExhaustedInteriorOverlap 0 (H, 1) := by
  rintro ⟨depth, word,
    leftPoint, left_mem, rightPoint, right_mem, equation⟩
  have left_nonpos :=
    hOne_firstPassage_coord_two_nonpos
      word leftPoint (interior_subset left_mem)
  have right_pos := sourceT_interior_coord_two_pos rightPoint right_mem
  simp [windowWordAffine] at equation
  rw [equation] at left_nonpos
  have zero_pair :
      ((0, 0) : CAPProjectionPlane) = 0 := rfl
  rw [zero_pair, add_zero] at left_nonpos
  have right_nonpos :
      f0SourceAffineBasis.coord 2 rightPoint ≤ 0 := by
    exact left_nonpos
  exact (not_lt_of_ge right_nonpos) right_pos

end

end EEPRH.HatHull.CAPFWindowFirstPassageTriangleLowerBound
