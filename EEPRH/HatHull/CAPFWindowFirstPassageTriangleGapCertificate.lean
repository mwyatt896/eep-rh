import EEPRH.HatHull.CAPFWindowFirstPassageTriangleLowerBound

/-!
# Native triangle-gap certificate for stopped first passage

The former terminal certificate used the six normals of an outer regular
hexagon.  Those normals are not the side normals of the actual `F0` source
triangle, and the reachable zero-shift `H1/F0` terminal state proves that no
table in that old certificate class can succeed.

This file gives the replacement certificate.  It uses exactly the three
source-triangle support functionals, the sharp component upper table, and the
stopped first-passage lower table.  A non-strict gap between the *closed*
support bounds is sufficient because a source point occurring in terminal
contact lies in the open source triangle and hence satisfies both native
triangle bounds strictly.

The result is all-depth: a finite direction table on exact stopped terminal
states implies the complete first-return barycentric packing theorem.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageTriangleGapCertificate

open Set
open MetaTile
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPFWindowTriangleVertices
open CAPFWindowTriangleUpperBound
open CAPFWindowTriangleReturnCover
open CAPFWindowFirstReturn
open CAPFWindowFiniteTerminalPacking
open CAPFWindowFirstPassageTerminalPacking
open CAPFWindowFirstPassageTriangleLowerBound
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Strict source-triangle support bounds -/

/-- Every native support functional is strictly below its sharp upper bound
on the open source triangle. -/
theorem sourceT_interior_support_lt_upper
    (direction : Fin 3)
    (point : CAPProjectionPlane)
    (point_mem : point ∈ interior sourceT) :
    f0TriangleSupport direction point <
      f0TriangleComponentSupportBound f0WindowClass direction := by
  let index : Fin 3 := ![1, 2, 0] direction
  have index_pos : 0 < f0SourceAffineBasis.coord index point := by
    have vertexRange :
        Set.range f0SourceAffineBasis = f0SourceTriangle := by
      change Set.range f0SourceVertexFamily = f0SourceTriangle
      exact f0SourceVertexFamily_range
    unfold sourceT at point_mem
    rw [← vertexRange,
      f0SourceAffineBasis.interior_convexHull] at point_mem
    exact point_mem index
  have direction_identity :
      f0BarycentricDirection index = direction := by
    dsimp [index]
    fin_cases direction <;> rfl
  rw [f0SourceAffineBasis_coord_eq,
    direction_identity] at index_pos
  have determinant_pos := f0VertexDeterminant_pos
  have numerator_pos :
      0 <
        f0TriangleComponentSupportBound
            (F, 0) direction -
          f0TriangleSupport direction point := by
    rcases div_pos_iff.mp index_pos with positive | negative
    · exact positive.1
    · exact False.elim
        ((not_lt_of_ge determinant_pos.le) negative.2)
  exact sub_pos.mp numerator_pos

/-- Every native support functional is strictly above its exact lower bound
on the open source triangle. -/
theorem sourceT_interior_lower_lt_support
    (direction : Fin 3)
    (point : CAPProjectionPlane)
    (point_mem : point ∈ interior sourceT) :
    f0SourceTriangleLowerBound direction <
      f0TriangleSupport direction point := by
  have upper0 := sourceT_interior_support_lt_upper 0 point point_mem
  have upper1 := sourceT_interior_support_lt_upper 1 point point_mem
  have upper2 := sourceT_interior_support_lt_upper 2 point point_mem
  have support_sum := sum_f0TriangleSupport_eq_zero point
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have heta := etaConjReal_relation
  fin_cases direction
  · norm_num [f0SourceTriangleLowerBound,
      f0TriangleComponentSupportBound,
      f0TriangleReferenceSupportValue,
      f0TriangleReferenceDirection,
      f0WindowClass, etaConjLinear] at upper0 upper1 upper2 ⊢
    nlinarith
  · norm_num [f0SourceTriangleLowerBound,
      f0TriangleComponentSupportBound,
      f0TriangleReferenceSupportValue,
      f0TriangleReferenceDirection,
      f0WindowClass, etaConjLinear] at upper0 upper1 upper2 ⊢
    nlinarith
  · change
      Real.sqrt 3 * etaConjLinear (-3) 6 <
        f0TriangleSupport (2 : Fin 3) point
    simp only [etaConjLinear]
    have pair_upper :
        f0TriangleSupport 0 point +
            f0TriangleSupport 1 point <
          Real.sqrt 3 * (3 - 6 * etaConjReal) := by
      norm_num [
        f0TriangleComponentSupportBound,
        f0TriangleReferenceSupportValue,
        f0TriangleReferenceDirection,
        f0WindowClass, etaConjLinear] at upper0 upper1
      linarith
    calc
      Real.sqrt 3 *
            (((-3 : ℤ) : ℝ) + ((6 : ℤ) : ℝ) * etaConjReal) =
          -(Real.sqrt 3 * (3 - 6 * etaConjReal)) := by
        ring
      _ <
          -(f0TriangleSupport 0 point +
            f0TriangleSupport 1 point) :=
        neg_lt_neg pair_upper
      _ = f0TriangleSupport 2 point := by
        linarith

/-! ## Arbitrary-depth residual support bounds -/

/-- The sharp upper Bellman table bounds every stopped first-passage
cylinder at arbitrary depth. -/
theorem firstPassage_support_le_upper
    {depth : ℕ}
    {initial : CAPWindowClass}
    (word : CAPF0FirstPassageWord depth initial)
    (direction : Fin 3)
    (point : CAPProjectionPlane)
    (point_mem : point ∈ interior sourceT) :
    f0TriangleSupport direction
        (windowWordAffine word.toFiniteWord point) ≤
      f0TriangleComponentSupportBound initial direction := by
  have source_mem :
      point ∈ f0TriangleComponentUpperRegion f0WindowClass := by
    rw [f0WindowClass,
      f0TriangleComponentUpperRegion_F0_eq_convexHull]
    exact interior_subset point_mem
  exact
    (windowWordAffine_mem_f0TriangleComponentUpperRegion
      word.toFiniteWord point source_mem) direction

/-- The stopped lower Bellman table bounds every stopped first-passage
cylinder at arbitrary depth. -/
theorem firstPassage_lower_le_support
    {depth : ℕ}
    {initial : CAPWindowClass}
    (word : CAPF0FirstPassageWord depth initial)
    (direction : Fin 3)
    (point : CAPProjectionPlane)
    (point_mem : point ∈ interior sourceT) :
    f0FirstPassageLowerBound initial direction ≤
      f0TriangleSupport direction
        (windowWordAffine word.toFiniteWord point) :=
  firstPassageLowerBound_le word direction point
    (interior_subset point_mem)

/-! ## The finite native triangle-gap table -/

/-- The exact support of a terminal coefficient shift. -/
def terminalShiftTriangleSupport
    (state : FiniteTerminalInterface)
    (direction : Fin 3) : ℝ :=
  f0TriangleSupport direction
    (capInternalProjection state.shift.1)

/--
One of the two possible separating orders in one native triangle normal.

For `.left`, the exhausted source triangle is the left operand and the
residual language is translated by `shift`.  For `.right`, the residual is
the left operand and the exhausted source triangle is translated by `shift`.
The two disjuncts retain both possible orders on the real line.
-/
def TerminalTriangleGapAt
    (direction : FiniteTerminalInterface → Fin 3)
    (state : FiniteTerminalInterface) : Prop :=
  let d := direction state
  let h := terminalShiftTriangleSupport state d
  match state.exhausted with
  | .both =>
      state.leftCurrent = f0WindowClass →
      state.rightCurrent = f0WindowClass →
        (f0TriangleComponentSupportBound f0WindowClass d ≤
            f0SourceTriangleLowerBound d + h ∨
          f0TriangleComponentSupportBound f0WindowClass d + h ≤
            f0SourceTriangleLowerBound d)
  | .left =>
      state.leftCurrent = f0WindowClass →
        (f0TriangleComponentSupportBound f0WindowClass d ≤
            f0FirstPassageLowerBound state.rightCurrent d + h ∨
          f0TriangleComponentSupportBound state.rightCurrent d + h ≤
            f0SourceTriangleLowerBound d)
  | .right =>
      state.rightCurrent = f0WindowClass →
        (f0TriangleComponentSupportBound state.leftCurrent d ≤
            f0SourceTriangleLowerBound d + h ∨
          f0TriangleComponentSupportBound f0WindowClass d + h ≤
            f0FirstPassageLowerBound state.leftCurrent d)

/-- A finite three-direction table required only on exact stopped reachable
terminal states. -/
structure FirstPassageTerminalTriangleGapCertificate where
  direction : FiniteTerminalInterface → Fin 3
  gap_at :
    ∀ state : FiniteTerminalInterface,
      FirstPassageDivergentReachable
          state.shift.1 state.leftCurrent state.rightCurrent →
        TerminalTriangleGapAt direction state

/-! ## One native triangle gap forbids terminal contact -/

/-- The native three-direction table discharges every exact stopped terminal
contact, at arbitrary residual depth. -/
theorem firstPassageTerminalCertificate_of_triangleGap
    (table : FirstPassageTerminalTriangleGapCertificate) :
    FirstPassageTerminalNoInteriorOverlapCertificate := by
  intro state reachable
  have gapAt := table.gap_at state reachable
  rcases state with ⟨shift, leftCurrent, rightCurrent, exhausted⟩
  cases exhausted with
  | both =>
      rintro ⟨left_f0, right_f0,
        leftPoint, left_mem, rightPoint, right_mem, equation⟩
      let d := table.direction
        ⟨shift, leftCurrent, rightCurrent, .both⟩
      have gap :
          f0TriangleComponentSupportBound f0WindowClass d ≤
              f0SourceTriangleLowerBound d +
                f0TriangleSupport d
                  (capInternalProjection shift.1) ∨
            f0TriangleComponentSupportBound f0WindowClass d +
                f0TriangleSupport d
                  (capInternalProjection shift.1) ≤
              f0SourceTriangleLowerBound d := by
        simpa [TerminalTriangleGapAt,
          terminalShiftTriangleSupport, d] using
          gapAt left_f0 right_f0
      rcases gap with gap | gap
      · have left_upper :=
          sourceT_interior_support_lt_upper d leftPoint left_mem
        have right_lower :=
          sourceT_interior_lower_lt_support d rightPoint right_mem
        have translated_lower :
            f0SourceTriangleLowerBound d +
                f0TriangleSupport d
                  (capInternalProjection shift.1) <
              f0TriangleSupport d
                (rightPoint + capInternalProjection shift.1) := by
          rw [f0TriangleSupport_add]
          linarith
        change leftPoint =
          rightPoint + capInternalProjection shift.1 at equation
        rw [← equation] at translated_lower
        linarith
      · have left_lower :=
          sourceT_interior_lower_lt_support d leftPoint left_mem
        have right_upper :=
          sourceT_interior_support_lt_upper d rightPoint right_mem
        have translated_upper :
            f0TriangleSupport d
                (rightPoint + capInternalProjection shift.1) <
              f0TriangleComponentSupportBound f0WindowClass d +
                f0TriangleSupport d
                  (capInternalProjection shift.1) := by
          rw [f0TriangleSupport_add]
          linarith
        change leftPoint =
          rightPoint + capInternalProjection shift.1 at equation
        rw [← equation] at translated_upper
        linarith
  | left =>
      rintro ⟨left_f0, rightDepth, right,
        leftPoint, left_mem, rightPoint, right_mem, equation⟩
      let d := table.direction
        ⟨shift, leftCurrent, rightCurrent, .left⟩
      have gap :
          f0TriangleComponentSupportBound f0WindowClass d ≤
              f0FirstPassageLowerBound rightCurrent d +
                f0TriangleSupport d
                  (capInternalProjection shift.1) ∨
            f0TriangleComponentSupportBound rightCurrent d +
                f0TriangleSupport d
                  (capInternalProjection shift.1) ≤
              f0SourceTriangleLowerBound d := by
        simpa [TerminalTriangleGapAt,
          terminalShiftTriangleSupport, d] using gapAt left_f0
      rcases gap with gap | gap
      · have left_upper :=
          sourceT_interior_support_lt_upper d leftPoint left_mem
        have right_lower :=
          firstPassage_lower_le_support
            right d rightPoint right_mem
        have translated_lower :
            f0FirstPassageLowerBound rightCurrent d +
                f0TriangleSupport d
                  (capInternalProjection shift.1) ≤
              f0TriangleSupport d
                (windowWordAffine right.toFiniteWord rightPoint +
                  capInternalProjection shift.1) := by
          rw [f0TriangleSupport_add]
          exact add_le_add right_lower le_rfl
        change leftPoint =
          windowWordAffine right.toFiniteWord rightPoint +
            capInternalProjection shift.1 at equation
        rw [← equation] at translated_lower
        linarith
      · have left_lower :=
          sourceT_interior_lower_lt_support d leftPoint left_mem
        have right_upper :=
          firstPassage_support_le_upper
            right d rightPoint right_mem
        have translated_upper :
            f0TriangleSupport d
                (windowWordAffine right.toFiniteWord rightPoint +
                  capInternalProjection shift.1) ≤
              f0TriangleComponentSupportBound rightCurrent d +
                f0TriangleSupport d
                  (capInternalProjection shift.1) := by
          rw [f0TriangleSupport_add]
          exact add_le_add right_upper le_rfl
        change leftPoint =
          windowWordAffine right.toFiniteWord rightPoint +
            capInternalProjection shift.1 at equation
        rw [← equation] at translated_upper
        linarith
  | right =>
      rintro ⟨right_f0, leftDepth, left,
        leftPoint, left_mem, rightPoint, right_mem, equation⟩
      let d := table.direction
        ⟨shift, leftCurrent, rightCurrent, .right⟩
      have gap :
          f0TriangleComponentSupportBound leftCurrent d ≤
              f0SourceTriangleLowerBound d +
                f0TriangleSupport d
                  (capInternalProjection shift.1) ∨
            f0TriangleComponentSupportBound f0WindowClass d +
                f0TriangleSupport d
                  (capInternalProjection shift.1) ≤
              f0FirstPassageLowerBound leftCurrent d := by
        simpa [TerminalTriangleGapAt,
          terminalShiftTriangleSupport, d] using gapAt right_f0
      rcases gap with gap | gap
      · have left_upper :=
          firstPassage_support_le_upper
            left d leftPoint left_mem
        have right_lower :=
          sourceT_interior_lower_lt_support d rightPoint right_mem
        have translated_lower :
            f0SourceTriangleLowerBound d +
                f0TriangleSupport d
                  (capInternalProjection shift.1) <
              f0TriangleSupport d
                (rightPoint + capInternalProjection shift.1) := by
          rw [f0TriangleSupport_add]
          linarith
        change
          windowWordAffine left.toFiniteWord leftPoint =
            rightPoint + capInternalProjection shift.1 at equation
        rw [← equation] at translated_lower
        linarith
      · have left_lower :=
          firstPassage_lower_le_support
            left d leftPoint left_mem
        have right_upper :=
          sourceT_interior_support_lt_upper d rightPoint right_mem
        have translated_upper :
            f0TriangleSupport d
                (rightPoint + capInternalProjection shift.1) <
              f0TriangleComponentSupportBound f0WindowClass d +
                f0TriangleSupport d
                  (capInternalProjection shift.1) := by
          rw [f0TriangleSupport_add]
          linarith
        change
          windowWordAffine left.toFiniteWord leftPoint =
            rightPoint + capInternalProjection shift.1 at equation
        rw [← equation] at translated_upper
        linarith

/-- End-to-end consequence of the native triangle-gap table. -/
theorem firstReturnBarycentricPacking_of_triangleGap
    (table : FirstPassageTerminalTriangleGapCertificate) :
    CAPFWindowFirstReturnTriangleFixedPoint.FirstReturnBarycentricPacking :=
  firstReturnBarycentricPacking_of_firstPassageCertificate
    (firstPassageTerminalCertificate_of_triangleGap table)

end

end EEPRH.HatHull.CAPFWindowFirstPassageTriangleGapCertificate
