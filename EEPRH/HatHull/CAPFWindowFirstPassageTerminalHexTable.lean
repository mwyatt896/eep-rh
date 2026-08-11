import EEPRH.HatHull.CAPFWindowFirstPassageTerminalPacking
import EEPRH.HatHull.CAPFWindowFiniteTerminalHexTable
import EEPRH.HatHull.CAPPrunedBoundaryCarrier

/-!
# Sharp first-passage terminal hex table

This module replaces the coarse reachability cover in the terminal hex-table
reduction by the stopped first-passage relation.  The resulting table checks
only states reached before either residual word has already returned to F0.

The local Bellman obligations are unchanged.  They are already proved for
all authenticated CAP occurrence edges.  Only the finite terminal support
gaps are restricted, and a table on those exact states still proves the full
all-depth first-return packing theorem.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageTerminalHexTable

open Set
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPWindowContactScaffold
open CAPFWindowTriangleReturnCover
open CAPFWindowFirstReturn
open CAPFWindowFiniteTerminalPacking
open CAPFWindowFiniteTerminalSeparatorCertificate
open CAPFWindowFiniteTerminalHexCertificate
open CAPFWindowFiniteTerminalHexTable
open CAPFWindowFirstPassageTerminalPacking
open CAPFWindowFirstDivergentPacking
open CAPPrunedBoundaryCarrier
open CAPRegularHexagonUpperBound
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Exact sharp reachability cover -/

/-- A finite cover of every terminal state reached by the stopped relation. -/
structure FirstPassageTerminalReachabilityCover where
  states : Finset FiniteTerminalInterface
  complete :
    ∀ state : FiniteTerminalInterface,
      FirstPassageDivergentReachable
          state.shift.1 state.leftCurrent state.rightCurrent →
        state ∈ states

/--
The exact semantic cover: membership is definitionally the stopped
first-passage reachability predicate.  This is finite because the ambient
terminal interface is finite.  No word-depth cutoff is used.
-/
def exactFirstPassageTerminalReachabilityCover :
    FirstPassageTerminalReachabilityCover where
  states := by
    classical
    exact Finset.univ.filter fun state =>
      FirstPassageDivergentReachable
        state.shift.1 state.leftCurrent state.rightCurrent
  complete := by
    intro state reachable
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact reachable

/-- The exact covered carrier remains literally finite. -/
abbrev FirstPassageCoveredTerminalState :=
  {state : FiniteTerminalInterface //
    state ∈ exactFirstPassageTerminalReachabilityCover.states}

theorem finite_firstPassageCoveredTerminalStates :
    (Set.univ : Set FirstPassageCoveredTerminalState).Finite :=
  Set.finite_univ

/-! ## Sharp symbolic gap table -/

/--
A six-direction table whose terminal gaps are required only on a supplied
stopped first-passage reachability cover.
-/
structure FirstPassageTerminalHexGapTableCertificate where
  cover : FirstPassageTerminalReachabilityCover
  direction : FiniteTerminalShift → ExhaustedSide → Fin 6
  gap_at :
    ∀ state : FiniteTerminalInterface,
      state ∈ cover.states →
        TerminalHexGapAt direction state

/-- Exact-cover constructor: prove a gap precisely for stopped reachable
states and for no other ambient state. -/
def FirstPassageTerminalHexGapTableCertificate.ofExact
    (direction : FiniteTerminalShift → ExhaustedSide → Fin 6)
    (gap_at :
      ∀ state : FiniteTerminalInterface,
        FirstPassageDivergentReachable
            state.shift.1 state.leftCurrent state.rightCurrent →
          TerminalHexGapAt direction state) :
    FirstPassageTerminalHexGapTableCertificate where
  cover := exactFirstPassageTerminalReachabilityCover
  direction := direction
  gap_at := by
    intro state membership
    have reachable :
        FirstPassageDivergentReachable
          state.shift.1 state.leftCurrent state.rightCurrent := by
      simpa [exactFirstPassageTerminalReachabilityCover] using membership
    exact gap_at state reachable

/-! ## Residual-language lower support -/

/--
The authenticated Bellman inequalities put every point of every genuine
first-passage cylinder above the opposite support bound.  This is structural
induction on the word, not a depth cutoff.
-/
theorem firstPassagePoint_above_hex
    (shift : FiniteTerminalShift)
    (side : ResidualSide)
    (direction : Fin 6)
    {depth : ℕ}
    {initial : CAPWindowClass}
    (word : CAPF0FirstPassageWord depth initial)
    (point : CAPProjectionPlane)
    (point_mem : point ∈ interior sourceT) :
    -capComponentSupportBound initial
        (oppositeHexDirection direction) ≤
      capHexSupport direction
        (windowWordAffine word.toFiniteWord point) := by
  induction word with
  | @finish initial edge target_eq source_eq =>
      let node : FiniteTerminalResidualNode :=
        { shift := shift, side := side, active := initial }
      let finish : ActiveFirstPassageFinish initial :=
        ⟨edge, target_eq, source_eq⟩
      exact finish_lower_support
        node finish direction point point_mem
  | @step depth initial next edge target_eq source_eq
      next_ne_f0 tail inductionHypothesis =>
      let node : FiniteTerminalResidualNode :=
        { shift := shift, side := side, active := initial }
      let step : ActiveFirstPassageStep initial :=
        ⟨edge, target_eq,
          fun source_f0 =>
            next_ne_f0 (source_eq.symm.trans source_f0)⟩
      have tail_above :
          -capComponentSupportBound
                (edgeSource step.1)
                (oppositeHexDirection direction) ≤
            capHexSupport direction
              (windowWordAffine tail.toFiniteWord point) := by
        simpa [step, source_eq] using inductionHypothesis
      exact step_lower_support node step direction
        (windowWordAffine tail.toFiniteWord point) tail_above

/-! ## One sharp table proves terminal no-contact -/

theorem firstPassageTerminalCertificate_of_hexGapTable
    (table : FirstPassageTerminalHexGapTableCertificate) :
    FirstPassageTerminalNoInteriorOverlapCertificate := by
  intro state reachable
  have gapAt : TerminalHexGapAt table.direction state :=
    table.gap_at state (table.cover.complete state reachable)
  rcases state with
    ⟨shift, leftCurrent, rightCurrent, exhausted⟩
  cases exhausted with
  | both =>
      rintro ⟨left_f0, right_f0, overlap⟩
      have gap :
          capComponentSupportBound f0WindowClass
                (table.direction shift .both) <
            -capComponentSupportBound f0WindowClass
                (oppositeHexDirection
                  (table.direction shift .both)) +
              capHexSupport (table.direction shift .both)
                (capInternalProjection shift.1) := by
        simpa [TerminalHexGapAt, TerminalHexGapWith] using
          gapAt left_f0 right_f0
      have disjoint :=
        sourceT_translate_disjoint_of_hex_gap
          shift.1 (table.direction shift .both) gap
      exact
        ((CAPFWindowFiniteTerminalSetCertificate.sourceTriangleInteriorOverlap_iff_not_disjoint
          shift.1).mp overlap) disjoint
  | left =>
      rintro ⟨left_f0, rightDepth, right,
        leftPoint, left_mem, rightPoint, right_mem, equation⟩
      let direction := table.direction shift .left
      have gap :
          capComponentSupportBound f0WindowClass direction <
            -capComponentSupportBound rightCurrent
                (oppositeHexDirection direction) +
              capHexSupport direction
                (capInternalProjection shift.1) := by
        simpa [TerminalHexGapAt, TerminalHexGapWith, direction] using
          gapAt left_f0
      have left_upper :
          capHexSupport direction leftPoint ≤
            capComponentSupportBound f0WindowClass direction :=
        sourceT_subset_f0ComponentUpperPolyhedron
          (interior_subset left_mem) direction
      have right_lower :
          -capComponentSupportBound rightCurrent
                (oppositeHexDirection direction) ≤
            capHexSupport direction
              (windowWordAffine right.toFiniteWord rightPoint) :=
        firstPassagePoint_above_hex
          shift .left direction right rightPoint right_mem
      have translated_lower :
          -capComponentSupportBound rightCurrent
                (oppositeHexDirection direction) +
              capHexSupport direction
                (capInternalProjection shift.1) ≤
            capHexSupport direction
              (windowWordAffine right.toFiniteWord rightPoint +
                capInternalProjection shift.1) := by
        rw [capHexSupport_add]
        exact add_le_add right_lower le_rfl
      change leftPoint =
        windowWordAffine right.toFiniteWord rightPoint +
          capInternalProjection shift.1 at equation
      rw [← equation] at translated_lower
      linarith
  | right =>
      rintro ⟨right_f0, leftDepth, left,
        leftPoint, left_mem, rightPoint, right_mem, equation⟩
      let direction := table.direction shift .right
      have gap :
          capComponentSupportBound f0WindowClass direction +
                capHexSupport direction
                  (capInternalProjection shift.1) <
            -capComponentSupportBound leftCurrent
              (oppositeHexDirection direction) := by
        simpa [TerminalHexGapAt, TerminalHexGapWith, direction] using
          gapAt right_f0
      have left_lower :
          -capComponentSupportBound leftCurrent
                (oppositeHexDirection direction) ≤
            capHexSupport direction
              (windowWordAffine left.toFiniteWord leftPoint) :=
        firstPassagePoint_above_hex
          shift .right direction left leftPoint left_mem
      have right_upper :
          capHexSupport direction rightPoint ≤
            capComponentSupportBound f0WindowClass direction :=
        sourceT_subset_f0ComponentUpperPolyhedron
          (interior_subset right_mem) direction
      have translated_upper :
          capHexSupport direction
              (rightPoint + capInternalProjection shift.1) ≤
            capComponentSupportBound f0WindowClass direction +
              capHexSupport direction
                (capInternalProjection shift.1) := by
        rw [capHexSupport_add]
        exact add_le_add right_upper le_rfl
      change
        windowWordAffine left.toFiniteWord leftPoint =
          rightPoint + capInternalProjection shift.1 at equation
      rw [equation] at left_lower
      linarith

/-- The exact stopped table implies all-depth first-return packing. -/
theorem firstReturnBarycentricPacking_of_firstPassageHexGapTable
    (table : FirstPassageTerminalHexGapTableCertificate) :
    CAPFWindowFirstReturnTriangleFixedPoint.FirstReturnBarycentricPacking :=
  firstReturnBarycentricPacking_of_firstPassageCertificate
    (firstPassageTerminalCertificate_of_hexGapTable table)

/-! ## The zero/F0/F0 issue -/

/-- No unequal one-edge divergence can already be the zero/F0/F0 state. -/
theorem not_first_zero_f0_f0
    (leftEdge rightEdge : CAPWindowEdge)
    (sameTarget : edgeTarget leftEdge = edgeTarget rightEdge)
    (different : leftEdge ≠ rightEdge)
    (leftSource : edgeSource leftEdge = f0WindowClass)
    (rightSource : edgeSource rightEdge = f0WindowClass) :
    descendShift 0 leftEdge rightEdge ≠ 0 := by
  intro zeroShift
  have rawZero :
      edgeCoefficientTranslation rightEdge -
          edgeCoefficientTranslation leftEdge = 0 := by
    have :=
      (CAPPrunedBoundaryCarrier.capDeflate_eq_zero_iff
        (edgeCoefficientTranslation rightEdge -
          edgeCoefficientTranslation leftEdge)).mp
        (by simpa [descendShift] using zeroShift)
    simpa using this
  have translations :
      edgeCoefficientTranslation leftEdge =
        edgeCoefficientTranslation rightEdge := by
    exact (sub_eq_zero.mp rawZero).symm
  let leftIncoming : IncomingEdge (edgeTarget leftEdge) :=
    ⟨leftEdge, rfl⟩
  let rightIncoming : IncomingEdge (edgeTarget leftEdge) :=
    ⟨rightEdge, sameTarget.symm⟩
  have incomingEq : leftIncoming = rightIncoming :=
    incomingEdge_eq_of_source_eq_of_translation_eq
      (by simpa [leftIncoming, rightIncoming] using
        leftSource.trans rightSource.symm)
      (by simpa [leftIncoming, rightIncoming] using translations)
  exact different (congrArg Subtype.val incomingEq)

/--
Global exclusion of the zero/F0/F0 terminal state is exactly the remaining
collision-freeness condition for distinct first-passage paths.  It is not a
consequence of the local occurrence-table injectivity proved above.
-/
def FirstPassageZeroCollisionFree : Prop :=
  ¬ FirstPassageDivergentReachable
      0 f0WindowClass f0WindowClass

theorem zero_state_not_mem_exact_cover
    (collisionFree : FirstPassageZeroCollisionFree)
    (zeroState : FiniteTerminalInterface)
    (zero_shift : zeroState.shift.1 = 0)
    (left_f0 : zeroState.leftCurrent = f0WindowClass)
    (right_f0 : zeroState.rightCurrent = f0WindowClass) :
    zeroState ∉ exactFirstPassageTerminalReachabilityCover.states := by
  intro membership
  have reachable :
      FirstPassageDivergentReachable
        zeroState.shift.1 zeroState.leftCurrent zeroState.rightCurrent := by
    simpa [exactFirstPassageTerminalReachabilityCover] using membership
  apply collisionFree
  simpa [zero_shift, left_f0, right_f0] using reachable

end

end EEPRH.HatHull.CAPFWindowFirstPassageTerminalHexTable
