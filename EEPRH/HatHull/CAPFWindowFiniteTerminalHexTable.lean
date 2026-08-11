import EEPRH.HatHull.CAPFWindowFiniteTerminalHexCertificate

/-!
# Finite obligation tables for the terminal hex certificate

This file exposes the concrete proof workload of the all-depth packing
certificate as finite carriers and a symbolic table constructor.

The edge obligations are already closed uniformly by the authenticated CAP
Bellman inequalities.  The only entries still requiring exact proof are:

* one of six support directions for each finite terminal shift/side pair;
* one strict scalar support gap for each reachable terminal state.

No depth cutoff, sampled word, floating-point comparison, or numerical
assumption occurs in this reduction.
-/

namespace EEPRH.HatHull.CAPFWindowFiniteTerminalHexTable

open Set
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPFWindowTriangleVertices
open CAPFWindowFirstReturn
open CAPFWindowSynchronousContactFinite
open CAPFWindowFiniteTerminalPacking
open CAPFWindowFiniteTerminalSetCertificate
open CAPFWindowFiniteTerminalSeparatorCertificate
open CAPFWindowFiniteTerminalHexCertificate
open CAPFWindowFirstDivergentPacking
open CAPFWindowTriangleReturnCover
open CAPRegularHexagonUpperBound

noncomputable section

/-! ## Actual finite node/edge obligation carriers -/

/-- Every possible non-finishing local Bellman check, as one dependent finite
carrier. -/
abbrev FiniteResidualStepObligation :=
  Σ node : FiniteTerminalResidualNode,
    ActiveFirstPassageStep node.active

/-- Every possible finishing local Bellman check. -/
abbrev FiniteResidualFinishObligation :=
  Σ node : FiniteTerminalResidualNode,
    ActiveFirstPassageFinish node.active

/-- The residual-node carrier is literally finite. -/
theorem finite_residualNodeObligations :
    (Set.univ : Set FiniteTerminalResidualNode).Finite :=
  Set.finite_univ

/-- The complete node/non-finishing-edge obligation carrier is finite. -/
theorem finite_residualStepObligations :
    (Set.univ : Set FiniteResidualStepObligation).Finite :=
  Set.finite_univ

/-- The complete node/finishing-edge obligation carrier is finite. -/
theorem finite_residualFinishObligations :
    (Set.univ : Set FiniteResidualFinishObligation).Finite :=
  Set.finite_univ

/-! ## Reachability covers and symbolic gap entries -/

/-- A supplied finite cover of every genuinely reachable terminal state.
`univ` is always valid; a sharper exact reachability analysis may replace it
without changing the downstream theorem. -/
structure FiniteTerminalReachabilityCover where
  states : Finset FiniteTerminalInterface
  complete :
    ∀ state : FiniteTerminalInterface,
      DivergentPairedReachable
          state.shift.1
          state.leftCurrent state.rightCurrent →
        state ∈ states

/-- Canonical finite cover requiring no reachability decision procedure. -/
def universalTerminalReachabilityCover :
    FiniteTerminalReachabilityCover where
  states := Finset.univ
  complete := by simp

/-- The exact reachability-pruned terminal carrier.  This is a finite set
because the ambient interface is finite; no decision procedure for unbounded
paths or depth cutoff is used in its mathematical definition. -/
noncomputable def reachableTerminalStates :
    Finset FiniteTerminalInterface := by
  classical
  exact Finset.univ.filter
    (fun state =>
      DivergentPairedReachable
        state.shift.1
        state.leftCurrent state.rightCurrent)

@[simp] theorem mem_reachableTerminalStates_iff
    (state : FiniteTerminalInterface) :
    state ∈ reachableTerminalStates ↔
      DivergentPairedReachable
        state.shift.1
        state.leftCurrent state.rightCurrent := by
  classical
  simp [reachableTerminalStates]

/-- The canonical sharp cover contains exactly, rather than merely all,
coarsely reachable terminal states. -/
noncomputable def reachableTerminalReachabilityCover :
    FiniteTerminalReachabilityCover where
  states := reachableTerminalStates
  complete := by
    intro state reachable
    exact (mem_reachableTerminalStates_iff state).2 reachable

/-- The finite subtype of states retained by one reachability cover. -/
abbrev CoveredTerminalState
    (cover : FiniteTerminalReachabilityCover) :=
  {state : FiniteTerminalInterface // state ∈ cover.states}

/-- The covered terminal obligation carrier is finite. -/
theorem finite_coveredTerminalStates
    (cover : FiniteTerminalReachabilityCover) :
    (Set.univ : Set (CoveredTerminalState cover)).Finite :=
  Set.finite_univ

/-- The exact strict inequality required at one terminal state for a supplied
six-support direction.  Inconsistent colour/side tags create no obligation. -/
def TerminalHexGapWith
    (direction : Fin 6)
    (state : FiniteTerminalInterface) : Prop :=
  match state.exhausted with
  | .both =>
      state.leftCurrent = f0WindowClass →
      state.rightCurrent = f0WindowClass →
        capComponentSupportBound f0WindowClass
            direction <
          -capComponentSupportBound f0WindowClass
              (oppositeHexDirection direction) +
            capHexSupport direction
              (capInternalProjection state.shift.1)
  | .left =>
      state.leftCurrent = f0WindowClass →
        capComponentSupportBound f0WindowClass
            direction <
          -capComponentSupportBound state.rightCurrent
              (oppositeHexDirection direction) +
            capHexSupport direction
              (capInternalProjection state.shift.1)
  | .right =>
      state.rightCurrent = f0WindowClass →
        capComponentSupportBound f0WindowClass
              direction +
            capHexSupport direction
              (capInternalProjection state.shift.1) <
          -capComponentSupportBound state.leftCurrent
            (oppositeHexDirection direction)

/-- The gap selected by a complete finite direction table. -/
def TerminalHexGapAt
    (direction :
      FiniteTerminalShift → ExhaustedSide → Fin 6)
    (state : FiniteTerminalInterface) : Prop :=
  TerminalHexGapWith
    (direction state.shift state.exhausted) state

/-- A symbolic finite table: exact directions plus proofs of the exact gap at
every member of a finite reachability cover. -/
structure FiniteTerminalHexGapTableCertificate where
  cover : FiniteTerminalReachabilityCover
  direction :
    FiniteTerminalShift → ExhaustedSide → Fin 6
  gap_at :
    ∀ state : FiniteTerminalInterface,
      state ∈ cover.states →
        TerminalHexGapAt direction state

/-- Exact semantic obligation for one global finite direction table, pruned
to coarsely reachable terminal states. -/
def ReachableTerminalHexGapTableProperty
    (direction :
      FiniteTerminalShift → ExhaustedSide → Fin 6) : Prop :=
  ∀ state : FiniteTerminalInterface,
    DivergentPairedReachable
        state.shift.1
        state.leftCurrent state.rightCurrent →
      TerminalHexGapAt direction state

/-- Existence of a certificate is exactly existence of a global direction
table satisfying the reachable-state gaps.  Extra states in an arbitrary
cover add no mathematical strength. -/
theorem nonempty_hexGapTableCertificate_iff :
    Nonempty FiniteTerminalHexGapTableCertificate ↔
      ∃ direction :
          FiniteTerminalShift → ExhaustedSide → Fin 6,
        ReachableTerminalHexGapTableProperty direction := by
  constructor
  · rintro ⟨table⟩
    refine ⟨table.direction, ?_⟩
    intro state reachable
    exact table.gap_at state
      (table.cover.complete state reachable)
  · rintro ⟨direction, gaps⟩
    refine ⟨{
      cover := reachableTerminalReachabilityCover
      direction := direction
      gap_at := ?_ }⟩
    intro state membership
    exact gaps state
      ((mem_reachableTerminalStates_iff state).1 membership)

/-- One direction works for one shift/side key precisely when it closes all
reachable colour states sharing that key.  This coherence clause matters:
choosing a direction independently for each full state would not define the
single residual invariant propagated along its finite automaton. -/
def ReachableTerminalHexDirectionWorks
    (shift : FiniteTerminalShift)
    (side : ExhaustedSide)
    (direction : Fin 6) : Prop :=
  ∀ state : FiniteTerminalInterface,
    DivergentPairedReachable
        state.shift.1
        state.leftCurrent state.rightCurrent →
    state.shift = shift →
    state.exhausted = side →
      TerminalHexGapWith direction state

/-- The remaining finite choice problem: for each finite shift/side key,
choose one of six exact normals that works for every reachable colour state
at that key. -/
def ReachableTerminalHexDirectionChoice : Prop :=
  ∀ (shift : FiniteTerminalShift) (side : ExhaustedSide),
    ∃ direction : Fin 6,
      ReachableTerminalHexDirectionWorks
        shift side direction

theorem exists_reachableGapTable_iff_directionChoice :
    (∃ direction :
        FiniteTerminalShift → ExhaustedSide → Fin 6,
      ReachableTerminalHexGapTableProperty direction) ↔
      ReachableTerminalHexDirectionChoice := by
  constructor
  · rintro ⟨direction, gaps⟩ shift side
    refine ⟨direction shift side, ?_⟩
    intro state reachable shift_eq side_eq
    have gap := gaps state reachable
    simpa [TerminalHexGapAt, shift_eq, side_eq] using gap
  · intro choices
    classical
    choose direction works using choices
    refine ⟨direction, ?_⟩
    intro state reachable
    have gap :=
      works state.shift state.exhausted
        state reachable rfl rfl
    simpa [TerminalHexGapAt] using gap

theorem nonempty_hexGapTableCertificate_iff_directionChoice :
    Nonempty FiniteTerminalHexGapTableCertificate ↔
      ReachableTerminalHexDirectionChoice := by
  rw [nonempty_hexGapTableCertificate_iff,
    exists_reachableGapTable_iff_directionChoice]

/-- Constructor using the canonical universal finite cover. -/
def FiniteTerminalHexGapTableCertificate.ofUniversal
    (direction :
      FiniteTerminalShift → ExhaustedSide → Fin 6)
    (gap_at :
      ∀ state : FiniteTerminalInterface,
        TerminalHexGapAt direction state) :
    FiniteTerminalHexGapTableCertificate where
  cover := universalTerminalReachabilityCover
  direction := direction
  gap_at := by
    intro state membership
    exact gap_at state

/-! ## Why the universal cover must be pruned -/

/-- Zero is a supported finite terminal shift, witnessed exactly by the two
identical depth-zero source triangles. -/
def zeroFiniteTerminalShift : FiniteTerminalShift :=
  ⟨0, by
    refine ⟨
      SynchronouslyReachableShift.zero,
      0, 0,
      f0WindowClass, f0WindowClass,
      f0WindowClass, f0WindowClass,
      .nil f0WindowClass, .nil f0WindowClass, ?_⟩
    obtain ⟨point, point_mem⟩ := sourceT_nonempty
    refine ⟨point, point_mem, point, point_mem, ?_⟩
    simp [windowWordAffine]⟩

/-- The zero-shift, source/source, both-exhausted interface.  It belongs to
the ambient finite interface but need not belong to genuine divergent
first-passage reachability. -/
def zeroBothF0TerminalState : FiniteTerminalInterface where
  shift := zeroFiniteTerminalShift
  leftCurrent := f0WindowClass
  rightCurrent := f0WindowClass
  exhausted := .both

/-- No one of the six support directions can strictly separate the source
triangle from its zero translate.  This exact obstruction is why the
universal ambient cover cannot be used as the certificate table. -/
theorem zeroBothF0TerminalState_no_hexGap
    (direction : Fin 6) :
    ¬ TerminalHexGapWith direction
        zeroBothF0TerminalState := by
  intro gap
  have scalarGap :
      capComponentSupportBound f0WindowClass direction <
        -capComponentSupportBound f0WindowClass
            (oppositeHexDirection direction) +
          capHexSupport direction
            (capInternalProjection (0 : CAPCoeff)) := by
    exact gap rfl rfl
  have separated :=
    sourceT_translate_disjoint_of_hex_gap
      (0 : CAPCoeff) direction scalarGap
  obtain ⟨point, point_mem⟩ :=
    f0SourceTriangle_convexHull_interior_nonempty
  have translated_mem :
      point ∈ internalTranslate (0 : CAPCoeff)
        (interior sourceT) := by
    refine ⟨point, ?_, ?_⟩
    · simpa [sourceT] using point_mem
    · simp
  exact Set.disjoint_left.1 separated
    (by simpa [sourceT] using point_mem)
    translated_mem

/-- Consequently there is no universal-cover hex table, independently of
any unresolved question about divergent reachability of the zero state. -/
theorem no_universalHexGapTable
    (direction :
      FiniteTerminalShift → ExhaustedSide → Fin 6) :
    ¬ (∀ state : FiniteTerminalInterface,
        TerminalHexGapAt direction state) := by
  intro gaps
  have gap := gaps zeroBothF0TerminalState
  exact zeroBothF0TerminalState_no_hexGap
    (direction zeroFiniteTerminalShift .both)
    (by simpa [TerminalHexGapAt,
      zeroBothF0TerminalState] using gap)

/-- A symbolic finite table constructs the semantic hex-gap certificate. -/
def hexGapCertificate_of_table
    (table : FiniteTerminalHexGapTableCertificate) :
    FiniteTerminalHexGapCertificate where
  direction := table.direction
  both_gap state reachable exhausted left_f0 right_f0 := by
    have gap :=
      table.gap_at state
        (table.cover.complete state reachable)
    simp [TerminalHexGapAt, TerminalHexGapWith,
      exhausted] at gap
    simp only [capInternalProjection_apply]
    linarith [gap left_f0 right_f0]
  left_gap state reachable exhausted left_f0 := by
    have gap :=
      table.gap_at state
        (table.cover.complete state reachable)
    simp [TerminalHexGapAt, TerminalHexGapWith,
      exhausted] at gap
    simp only [capInternalProjection_apply]
    linarith [gap left_f0]
  right_gap state reachable exhausted right_f0 := by
    have gap :=
      table.gap_at state
        (table.cover.complete state reachable)
    simp [TerminalHexGapAt, TerminalHexGapWith,
      exhausted] at gap
    simpa only [capInternalProjection_apply] using gap right_f0

/-- The symbolic table closes the terminal no-contact certificate. -/
theorem terminalSetCertificate_of_hexGapTable
    (table : FiniteTerminalHexGapTableCertificate) :
    CAPFWindowFiniteTerminalSetCertificate.FiniteTerminalSetNoContactCertificate :=
  terminalSetCertificate_of_hexGap
    (hexGapCertificate_of_table table)

/-- End-to-end consequence of filling the finite symbolic table. -/
theorem firstReturnBarycentricPacking_of_hexGapTable
    (table : FiniteTerminalHexGapTableCertificate) :
    CAPFWindowFirstReturnTriangleFixedPoint.FirstReturnBarycentricPacking :=
  firstReturnBarycentricPacking_of_hexGap
    (hexGapCertificate_of_table table)

/-! ## Exact normal/cutoff entries and closed edge obligations -/

/-- Normal entry induced by a terminal direction table. -/
def normalEntry
    (direction :
      FiniteTerminalShift → ExhaustedSide → Fin 6)
    (node : FiniteTerminalResidualNode) :
    CAPProjectionPlane →ₗ[ℝ] ℝ :=
  capHexSupportLinear
    (direction node.shift
      (match node.side with
       | .left => .left
       | .right => .right))

/-- Cutoff entry induced by the opposite Bellman support bound. -/
def cutoffEntry
    (direction :
      FiniteTerminalShift → ExhaustedSide → Fin 6)
    (node : FiniteTerminalResidualNode) : ℝ :=
  -capComponentSupportBound node.active
    (oppositeHexDirection
      (direction node.shift
        (match node.side with
         | .left => .left
         | .right => .right)))

/-- All finishing-edge entries are already proved from the CAP source table
and Bellman polyhedra, for every possible direction table. -/
theorem finishEntry_closed
    (direction :
      FiniteTerminalShift → ExhaustedSide → Fin 6)
    (obligation : FiniteResidualFinishObligation)
    (point : CAPProjectionPlane)
    (point_mem : point ∈ interior sourceT) :
    cutoffEntry direction obligation.1 ≤
      normalEntry direction obligation.1
        (edgeAffine obligation.2.1 point) := by
  exact finish_lower_support
    obligation.1 obligation.2
    (direction obligation.1.shift
      (match obligation.1.side with
       | .left => .left
       | .right => .right))
    point point_mem

/-- All non-finishing one-step entries are already proved from the finite
CAP edge Bellman table. -/
theorem stepEntry_closed
    (direction :
      FiniteTerminalShift → ExhaustedSide → Fin 6)
    (obligation : FiniteResidualStepObligation)
    (point : CAPProjectionPlane)
    (point_above :
      cutoffEntry direction
          (residualSuccessor obligation.1 obligation.2) ≤
        normalEntry direction
          (residualSuccessor obligation.1 obligation.2) point) :
    cutoffEntry direction obligation.1 ≤
      normalEntry direction obligation.1
        (edgeAffine obligation.2.1 point) := by
  exact step_lower_support
    obligation.1 obligation.2
    (direction obligation.1.shift
      (match obligation.1.side with
       | .left => .left
       | .right => .right))
    point point_above

end

end EEPRH.HatHull.CAPFWindowFiniteTerminalHexTable
