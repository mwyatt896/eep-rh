import EEPRH.HatHull.CAPFWindowFiniteTerminalPacking

/-!
# First-passage-exact finite terminal packing

The earlier `DivergentPairedReachable` carrier remembers that two paths once
diverged, but permits further transitions after one of the two first-passage
words has already returned to `F0`.  That carrier is therefore a safe coarse
over-approximation, not the exact stopped process used by the packing proof.

This file defines the exact process.  Its `step` constructor requires that
both current colours are still different from `F0`; consequently a branch
cannot move after either first-passage word has exhausted.  We then redo the
full descent argument and prove that the strictly weaker certificate on this
exact carrier still implies all-depth first-return packing.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageTerminalPacking

open Set
open MetaTile
open CAPReturnFourierModule
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPWindowContactScaffold
open CAPFWindowFirstReturn
open CAPFWindowFirstReturnPacking
open CAPFWindowFirstReturnPackingReduction
open CAPFWindowFiniteTerminalPacking
open CAPInternalHierarchyPhase
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Exact stopped reachability -/

/--
Reachability after a genuine first-edge divergence, stopped at the first time
either residual first-passage word reaches `F0`.

The initial constructor consumes the unequal head pair.  A later step is legal
only while *both* current colours remain nonterminal.  Thus `F0` is absorbing
for the paired process by construction.
-/
inductive FirstPassageDivergentReachable :
    CAPCoeff → CAPWindowClass → CAPWindowClass → Prop
  | first
      (leftEdge rightEdge : CAPWindowEdge)
      (sameTarget : edgeTarget leftEdge = edgeTarget rightEdge)
      (different : leftEdge ≠ rightEdge) :
      FirstPassageDivergentReachable
        (descendShift 0 leftEdge rightEdge)
        (edgeSource leftEdge)
        (edgeSource rightEdge)
  | step
      {shift : CAPCoeff}
      {leftCurrent rightCurrent : CAPWindowClass}
      (reachable :
        FirstPassageDivergentReachable
          shift leftCurrent rightCurrent)
      (left_not_terminal : leftCurrent ≠ f0WindowClass)
      (right_not_terminal : rightCurrent ≠ f0WindowClass)
      (leftEdge : IncomingEdge leftCurrent)
      (rightEdge : IncomingEdge rightCurrent) :
      FirstPassageDivergentReachable
        (descendShift shift leftEdge.1 rightEdge.1)
        (edgeSource leftEdge.1)
        (edgeSource rightEdge.1)

/-- Exact stopped reachability is a subrelation of the earlier coarse carrier. -/
theorem divergentPairedReachable_of_firstPassage
    {shift : CAPCoeff}
    {leftCurrent rightCurrent : CAPWindowClass}
    (reachable :
      FirstPassageDivergentReachable
        shift leftCurrent rightCurrent) :
    DivergentPairedReachable
      shift leftCurrent rightCurrent := by
  induction reachable with
  | first leftEdge rightEdge sameTarget different =>
      exact DivergentPairedReachable.first
        leftEdge rightEdge sameTarget different
  | @step shift leftCurrent rightCurrent reachable
      left_not_terminal right_not_terminal
      leftEdge rightEdge inductionHypothesis =>
      exact DivergentPairedReachable.step
        inductionHypothesis leftEdge rightEdge

/-- Every exact stopped shift is synchronously reachable. -/
theorem synchronouslyReachable_of_firstPassage
    {shift : CAPCoeff}
    {leftCurrent rightCurrent : CAPWindowClass}
    (reachable :
      FirstPassageDivergentReachable
        shift leftCurrent rightCurrent) :
    CAPFWindowSynchronousContactFinite.SynchronouslyReachableShift shift :=
  synchronouslyReachable_of_divergentPairedReachable
    (divergentPairedReachable_of_firstPassage reachable)

/--
The exact certificate checks only genuinely stopped first-passage states.
It is strictly no stronger than the earlier coarse certificate.
-/
def FirstPassageTerminalNoInteriorOverlapCertificate : Prop :=
  ∀ state : FiniteTerminalInterface,
    FirstPassageDivergentReachable
        state.shift.1 state.leftCurrent state.rightCurrent →
      ¬ FiniteTerminalInteriorContact state

theorem firstPassageCertificate_of_coarseCertificate
    (certificate : FiniteTerminalNoInteriorOverlapCertificate) :
    FirstPassageTerminalNoInteriorOverlapCertificate := by
  intro state reachable
  exact certificate state
    (divergentPairedReachable_of_firstPassage reachable)

/-! ## Exact terminal construction -/

theorem exists_firstPassage_both_terminalInterface_of_overlap
    {shift : CAPCoeff}
    (reachable :
      FirstPassageDivergentReachable
        shift f0WindowClass f0WindowClass)
    (overlap : SourceTriangleInteriorOverlap shift) :
    ∃ state : FiniteTerminalInterface,
      FirstPassageDivergentReachable
        state.shift.1 state.leftCurrent state.rightCurrent ∧
      FiniteTerminalInteriorContact state := by
  have supported :
      CAPFWindowAsynchronousContactFinite.FiniteWordSupportedReachableShift
        shift := by
    refine ⟨
      synchronouslyReachable_of_firstPassage reachable,
      0, 0,
      f0WindowClass, f0WindowClass,
      f0WindowClass, f0WindowClass,
      .nil f0WindowClass, .nil f0WindowClass,
      arbitraryFiniteWordTriangleOverlap_of_interior overlap⟩
  let state : FiniteTerminalInterface :=
    { shift := ⟨shift, supported⟩
      leftCurrent := f0WindowClass
      rightCurrent := f0WindowClass
      exhausted := .both }
  exact ⟨state, reachable, rfl, rfl, overlap⟩

theorem exists_firstPassage_left_terminalInterface_of_overlap
    {shift : CAPCoeff}
    {rightDepth : ℕ}
    {rightInitial : CAPWindowClass}
    (right : CAPF0FirstPassageWord rightDepth rightInitial)
    (reachable :
      FirstPassageDivergentReachable
        shift f0WindowClass rightInitial)
    (overlap :
      ArbitraryFiniteWordTriangleInteriorOverlap
        shift (.nil f0WindowClass) right.toFiniteWord) :
    ∃ state : FiniteTerminalInterface,
      FirstPassageDivergentReachable
        state.shift.1 state.leftCurrent state.rightCurrent ∧
      FiniteTerminalInteriorContact state := by
  have supported :
      CAPFWindowAsynchronousContactFinite.FiniteWordSupportedReachableShift
        shift := by
    refine ⟨
      synchronouslyReachable_of_firstPassage reachable,
      0, rightDepth,
      f0WindowClass, rightInitial,
      f0WindowClass, f0WindowClass,
      .nil f0WindowClass, right.toFiniteWord,
      arbitraryFiniteWordTriangleOverlap_of_interior overlap⟩
  let state : FiniteTerminalInterface :=
    { shift := ⟨shift, supported⟩
      leftCurrent := f0WindowClass
      rightCurrent := rightInitial
      exhausted := .left }
  exact ⟨state, reachable, rfl, ⟨rightDepth, right, overlap⟩⟩

theorem exists_firstPassage_right_terminalInterface_of_overlap
    {shift : CAPCoeff}
    {leftDepth : ℕ}
    {leftInitial : CAPWindowClass}
    (left : CAPF0FirstPassageWord leftDepth leftInitial)
    (reachable :
      FirstPassageDivergentReachable
        shift leftInitial f0WindowClass)
    (overlap :
      ArbitraryFiniteWordTriangleInteriorOverlap
        shift left.toFiniteWord (.nil f0WindowClass)) :
    ∃ state : FiniteTerminalInterface,
      FirstPassageDivergentReachable
        state.shift.1 state.leftCurrent state.rightCurrent ∧
      FiniteTerminalInteriorContact state := by
  have supported :
      CAPFWindowAsynchronousContactFinite.FiniteWordSupportedReachableShift
        shift := by
    refine ⟨
      synchronouslyReachable_of_firstPassage reachable,
      leftDepth, 0,
      leftInitial, f0WindowClass,
      f0WindowClass, f0WindowClass,
      left.toFiniteWord, .nil f0WindowClass,
      arbitraryFiniteWordTriangleOverlap_of_interior overlap⟩
  let state : FiniteTerminalInterface :=
    { shift := ⟨shift, supported⟩
      leftCurrent := leftInitial
      rightCurrent := f0WindowClass
      exhausted := .right }
  exact ⟨state, reachable, rfl, ⟨leftDepth, left, overlap⟩⟩

/-! ## Descent along actual first-passage words -/

/--
With both residual words still live, exact stopped reachability follows the
authenticated words until the first exhaustion and then produces precisely
one finite terminal-interface state.
-/
theorem firstPassageInteriorOverlap_reduces
    {leftDepth : ℕ}
    {leftInitial : CAPWindowClass}
    (left : CAPF0FirstPassageWord leftDepth leftInitial)
    (left_live : leftInitial ≠ f0WindowClass) :
    ∀ {rightDepth : ℕ}
      {rightInitial : CAPWindowClass}
      (right : CAPF0FirstPassageWord rightDepth rightInitial)
      (right_live : rightInitial ≠ f0WindowClass)
      {shift : CAPCoeff}
      (reachable :
        FirstPassageDivergentReachable
          shift leftInitial rightInitial),
      ArbitraryFiniteWordTriangleInteriorOverlap
          shift left.toFiniteWord right.toFiniteWord →
        ∃ state : FiniteTerminalInterface,
          FirstPassageDivergentReachable
            state.shift.1 state.leftCurrent state.rightCurrent ∧
          FiniteTerminalInteriorContact state := by
  induction left with
  | @finish leftInitial leftEdge leftTarget leftSource =>
      intro rightDepth rightInitial right right_live shift
        reachable overlap
      cases right with
      | finish rightEdge rightTarget rightSource =>
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              shift leftEdge rightEdge
              leftTarget leftSource rightTarget rightSource
              (.nil f0WindowClass) (.nil f0WindowClass) overlap
          have nextReach :
              FirstPassageDivergentReachable
                (descendShift shift leftEdge rightEdge)
                f0WindowClass f0WindowClass := by
            simpa only [leftSource, rightSource] using
              FirstPassageDivergentReachable.step
                reachable left_live right_live
                (⟨leftEdge, leftTarget⟩ : IncomingEdge leftInitial)
                (⟨rightEdge, rightTarget⟩ : IncomingEdge rightInitial)
          exact
            exists_firstPassage_both_terminalInterface_of_overlap
              nextReach tailOverlap
      | @step rightTailDepth _ rightNext
          rightEdge rightTarget rightSource rightNextNe rightTail =>
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              shift leftEdge rightEdge
              leftTarget leftSource rightTarget rightSource
              (.nil f0WindowClass) rightTail.toFiniteWord overlap
          have nextReach :
              FirstPassageDivergentReachable
                (descendShift shift leftEdge rightEdge)
                f0WindowClass rightNext := by
            simpa only [leftSource, rightSource] using
              FirstPassageDivergentReachable.step
                reachable left_live right_live
                (⟨leftEdge, leftTarget⟩ : IncomingEdge leftInitial)
                (⟨rightEdge, rightTarget⟩ : IncomingEdge rightInitial)
          exact
            exists_firstPassage_left_terminalInterface_of_overlap
              rightTail nextReach tailOverlap
  | @step leftTailDepth leftInitial leftNext
      leftEdge leftTarget leftSource leftNextNe
      leftTail inductionHypothesis =>
      intro rightDepth rightInitial right right_live shift
        reachable overlap
      cases right with
      | finish rightEdge rightTarget rightSource =>
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              shift leftEdge rightEdge
              leftTarget leftSource rightTarget rightSource
              leftTail.toFiniteWord (.nil f0WindowClass) overlap
          have nextReach :
              FirstPassageDivergentReachable
                (descendShift shift leftEdge rightEdge)
                leftNext f0WindowClass := by
            simpa only [leftSource, rightSource] using
              FirstPassageDivergentReachable.step
                reachable left_live right_live
                (⟨leftEdge, leftTarget⟩ : IncomingEdge leftInitial)
                (⟨rightEdge, rightTarget⟩ : IncomingEdge rightInitial)
          exact
            exists_firstPassage_right_terminalInterface_of_overlap
              leftTail nextReach tailOverlap
      | @step rightTailDepth _ rightNext
          rightEdge rightTarget rightSource rightNextNe rightTail =>
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              shift leftEdge rightEdge
              leftTarget leftSource rightTarget rightSource
              leftTail.toFiniteWord rightTail.toFiniteWord overlap
          have nextReach :
              FirstPassageDivergentReachable
                (descendShift shift leftEdge rightEdge)
                leftNext rightNext := by
            simpa only [leftSource, rightSource] using
              FirstPassageDivergentReachable.step
                reachable left_live right_live
                (⟨leftEdge, leftTarget⟩ : IncomingEdge leftInitial)
                (⟨rightEdge, rightTarget⟩ : IncomingEdge rightInitial)
          exact
            inductionHypothesis leftNextNe
              rightTail rightNextNe nextReach tailOverlap

/--
Different first edges of two genuine first-passage words descend to an exact
stopped terminal state.  No state after exhaustion is admitted.
-/
theorem firstDivergentInteriorOverlap_has_firstPassageTerminalInterface
    {leftDepth rightDepth : ℕ}
    {initial : CAPWindowClass}
    (left : CAPF0FirstPassageWord leftDepth initial)
    (right : CAPF0FirstPassageWord rightDepth initial)
    (different :
      firstPassageHeadEdge left ≠ firstPassageHeadEdge right)
    (overlap :
      ArbitraryFiniteWordTriangleInteriorOverlap
        0 left.toFiniteWord right.toFiniteWord) :
    ∃ state : FiniteTerminalInterface,
      FirstPassageDivergentReachable
        state.shift.1 state.leftCurrent state.rightCurrent ∧
      FiniteTerminalInteriorContact state := by
  cases left with
  | finish leftEdge leftTarget leftSource =>
      cases right with
      | finish rightEdge rightTarget rightSource =>
          change leftEdge ≠ rightEdge at different
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              0 leftEdge rightEdge leftTarget leftSource
              rightTarget rightSource
              (.nil f0WindowClass) (.nil f0WindowClass) overlap
          have firstReach :
              FirstPassageDivergentReachable
                (descendShift 0 leftEdge rightEdge)
                f0WindowClass f0WindowClass := by
            simpa only [leftSource, rightSource] using
              FirstPassageDivergentReachable.first
                leftEdge rightEdge
                (leftTarget.trans rightTarget.symm) different
          exact
            exists_firstPassage_both_terminalInterface_of_overlap
              firstReach tailOverlap
      | @step rightTailDepth _ rightNext
          rightEdge rightTarget rightSource rightNextNe rightTail =>
          change leftEdge ≠ rightEdge at different
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              0 leftEdge rightEdge leftTarget leftSource
              rightTarget rightSource
              (.nil f0WindowClass) rightTail.toFiniteWord overlap
          have firstReach :
              FirstPassageDivergentReachable
                (descendShift 0 leftEdge rightEdge)
                f0WindowClass rightNext := by
            simpa only [leftSource, rightSource] using
              FirstPassageDivergentReachable.first
                leftEdge rightEdge
                (leftTarget.trans rightTarget.symm) different
          exact
            exists_firstPassage_left_terminalInterface_of_overlap
              rightTail firstReach tailOverlap
  | @step leftTailDepth _ leftNext
      leftEdge leftTarget leftSource leftNextNe leftTail =>
      cases right with
      | finish rightEdge rightTarget rightSource =>
          change leftEdge ≠ rightEdge at different
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              0 leftEdge rightEdge leftTarget leftSource
              rightTarget rightSource
              leftTail.toFiniteWord (.nil f0WindowClass) overlap
          have firstReach :
              FirstPassageDivergentReachable
                (descendShift 0 leftEdge rightEdge)
                leftNext f0WindowClass := by
            simpa only [leftSource, rightSource] using
              FirstPassageDivergentReachable.first
                leftEdge rightEdge
                (leftTarget.trans rightTarget.symm) different
          exact
            exists_firstPassage_right_terminalInterface_of_overlap
              leftTail firstReach tailOverlap
      | @step rightTailDepth _ rightNext
          rightEdge rightTarget rightSource rightNextNe rightTail =>
          change leftEdge ≠ rightEdge at different
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              0 leftEdge rightEdge leftTarget leftSource
              rightTarget rightSource
              leftTail.toFiniteWord rightTail.toFiniteWord overlap
          have firstReach :
              FirstPassageDivergentReachable
                (descendShift 0 leftEdge rightEdge)
                leftNext rightNext := by
            simpa only [leftSource, rightSource] using
              FirstPassageDivergentReachable.first
                leftEdge rightEdge
                (leftTarget.trans rightTarget.symm) different
          exact
            firstPassageInteriorOverlap_reduces
              leftTail leftNextNe rightTail rightNextNe
              firstReach tailOverlap

/-! ## Weakened exact certificate implies all-depth packing -/

theorem firstDivergentEdgeLowerL1Packing_of_firstPassageCertificate
    (certificate :
      FirstPassageTerminalNoInteriorOverlapCertificate) :
    FirstDivergentEdgeLowerL1Packing := by
  intro leftDepth rightDepth initial left right different
  by_contra packingFailure
  have strictFailure :
      finiteWordLowerL1 left.toFiniteWord right.toFiniteWord <
        etaConjReal ^ leftDepth + etaConjReal ^ rightDepth :=
    lt_of_not_ge packingFailure
  have overlap :=
    interiorOverlap_of_finiteWordLowerL1_failure
      left.toFiniteWord right.toFiniteWord strictFailure
  rcases
      firstDivergentInteriorOverlap_has_firstPassageTerminalInterface
        left right different overlap with
    ⟨state, reachable, contact⟩
  exact (certificate state reachable) contact

/-- End-to-end sharp theorem using only exact stopped terminal states. -/
theorem firstReturnBarycentricPacking_of_firstPassageCertificate
    (certificate :
      FirstPassageTerminalNoInteriorOverlapCertificate) :
    CAPFWindowFirstReturnTriangleFixedPoint.FirstReturnBarycentricPacking :=
  firstReturnBarycentricPacking_of_firstDivergentEdge
    (firstDivergentEdgeLowerL1Packing_of_firstPassageCertificate
      certificate)

end

end EEPRH.HatHull.CAPFWindowFirstPassageTerminalPacking
