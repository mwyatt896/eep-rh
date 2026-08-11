import EEPRH.HatHull.CAPFWindowAsynchronousContactFinite
import EEPRH.HatHull.CAPFWindowFirstReturnPackingReduction

/-!
# Finite terminal interface for first-return triangle packing

This file turns the synchronous/asynchronous coefficient bounds into the
finite interface needed by the first-return packing proof.

The key geometric bridge is sharp, rather than one-directional: failure of
the normalized `L¹` packing inequality constructs an explicit common interior
point of the two finite-word triangle cylinders.  Paired descent can then
carry that interior contact to a finite terminal state.
-/

namespace EEPRH.HatHull.CAPFWindowFiniteTerminalPacking

open Set
open MetaTile
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPWindowContactScaffold
open CAPFWindowTriangleVertices
open CAPFWindowTriangleUpperBound
open CAPFWindowTriangleReturnCover
open CAPFWindowFirstReturn
open CAPFWindowFirstReturnTopology
open CAPFWindowFirstReturnTriangleFixedPoint
open CAPFWindowFirstReturnPacking
open CAPFWindowFirstReturnPackingReduction
open CAPFWindowSynchronousContactFinite
open CAPFWindowAsynchronousContactFinite
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Sharp finite-word barycentric geometry -/

/-- Every typed finite-word homothety acts diagonally in source barycentric
coordinates. -/
theorem f0SourceAffineBasis_coord_windowWordAffine
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (index : Fin 3)
    (word :
      CAPWindowFiniteWord depth initial terminal)
    (point : CAPProjectionPlane) :
    f0SourceAffineBasis.coord index
        (windowWordAffine word point) =
      etaConjReal ^ depth *
          f0SourceAffineBasis.coord index point +
        finiteWordBarycentricLower index word := by
  rw [windowWordAffine_eq_code,
    f0SourceAffineBasis_coord_eq,
    f0SourceAffineBasis_coord_eq]
  simp only [f0TriangleSupport_add,
    f0TriangleSupport_smul]
  unfold finiteWordBarycentricLower
  field_simp [f0VertexDeterminant_ne_zero]
  ring

/-- The lower barycentric mass of an arbitrary finite word is exactly the
mass missing from its contracted source triangle. -/
theorem sum_finiteWordBarycentricLower
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal) :
    ∑ index : Fin 3,
        finiteWordBarycentricLower index word =
      1 - etaConjReal ^ depth := by
  have imageSum :=
    f0SourceAffineBasis.sum_coord_apply_eq_one
      (windowWordAffine word leftVertex)
  have sourceSum :=
    f0SourceAffineBasis.sum_coord_apply_eq_one
      leftVertex
  have coordinateIdentity :
      ∀ index : Fin 3,
        finiteWordBarycentricLower index word =
          f0SourceAffineBasis.coord index
              (windowWordAffine word leftVertex) -
            etaConjReal ^ depth *
              f0SourceAffineBasis.coord index
                leftVertex := by
    intro index
    rw [f0SourceAffineBasis_coord_windowWordAffine]
    ring
  simp_rw [coordinateIdentity]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    imageSum, sourceSum]
  ring

private theorem two_mul_max_eq
    (left right : ℝ) :
    2 * max left right =
      left + right + |left - right| := by
  rcases le_total left right with h | h
  · rw [max_eq_right h,
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h,
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Exact max/L¹ ledger for arbitrary typed words with the same initial
component. -/
theorem two_mul_sum_max_finiteWordBarycentricLower
    {leftDepth rightDepth : ℕ}
    {initial leftTerminal rightTerminal : CAPWindowClass}
    (left :
      CAPWindowFiniteWord leftDepth
        initial leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth
        initial rightTerminal) :
    2 *
        (∑ index : Fin 3,
          max
            (finiteWordBarycentricLower index left)
            (finiteWordBarycentricLower index right)) =
      2 -
        (etaConjReal ^ leftDepth +
          etaConjReal ^ rightDepth) +
        finiteWordLowerL1 left right := by
  rw [Finset.mul_sum]
  simp_rw [two_mul_max_eq]
  rw [Finset.sum_add_distrib,
    Finset.sum_add_distrib,
    sum_finiteWordBarycentricLower,
    sum_finiteWordBarycentricLower]
  unfold finiteWordLowerL1
  ring

theorem sum_max_finiteWordLower_lt_one_of_packing_failure
    {leftDepth rightDepth : ℕ}
    {initial leftTerminal rightTerminal : CAPWindowClass}
    (left :
      CAPWindowFiniteWord leftDepth
        initial leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth
        initial rightTerminal)
    (failure :
      finiteWordLowerL1 left right <
        etaConjReal ^ leftDepth +
          etaConjReal ^ rightDepth) :
    (∑ index : Fin 3,
      max
        (finiteWordBarycentricLower index left)
        (finiteWordBarycentricLower index right)) < 1 := by
  have ledger :=
    two_mul_sum_max_finiteWordBarycentricLower
      left right
  nlinarith

/-- Interior overlap uses source points in the open source triangle. -/
def ArbitraryFiniteWordTriangleInteriorOverlap
    {leftDepth rightDepth : ℕ}
    {leftInitial rightInitial
      leftTerminal rightTerminal : CAPWindowClass}
    (shift : CAPCoeff)
    (left :
      CAPWindowFiniteWord leftDepth
        leftInitial leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth
        rightInitial rightTerminal) : Prop :=
  ∃ leftPoint ∈ interior sourceT,
    ∃ rightPoint ∈ interior sourceT,
      windowWordAffine left leftPoint =
        windowWordAffine right rightPoint +
          capInternalProjection shift

/-- Barycentric weights of a canonical common point whenever the two lower
vectors leave positive slack. -/
def meetingWeights
    {leftDepth rightDepth : ℕ}
    {initial leftTerminal rightTerminal : CAPWindowClass}
    (left :
      CAPWindowFiniteWord leftDepth
        initial leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth
        initial rightTerminal)
    (index : Fin 3) : ℝ :=
  max
      (finiteWordBarycentricLower index left)
      (finiteWordBarycentricLower index right) +
    (1 -
      ∑ candidate : Fin 3,
        max
          (finiteWordBarycentricLower candidate left)
          (finiteWordBarycentricLower candidate right)) / 3

theorem sum_meetingWeights
    {leftDepth rightDepth : ℕ}
    {initial leftTerminal rightTerminal : CAPWindowClass}
    (left :
      CAPWindowFiniteWord leftDepth
        initial leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth
        initial rightTerminal) :
    ∑ index : Fin 3, meetingWeights left right index = 1 := by
  unfold meetingWeights
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  ring

theorem finiteWordBarycentricLower_lt_meetingWeights_left
    {leftDepth rightDepth : ℕ}
    {initial leftTerminal rightTerminal : CAPWindowClass}
    (left :
      CAPWindowFiniteWord leftDepth
        initial leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth
        initial rightTerminal)
    (slack :
      (∑ index : Fin 3,
        max
          (finiteWordBarycentricLower index left)
          (finiteWordBarycentricLower index right)) < 1)
    (index : Fin 3) :
    finiteWordBarycentricLower index left <
      meetingWeights left right index := by
  unfold meetingWeights
  have hmax :
      finiteWordBarycentricLower index left ≤
        max
          (finiteWordBarycentricLower index left)
          (finiteWordBarycentricLower index right) :=
    le_max_left _ _
  linarith

theorem finiteWordBarycentricLower_lt_meetingWeights_right
    {leftDepth rightDepth : ℕ}
    {initial leftTerminal rightTerminal : CAPWindowClass}
    (left :
      CAPWindowFiniteWord leftDepth
        initial leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth
        initial rightTerminal)
    (slack :
      (∑ index : Fin 3,
        max
          (finiteWordBarycentricLower index left)
          (finiteWordBarycentricLower index right)) < 1)
    (index : Fin 3) :
    finiteWordBarycentricLower index right <
      meetingWeights left right index := by
  unfold meetingWeights
  have hmax :
      finiteWordBarycentricLower index right ≤
        max
          (finiteWordBarycentricLower index left)
          (finiteWordBarycentricLower index right) :=
    le_max_right _ _
  linarith

/-- Pull target barycentric weights back through one finite-word homothety. -/
def sourceWeights
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal)
    (targetWeights : Fin 3 → ℝ)
    (index : Fin 3) : ℝ :=
  (targetWeights index -
      finiteWordBarycentricLower index word) /
    etaConjReal ^ depth

theorem sum_sourceWeights
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal)
    (targetWeights : Fin 3 → ℝ)
    (targetSum : ∑ index, targetWeights index = 1) :
    ∑ index, sourceWeights word targetWeights index = 1 := by
  unfold sourceWeights
  rw [← Finset.sum_div]
  simp only [Finset.sum_sub_distrib,
    targetSum, sum_finiteWordBarycentricLower]
  have scaleNe : etaConjReal ^ depth ≠ 0 :=
    ne_of_gt (pow_pos etaConjReal_pos depth)
  field_simp [scaleNe]
  ring

theorem sourceWeights_pos
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal)
    (targetWeights : Fin 3 → ℝ)
    (dominates :
      ∀ index,
        finiteWordBarycentricLower index word <
          targetWeights index)
    (index : Fin 3) :
    0 < sourceWeights word targetWeights index := by
  unfold sourceWeights
  exact div_pos (sub_pos.mpr (dominates index))
    (pow_pos etaConjReal_pos depth)

/-- The point with prescribed affine-basis weights. -/
def pointOfWeights
    (weights : Fin 3 → ℝ) : CAPProjectionPlane :=
  Finset.univ.affineCombination ℝ
    f0SourceAffineBasis weights

theorem coord_pointOfWeights
    (weights : Fin 3 → ℝ)
    (sumWeights : ∑ index, weights index = 1)
    (index : Fin 3) :
    f0SourceAffineBasis.coord index
        (pointOfWeights weights) =
      weights index := by
  unfold pointOfWeights
  exact
    f0SourceAffineBasis.coord_apply_combination_of_mem
      (Finset.mem_univ index) sumWeights

theorem pointOfWeights_mem_interior_sourceT
    (weights : Fin 3 → ℝ)
    (sumWeights : ∑ index, weights index = 1)
    (weightsPositive : ∀ index, 0 < weights index) :
    pointOfWeights weights ∈ interior sourceT := by
  unfold sourceT
  have vertexRange :
      Set.range f0SourceAffineBasis =
        f0SourceTriangle := by
    change Set.range f0SourceVertexFamily =
      f0SourceTriangle
    exact f0SourceVertexFamily_range
  rw [← vertexRange,
    f0SourceAffineBasis.interior_convexHull]
  intro index
  rw [coord_pointOfWeights weights sumWeights index]
  exact weightsPositive index

/-- Sharp converse to the packing criterion: strict `L¹` failure produces an
explicit common interior point of the two triangle cylinders. -/
theorem interiorOverlap_of_finiteWordLowerL1_failure
    {leftDepth rightDepth : ℕ}
    {initial leftTerminal rightTerminal : CAPWindowClass}
    (left :
      CAPWindowFiniteWord leftDepth
        initial leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth
        initial rightTerminal)
    (failure :
      finiteWordLowerL1 left right <
        etaConjReal ^ leftDepth +
          etaConjReal ^ rightDepth) :
    ArbitraryFiniteWordTriangleInteriorOverlap
      0 left right := by
  let target : Fin 3 → ℝ :=
    meetingWeights left right
  have slack :=
    sum_max_finiteWordLower_lt_one_of_packing_failure
      left right failure
  have targetSum : ∑ index, target index = 1 := by
    exact sum_meetingWeights left right
  let leftWeights : Fin 3 → ℝ :=
    sourceWeights left target
  let rightWeights : Fin 3 → ℝ :=
    sourceWeights right target
  have leftSum : ∑ index, leftWeights index = 1 :=
    sum_sourceWeights left target targetSum
  have rightSum : ∑ index, rightWeights index = 1 :=
    sum_sourceWeights right target targetSum
  have leftPositive : ∀ index, 0 < leftWeights index := by
    intro index
    exact
      sourceWeights_pos left target
        (finiteWordBarycentricLower_lt_meetingWeights_left
          left right slack) index
  have rightPositive : ∀ index, 0 < rightWeights index := by
    intro index
    exact
      sourceWeights_pos right target
        (finiteWordBarycentricLower_lt_meetingWeights_right
          left right slack) index
  let leftPoint := pointOfWeights leftWeights
  let rightPoint := pointOfWeights rightWeights
  refine
    ⟨leftPoint,
      pointOfWeights_mem_interior_sourceT
        leftWeights leftSum leftPositive,
      rightPoint,
      pointOfWeights_mem_interior_sourceT
        rightWeights rightSum rightPositive,
      ?_⟩
  simp only [map_zero, add_zero]
  apply f0SourceAffineBasis.ext_elem
  intro index
  rw [f0SourceAffineBasis_coord_windowWordAffine,
    f0SourceAffineBasis_coord_windowWordAffine,
    coord_pointOfWeights leftWeights leftSum,
    coord_pointOfWeights rightWeights rightSum]
  change
    etaConjReal ^ leftDepth *
          sourceWeights left target index +
        finiteWordBarycentricLower index left =
      etaConjReal ^ rightDepth *
          sourceWeights right target index +
        finiteWordBarycentricLower index right
  unfold sourceWeights
  have leftScaleNe : etaConjReal ^ leftDepth ≠ 0 :=
    ne_of_gt (pow_pos etaConjReal_pos leftDepth)
  have rightScaleNe : etaConjReal ^ rightDepth ≠ 0 :=
    ne_of_gt (pow_pos etaConjReal_pos rightDepth)
  field_simp [leftScaleNe, rightScaleNe]
  ring

/-! ## A genuinely finite terminal interface -/

/-- Interior overlap implies the closed overlap used by the joint Minkowski
bound. -/
theorem arbitraryFiniteWordTriangleOverlap_of_interior
    {leftDepth rightDepth : ℕ}
    {leftInitial rightInitial
      leftTerminal rightTerminal : CAPWindowClass}
    {shift : CAPCoeff}
    {left :
      CAPWindowFiniteWord leftDepth
        leftInitial leftTerminal}
    {right :
      CAPWindowFiniteWord rightDepth
        rightInitial rightTerminal}
    (overlap :
      ArbitraryFiniteWordTriangleInteriorOverlap
        shift left right) :
    ArbitraryFiniteWordTriangleOverlap
      shift left right := by
  rcases overlap with
    ⟨leftPoint, leftMembership,
      rightPoint, rightMembership, pointEquation⟩
  exact
    ⟨leftPoint, interior_subset leftMembership,
      rightPoint, interior_subset rightMembership,
      pointEquation⟩

/-- Reachability after the first unequal pair of occurrence edges has already
been consumed.  The two current colours are retained, so terminal states do
not forget which residual first-passage language is active. -/
inductive DivergentPairedReachable :
    CAPCoeff →
      CAPWindowClass → CAPWindowClass → Prop
  | first
      (leftEdge rightEdge : CAPWindowEdge)
      (sameTarget :
        edgeTarget leftEdge = edgeTarget rightEdge)
      (different : leftEdge ≠ rightEdge) :
      DivergentPairedReachable
        (descendShift 0 leftEdge rightEdge)
        (edgeSource leftEdge)
        (edgeSource rightEdge)
  | step
      {shift : CAPCoeff}
      {leftCurrent rightCurrent : CAPWindowClass}
      (reachable :
        DivergentPairedReachable
          shift leftCurrent rightCurrent)
      (leftEdge : IncomingEdge leftCurrent)
      (rightEdge : IncomingEdge rightCurrent) :
      DivergentPairedReachable
        (descendShift shift leftEdge.1 rightEdge.1)
        (edgeSource leftEdge.1)
        (edgeSource rightEdge.1)

theorem synchronouslyReachable_of_divergentPairedReachable
    {shift : CAPCoeff}
    {leftCurrent rightCurrent : CAPWindowClass}
    (reachable :
      DivergentPairedReachable
        shift leftCurrent rightCurrent) :
    SynchronouslyReachableShift shift := by
  induction reachable with
  | first leftEdge rightEdge sameTarget different =>
      exact
        SynchronouslyReachableShift.step
          SynchronouslyReachableShift.zero
          leftEdge rightEdge
  | @step shift leftCurrent rightCurrent reachable
      leftEdge rightEdge inductionHypothesis =>
      exact
        SynchronouslyReachableShift.step
          inductionHypothesis leftEdge.1 rightEdge.1

/-- The finite subtype of all coefficient shifts that can support a stopped
finite-word contact. -/
abbrev FiniteTerminalShift :=
  {shift : CAPCoeff //
    FiniteWordSupportedReachableShift shift}

noncomputable instance finiteTerminalShiftFintype :
    Fintype FiniteTerminalShift :=
  finite_finiteWordSupportedReachableShift.fintype

/-- Which side, if any, exhausted its first-passage word first. -/
inductive ExhaustedSide
  | both
  | left
  | right
  deriving DecidableEq

instance exhaustedSideFintype : Fintype ExhaustedSide where
  elems := {.both, .left, .right}
  complete := by
    intro side
    cases side <;> simp

/--
Actual finite terminal interface:

* one shift from a finite rank-four lattice set;
* the two current Hat window colours;
* which side exhausted.

For a one-sided state, the non-exhausted colour is exactly the state of the
finite nonreturn first-passage automaton.  No residual word is stored.
-/
structure FiniteTerminalInterface where
  shift : FiniteTerminalShift
  leftCurrent : CAPWindowClass
  rightCurrent : CAPWindowClass
  exhausted : ExhaustedSide
  deriving DecidableEq, Fintype

/-- The complete terminal carrier is an actual finite set, not merely a
bounded coefficient projection. -/
theorem terminalInterfaceCarrier_finite :
    (Set.univ : Set FiniteTerminalInterface).Finite :=
  Set.finite_univ

/-- Source/source interior contact at a terminal coefficient. -/
def SourceTriangleInteriorOverlap
    (shift : CAPCoeff) : Prop :=
  ArbitraryFiniteWordTriangleInteriorOverlap
    shift (.nil f0WindowClass) (.nil f0WindowClass)

/-- Source/residual interior contact, summarized only by the active initial
component of the first-passage language. -/
def LeftExhaustedInteriorOverlap
    (shift : CAPCoeff)
    (rightInitial : CAPWindowClass) : Prop :=
  ∃ (rightDepth : ℕ)
    (right :
      CAPF0FirstPassageWord rightDepth rightInitial),
    ArbitraryFiniteWordTriangleInteriorOverlap
      shift (.nil f0WindowClass) right.toFiniteWord

/-- Residual/source version of the one-sided terminal contact. -/
def RightExhaustedInteriorOverlap
    (shift : CAPCoeff)
    (leftInitial : CAPWindowClass) : Prop :=
  ∃ (leftDepth : ℕ)
    (left :
      CAPF0FirstPassageWord leftDepth leftInitial),
    ArbitraryFiniteWordTriangleInteriorOverlap
      shift left.toFiniteWord (.nil f0WindowClass)

/-- State-specific terminal interior contact. -/
def FiniteTerminalInteriorContact
    (state : FiniteTerminalInterface) : Prop :=
  match state.exhausted with
  | .both =>
      state.leftCurrent = f0WindowClass ∧
      state.rightCurrent = f0WindowClass ∧
      SourceTriangleInteriorOverlap state.shift.1
  | .left =>
      state.leftCurrent = f0WindowClass ∧
      LeftExhaustedInteriorOverlap
        state.shift.1 state.rightCurrent
  | .right =>
      state.rightCurrent = f0WindowClass ∧
      RightExhaustedInteriorOverlap
        state.shift.1 state.leftCurrent

/--
The exact finite certificate still required by the packing proof.

It quantifies over the actual finite terminal type.  Only states reachable
after a genuine first-edge divergence are checked.  The residual infinite
language has been collapsed to its finite active component; its geometric
meaning remains the union of all genuine first-passage triangle cylinders
from that component.
-/
def FiniteTerminalNoInteriorOverlapCertificate : Prop :=
  ∀ state : FiniteTerminalInterface,
    DivergentPairedReachable
        state.shift.1
        state.leftCurrent state.rightCurrent →
      ¬ FiniteTerminalInteriorContact state

/-- One affine interior contact descent step. -/
theorem finiteWordInteriorOverlap_descend_cons_cons
    {leftDepth rightDepth : ℕ}
    {leftInitial leftNext leftTerminal
      rightInitial rightNext rightTerminal : CAPWindowClass}
    (shift : CAPCoeff)
    (leftEdge rightEdge : CAPWindowEdge)
    (leftTarget : edgeTarget leftEdge = leftInitial)
    (leftSource : edgeSource leftEdge = leftNext)
    (rightTarget : edgeTarget rightEdge = rightInitial)
    (rightSource : edgeSource rightEdge = rightNext)
    (left :
      CAPWindowFiniteWord leftDepth
        leftNext leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth
        rightNext rightTerminal)
    (overlap :
      ArbitraryFiniteWordTriangleInteriorOverlap
        shift
        (.cons leftEdge leftTarget leftSource left)
        (.cons rightEdge rightTarget rightSource right)) :
    ArbitraryFiniteWordTriangleInteriorOverlap
      (descendShift shift leftEdge rightEdge)
      left right := by
  rcases overlap with
    ⟨leftPoint, leftMembership,
      rightPoint, rightMembership, pointEquation⟩
  exact
    ⟨leftPoint, leftMembership,
      rightPoint, rightMembership,
      affineOverlap_descend
        shift leftEdge rightEdge
        (windowWordAffine left leftPoint)
        (windowWordAffine right rightPoint)
        pointEquation⟩

/-! ## Terminal-state construction -/

theorem exists_both_terminalInterface_of_overlap
    {shift : CAPCoeff}
    (reachable :
      DivergentPairedReachable
        shift f0WindowClass f0WindowClass)
    (overlap : SourceTriangleInteriorOverlap shift) :
    ∃ state : FiniteTerminalInterface,
      DivergentPairedReachable
        state.shift.1
        state.leftCurrent state.rightCurrent ∧
      FiniteTerminalInteriorContact state := by
  have supported :
      FiniteWordSupportedReachableShift shift := by
    refine ⟨
      synchronouslyReachable_of_divergentPairedReachable reachable,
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
  refine ⟨state, reachable, ?_⟩
  exact ⟨rfl, rfl, overlap⟩

theorem exists_left_terminalInterface_of_overlap
    {shift : CAPCoeff}
    {rightDepth : ℕ}
    {rightInitial : CAPWindowClass}
    (right :
      CAPF0FirstPassageWord rightDepth rightInitial)
    (reachable :
      DivergentPairedReachable
        shift f0WindowClass rightInitial)
    (overlap :
      ArbitraryFiniteWordTriangleInteriorOverlap
        shift (.nil f0WindowClass) right.toFiniteWord) :
    ∃ state : FiniteTerminalInterface,
      DivergentPairedReachable
        state.shift.1
        state.leftCurrent state.rightCurrent ∧
      FiniteTerminalInteriorContact state := by
  have supported :
      FiniteWordSupportedReachableShift shift := by
    refine ⟨
      synchronouslyReachable_of_divergentPairedReachable reachable,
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
  refine ⟨state, reachable, ?_⟩
  exact ⟨rfl, ⟨rightDepth, right, overlap⟩⟩

theorem exists_right_terminalInterface_of_overlap
    {shift : CAPCoeff}
    {leftDepth : ℕ}
    {leftInitial : CAPWindowClass}
    (left :
      CAPF0FirstPassageWord leftDepth leftInitial)
    (reachable :
      DivergentPairedReachable
        shift leftInitial f0WindowClass)
    (overlap :
      ArbitraryFiniteWordTriangleInteriorOverlap
        shift left.toFiniteWord (.nil f0WindowClass)) :
    ∃ state : FiniteTerminalInterface,
      DivergentPairedReachable
        state.shift.1
        state.leftCurrent state.rightCurrent ∧
      FiniteTerminalInteriorContact state := by
  have supported :
      FiniteWordSupportedReachableShift shift := by
    refine ⟨
      synchronouslyReachable_of_divergentPairedReachable reachable,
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
  refine ⟨state, reachable, ?_⟩
  exact ⟨rfl, ⟨leftDepth, left, overlap⟩⟩

/-! ## Exact descent from a genuine first divergence -/

/-- Once a genuine unequal head pair has been consumed, paired descent of
the remaining authenticated first-passage words reaches one state of the
finite terminal interface and preserves interior contact throughout. -/
theorem divergentFirstPassageInteriorOverlap_reduces
    {leftDepth : ℕ}
    {leftInitial : CAPWindowClass}
    (left :
      CAPF0FirstPassageWord leftDepth leftInitial) :
    ∀ {rightDepth : ℕ}
      {rightInitial : CAPWindowClass}
      {shift : CAPCoeff}
      (right :
        CAPF0FirstPassageWord rightDepth rightInitial)
      (reachable :
        DivergentPairedReachable
          shift leftInitial rightInitial),
      ArbitraryFiniteWordTriangleInteriorOverlap
          shift left.toFiniteWord right.toFiniteWord →
        ∃ state : FiniteTerminalInterface,
          DivergentPairedReachable
            state.shift.1
            state.leftCurrent state.rightCurrent ∧
          FiniteTerminalInteriorContact state := by
  induction left with
  | @finish leftInitial leftEdge leftTarget leftSource =>
      intro rightDepth rightInitial shift
        right reachable overlap
      cases right with
      | finish rightEdge rightTarget rightSource =>
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              shift leftEdge rightEdge
              leftTarget leftSource
              rightTarget rightSource
              (.nil f0WindowClass)
              (.nil f0WindowClass)
              overlap
          have nextReach :
              DivergentPairedReachable
                (descendShift shift leftEdge rightEdge)
                f0WindowClass f0WindowClass := by
            simpa only [leftSource, rightSource] using
              DivergentPairedReachable.step
                reachable
                (⟨leftEdge, leftTarget⟩ :
                  IncomingEdge leftInitial)
                (⟨rightEdge, rightTarget⟩ :
                  IncomingEdge rightInitial)
          exact
            exists_both_terminalInterface_of_overlap
              nextReach tailOverlap
      | @step rightTailDepth _ rightNext
          rightEdge rightTarget rightSource
          rightNextNe rightTail =>
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              shift leftEdge rightEdge
              leftTarget leftSource
              rightTarget rightSource
              (.nil f0WindowClass)
              rightTail.toFiniteWord
              overlap
          have nextReach :
              DivergentPairedReachable
                (descendShift shift leftEdge rightEdge)
                f0WindowClass rightNext := by
            simpa only [leftSource, rightSource] using
              DivergentPairedReachable.step
                reachable
                (⟨leftEdge, leftTarget⟩ :
                  IncomingEdge leftInitial)
                (⟨rightEdge, rightTarget⟩ :
                  IncomingEdge rightInitial)
          exact
            exists_left_terminalInterface_of_overlap
              rightTail nextReach tailOverlap
  | @step leftTailDepth leftInitial leftNext
      leftEdge leftTarget leftSource leftNextNe
      leftTail inductionHypothesis =>
      intro rightDepth rightInitial shift
        right reachable overlap
      cases right with
      | finish rightEdge rightTarget rightSource =>
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              shift leftEdge rightEdge
              leftTarget leftSource
              rightTarget rightSource
              leftTail.toFiniteWord
              (.nil f0WindowClass)
              overlap
          have nextReach :
              DivergentPairedReachable
                (descendShift shift leftEdge rightEdge)
                leftNext f0WindowClass := by
            simpa only [leftSource, rightSource] using
              DivergentPairedReachable.step
                reachable
                (⟨leftEdge, leftTarget⟩ :
                  IncomingEdge leftInitial)
                (⟨rightEdge, rightTarget⟩ :
                  IncomingEdge rightInitial)
          exact
            exists_right_terminalInterface_of_overlap
              leftTail nextReach tailOverlap
      | @step rightTailDepth _ rightNext
          rightEdge rightTarget rightSource
          rightNextNe rightTail =>
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              shift leftEdge rightEdge
              leftTarget leftSource
              rightTarget rightSource
              leftTail.toFiniteWord
              rightTail.toFiniteWord
              overlap
          have nextReach :
              DivergentPairedReachable
                (descendShift shift leftEdge rightEdge)
                leftNext rightNext := by
            simpa only [leftSource, rightSource] using
              DivergentPairedReachable.step
                reachable
                (⟨leftEdge, leftTarget⟩ :
                  IncomingEdge leftInitial)
                (⟨rightEdge, rightTarget⟩ :
                  IncomingEdge rightInitial)
          exact
            inductionHypothesis
              rightTail nextReach tailOverlap

/-- A zero-shift interior contact between first-passage cylinders with
different first occurrence edges reaches an actually finite terminal state
that remains marked as descending from that first divergence. -/
theorem firstDivergentInteriorOverlap_has_terminalInterface
    {leftDepth rightDepth : ℕ}
    {initial : CAPWindowClass}
    (left : CAPF0FirstPassageWord leftDepth initial)
    (right : CAPF0FirstPassageWord rightDepth initial)
    (different :
      firstPassageHeadEdge left ≠
        firstPassageHeadEdge right)
    (overlap :
      ArbitraryFiniteWordTriangleInteriorOverlap
        0 left.toFiniteWord right.toFiniteWord) :
    ∃ state : FiniteTerminalInterface,
      DivergentPairedReachable
        state.shift.1
        state.leftCurrent state.rightCurrent ∧
      FiniteTerminalInteriorContact state := by
  cases left with
  | finish leftEdge leftTarget leftSource =>
      cases right with
      | finish rightEdge rightTarget rightSource =>
          change leftEdge ≠ rightEdge at different
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              0 leftEdge rightEdge
              leftTarget leftSource
              rightTarget rightSource
              (.nil f0WindowClass)
              (.nil f0WindowClass)
              overlap
          have firstReach :
              DivergentPairedReachable
                (descendShift 0 leftEdge rightEdge)
                f0WindowClass f0WindowClass := by
            simpa only [leftSource, rightSource] using
              DivergentPairedReachable.first
                leftEdge rightEdge
                (leftTarget.trans rightTarget.symm)
                different
          exact
            exists_both_terminalInterface_of_overlap
              firstReach tailOverlap
      | @step rightTailDepth _ rightNext
          rightEdge rightTarget rightSource
          rightNextNe rightTail =>
          change leftEdge ≠ rightEdge at different
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              0 leftEdge rightEdge
              leftTarget leftSource
              rightTarget rightSource
              (.nil f0WindowClass)
              rightTail.toFiniteWord
              overlap
          have firstReach :
              DivergentPairedReachable
                (descendShift 0 leftEdge rightEdge)
                f0WindowClass rightNext := by
            simpa only [leftSource, rightSource] using
              DivergentPairedReachable.first
                leftEdge rightEdge
                (leftTarget.trans rightTarget.symm)
                different
          exact
            exists_left_terminalInterface_of_overlap
              rightTail firstReach tailOverlap
  | @step leftTailDepth _ leftNext
      leftEdge leftTarget leftSource leftNextNe
      leftTail =>
      cases right with
      | finish rightEdge rightTarget rightSource =>
          change leftEdge ≠ rightEdge at different
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              0 leftEdge rightEdge
              leftTarget leftSource
              rightTarget rightSource
              leftTail.toFiniteWord
              (.nil f0WindowClass)
              overlap
          have firstReach :
              DivergentPairedReachable
                (descendShift 0 leftEdge rightEdge)
                leftNext f0WindowClass := by
            simpa only [leftSource, rightSource] using
              DivergentPairedReachable.first
                leftEdge rightEdge
                (leftTarget.trans rightTarget.symm)
                different
          exact
            exists_right_terminalInterface_of_overlap
              leftTail firstReach tailOverlap
      | @step rightTailDepth _ rightNext
          rightEdge rightTarget rightSource
          rightNextNe rightTail =>
          change leftEdge ≠ rightEdge at different
          have tailOverlap :=
            finiteWordInteriorOverlap_descend_cons_cons
              0 leftEdge rightEdge
              leftTarget leftSource
              rightTarget rightSource
              leftTail.toFiniteWord
              rightTail.toFiniteWord
              overlap
          have firstReach :
              DivergentPairedReachable
                (descendShift 0 leftEdge rightEdge)
                leftNext rightNext := by
            simpa only [leftSource, rightSource] using
              DivergentPairedReachable.first
                leftEdge rightEdge
                (leftTarget.trans rightTarget.symm)
                different
          exact
            divergentFirstPassageInteriorOverlap_reduces
              leftTail rightTail firstReach tailOverlap

/-! ## Finite certificate implies all-depth packing -/

theorem firstDivergentEdgeLowerL1Packing_of_terminalCertificate
    (certificate :
      FiniteTerminalNoInteriorOverlapCertificate) :
    FirstDivergentEdgeLowerL1Packing := by
  intro leftDepth rightDepth initial
    left right different
  by_contra packingFailure
  have strictFailure :
      finiteWordLowerL1
          left.toFiniteWord right.toFiniteWord <
        etaConjReal ^ leftDepth +
          etaConjReal ^ rightDepth :=
    lt_of_not_ge packingFailure
  have overlap :=
    interiorOverlap_of_finiteWordLowerL1_failure
      left.toFiniteWord right.toFiniteWord strictFailure
  rcases
      firstDivergentInteriorOverlap_has_terminalInterface
        left right different overlap with
    ⟨state, reachable, contact⟩
  exact (certificate state reachable) contact

/-- End-to-end theorem: the finite terminal no-contact certificate proves
the complete all-depth first-return barycentric packing theorem. -/
theorem firstReturnBarycentricPacking_of_terminalCertificate
    (certificate :
      FiniteTerminalNoInteriorOverlapCertificate) :
    FirstReturnBarycentricPacking :=
  firstReturnBarycentricPacking_of_firstDivergentEdge
    (firstDivergentEdgeLowerL1Packing_of_terminalCertificate
      certificate)

end

end EEPRH.HatHull.CAPFWindowFiniteTerminalPacking
