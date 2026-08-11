import EEPRH.HatHull.CAPFWindowFirstReturnPacking
import EEPRH.HatHull.CAPWindowContactScaffold
import EEPRH.HatHull.CAPModelSetUnbounded

/-!
# Finite synchronous contact reduction for CAP return triangles

The common-prefix theorem reduces first-return packing to first divergence.
This file proves the exact finite-state statement for the synchronous part
of that comparison.

Starting with shift zero, descend a pair of occurrence edges by

`z ↦ η⁻¹ (z + dᵣ - dₗ)`.

The physical conjugate contracts at every step, so every synchronously
reachable shift has one uniform physical bound.  If the terminal source
triangles overlap, compactness supplies a uniform internal bound.  The full
rank-four Minkowski lattice is discrete, hence only finitely many such
terminal shifts exist.

This identifies the remaining all-depth issue precisely: unequal-depth
comparisons require an asynchronous terminal state (one word has ended while
the other still has a tail).  They are not silently folded into the finite
synchronous theorem.
-/

namespace EEPRH.HatHull.CAPFWindowSynchronousContactFinite

open Set
open MetaTile
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPWindowContactScaffold
open CAPFWindowTriangleVertices
open CAPFWindowTriangleReturnCover
open CAPFWindowFirstReturnPacking
open CAPModelSetUnbounded
open CAPInternalHierarchyPhase
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Uniform physical bound -/

/-- A deliberately simple finite upper bound for every edge digit. -/
def edgePhysicalDigitBound : ℝ :=
  ∑ edge : CAPWindowEdge,
    ‖capPhysicalProjection
      (edgeCoefficientTranslation edge)‖

theorem edgePhysicalDigitBound_nonneg :
    0 ≤ edgePhysicalDigitBound := by
  unfold edgePhysicalDigitBound
  positivity

theorem norm_edgeCoefficientTranslation_le_digitBound
    (edge : CAPWindowEdge) :
    ‖capPhysicalProjection
        (edgeCoefficientTranslation edge)‖ ≤
      edgePhysicalDigitBound := by
  unfold edgePhysicalDigitBound
  exact
    Finset.single_le_sum
      (fun candidate _ => norm_nonneg
        (capPhysicalProjection
          (edgeCoefficientTranslation candidate)))
      (Finset.mem_univ edge)

/-- Physical projection of CAP deflation is contraction by `η₋`. -/
theorem capPhysicalProjection_deflate
    (coefficient : CAPCoeff) :
    capPhysicalProjection (capDeflate coefficient) =
      etaConjReal •
        capPhysicalProjection coefficient := by
  have hinflate :=
    capPhysicalProjection_inflate
      (capDeflate coefficient)
  rw [capInflate_capDeflate] at hinflate
  rw [hinflate, smul_smul,
    mul_comm etaConjReal etaReal,
    etaReal_mul_etaConjReal, one_smul]

theorem capPhysicalProjection_descendShift
    (shift : CAPCoeff)
    (leftEdge rightEdge : CAPWindowEdge) :
    capPhysicalProjection
        (descendShift shift leftEdge rightEdge) =
      etaConjReal •
        (capPhysicalProjection shift +
          capPhysicalProjection
            (edgeCoefficientTranslation rightEdge) -
          capPhysicalProjection
            (edgeCoefficientTranslation leftEdge)) := by
  rw [descendShift, capPhysicalProjection_deflate]
  simp only [map_add, map_sub]

/-- Shifts obtained by synchronously descending arbitrary pairs of edges. -/
inductive SynchronouslyReachableShift : CAPCoeff → Prop
  | zero : SynchronouslyReachableShift 0
  | step
      {shift : CAPCoeff}
      (reachable : SynchronouslyReachableShift shift)
      (leftEdge rightEdge : CAPWindowEdge) :
      SynchronouslyReachableShift
        (descendShift shift leftEdge rightEdge)

/-- One depth-independent physical radius for all synchronous shifts. -/
def synchronousPhysicalBound : ℝ :=
  2 * edgePhysicalDigitBound /
    (1 - etaConjReal)

theorem synchronousPhysicalBound_nonneg :
    0 ≤ synchronousPhysicalBound := by
  exact
    div_nonneg
      (mul_nonneg (by norm_num)
        edgePhysicalDigitBound_nonneg)
      (sub_nonneg.mpr etaConjReal_lt_one.le)

/-- Every synchronously reachable shift lies in the same physical ball. -/
theorem norm_physicalProjection_le_of_synchronouslyReachable
    {shift : CAPCoeff}
    (reachable : SynchronouslyReachableShift shift) :
    ‖capPhysicalProjection shift‖ ≤
      synchronousPhysicalBound := by
  induction reachable with
  | zero =>
      simpa using synchronousPhysicalBound_nonneg
  | @step shift reachable leftEdge rightEdge inductionHypothesis =>
      rw [capPhysicalProjection_descendShift]
      have hinside :
          ‖capPhysicalProjection shift +
                capPhysicalProjection
                  (edgeCoefficientTranslation rightEdge) -
                capPhysicalProjection
                  (edgeCoefficientTranslation leftEdge)‖ ≤
            ‖capPhysicalProjection shift‖ +
              ‖capPhysicalProjection
                (edgeCoefficientTranslation rightEdge)‖ +
              ‖capPhysicalProjection
                (edgeCoefficientTranslation leftEdge)‖ := by
        calc
          ‖capPhysicalProjection shift +
                capPhysicalProjection
                  (edgeCoefficientTranslation rightEdge) -
                capPhysicalProjection
                  (edgeCoefficientTranslation leftEdge)‖ ≤
              ‖capPhysicalProjection shift +
                capPhysicalProjection
                  (edgeCoefficientTranslation rightEdge)‖ +
                ‖capPhysicalProjection
                  (edgeCoefficientTranslation leftEdge)‖ :=
            norm_sub_le _ _
          _ ≤
              (‖capPhysicalProjection shift‖ +
                ‖capPhysicalProjection
                  (edgeCoefficientTranslation rightEdge)‖) +
                ‖capPhysicalProjection
                  (edgeCoefficientTranslation leftEdge)‖ :=
            add_le_add
              (norm_add_le _ _)
              (le_refl _)
      have hscaled :
          ‖etaConjReal •
              (capPhysicalProjection shift +
                capPhysicalProjection
                  (edgeCoefficientTranslation rightEdge) -
                capPhysicalProjection
                  (edgeCoefficientTranslation leftEdge))‖ ≤
            etaConjReal *
              (synchronousPhysicalBound +
                2 * edgePhysicalDigitBound) := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos etaConjReal_pos]
        apply mul_le_mul_of_nonneg_left
        · calc
            ‖capPhysicalProjection shift +
                  capPhysicalProjection
                    (edgeCoefficientTranslation rightEdge) -
                  capPhysicalProjection
                    (edgeCoefficientTranslation leftEdge)‖ ≤
                ‖capPhysicalProjection shift‖ +
                  ‖capPhysicalProjection
                    (edgeCoefficientTranslation rightEdge)‖ +
                  ‖capPhysicalProjection
                    (edgeCoefficientTranslation leftEdge)‖ :=
              hinside
            _ ≤
                synchronousPhysicalBound +
                  edgePhysicalDigitBound +
                  edgePhysicalDigitBound :=
              add_le_add
                (add_le_add inductionHypothesis
                  (norm_edgeCoefficientTranslation_le_digitBound
                    rightEdge))
                (norm_edgeCoefficientTranslation_le_digitBound
                  leftEdge)
            _ =
                synchronousPhysicalBound +
                  2 * edgePhysicalDigitBound := by ring
        · exact etaConjReal_pos.le
      have hdenominator :
          0 < 1 - etaConjReal :=
        sub_pos.mpr etaConjReal_lt_one
      have hboundIdentity :
          (1 - etaConjReal) *
              synchronousPhysicalBound =
            2 * edgePhysicalDigitBound := by
        unfold synchronousPhysicalBound
        field_simp [ne_of_gt hdenominator]
      have hslack :
          0 ≤
            2 * edgePhysicalDigitBound *
              (1 - etaConjReal) :=
        mul_nonneg
          (mul_nonneg (by norm_num)
            edgePhysicalDigitBound_nonneg)
          hdenominator.le
      exact hscaled.trans (by
        nlinarith)

/-! ## Terminal source-triangle contacts -/

/-- A coefficient shift for which two copies of the source triangle meet. -/
def SourceTriangleOverlap
    (shift : CAPCoeff) : Prop :=
  ∃ leftPoint ∈ sourceT,
    ∃ rightPoint ∈ sourceT,
      leftPoint =
        rightPoint +
          capInternalProjection shift

theorem exists_sourceTriangle_norm_bound :
    ∃ bound : ℝ,
      0 < bound ∧
      ∀ point : CAPProjectionPlane,
        point ∈ sourceT →
          ‖point‖ ≤ bound := by
  exact sourceT_compact.isBounded.exists_pos_norm_le

theorem norm_internalProjection_le_of_sourceTriangleOverlap
    (bound : ℝ)
    (hbound :
      ∀ point : CAPProjectionPlane,
        point ∈ sourceT →
          ‖point‖ ≤ bound)
    {shift : CAPCoeff}
    (overlap : SourceTriangleOverlap shift) :
    ‖capInternalProjection shift‖ ≤
      2 * bound := by
  rcases overlap with
    ⟨leftPoint, hleft,
      rightPoint, hright, hequality⟩
  have hshift :
      capInternalProjection shift =
        leftPoint - rightPoint := by
    rw [hequality]
    abel
  rw [hshift]
  calc
    ‖leftPoint - rightPoint‖ ≤
        ‖leftPoint‖ + ‖rightPoint‖ :=
      norm_sub_le _ _
    _ ≤ bound + bound :=
      add_le_add (hbound leftPoint hleft)
        (hbound rightPoint hright)
    _ = 2 * bound := by ring

/-- Synchronously reachable shifts that survive the terminal triangle test. -/
def SynchronousTerminalContactShifts : Set CAPCoeff :=
  {shift |
    SynchronouslyReachableShift shift ∧
      SourceTriangleOverlap shift}

/--
There are only finitely many synchronous terminal contact shifts.

This is the promised finite-state reduction for equal-depth comparisons.
-/
theorem finite_synchronousTerminalContactShifts :
    SynchronousTerminalContactShifts.Finite := by
  obtain ⟨bound, boundPositive, hbound⟩ :=
    exists_sourceTriangle_norm_bound
  have hfinite :=
    finite_jointlyBoundedCAPCoefficients
      synchronousPhysicalBound (2 * bound)
  apply hfinite.subset
  intro shift membership
  exact
    ⟨norm_physicalProjection_le_of_synchronouslyReachable
        membership.1,
      norm_internalProjection_le_of_sourceTriangleOverlap
        bound hbound membership.2⟩

/-! ## Connection to actual equal-depth finite words -/

/--
Two finite triangle cylinders overlap with coefficient shift `shift`.

The words need not have the same initial or terminal colours.  What matters
for the synchronous reduction is that they have the same depth and are
evaluated on the same compact source triangle.
-/
def FiniteWordTriangleOverlap
    {depth : ℕ}
    {leftInitial rightInitial
      leftTerminal rightTerminal : CAPWindowClass}
    (shift : CAPCoeff)
    (left :
      CAPWindowFiniteWord depth
        leftInitial leftTerminal)
    (right :
      CAPWindowFiniteWord depth
        rightInitial rightTerminal) : Prop :=
  ∃ leftPoint ∈ sourceT,
    ∃ rightPoint ∈ sourceT,
      windowWordAffine left leftPoint =
        windowWordAffine right rightPoint +
          capInternalProjection shift

/--
Descend a coefficient shift synchronously along a pair of equal-depth typed
finite words.
-/
def descendFiniteWordPair :
    {depth : ℕ} →
      {leftInitial rightInitial
        leftTerminal rightTerminal : CAPWindowClass} →
      CAPCoeff →
      CAPWindowFiniteWord depth
        leftInitial leftTerminal →
      CAPWindowFiniteWord depth
        rightInitial rightTerminal →
      CAPCoeff
  | 0, _, _, _, _, shift, .nil _, .nil _ =>
      shift
  | _ + 1, _, _, _, _, shift,
      .cons leftEdge _ _ leftTail,
      .cons rightEdge _ _ rightTail =>
      descendFiniteWordPair
        (descendShift shift leftEdge rightEdge)
        leftTail rightTail

/--
The point equation under one pair of affine edges pulls back to the exact
descended coefficient shift.
-/
theorem affineOverlap_descend
    (shift : CAPCoeff)
    (leftEdge rightEdge : CAPWindowEdge)
    (leftPoint rightPoint : CAPProjectionPlane)
    (overlap :
      edgeAffine leftEdge leftPoint =
        edgeAffine rightEdge rightPoint +
          capInternalProjection shift) :
    leftPoint =
      rightPoint +
        capInternalProjection
          (descendShift shift leftEdge rightEdge) := by
  rw [capInternalProjection_descendShift]
  simp only [edgeAffine] at overlap
  have heta : etaConjReal ≠ 0 :=
    ne_of_gt etaConjReal_pos
  apply Prod.ext
  ·
    have coordinateEquation :=
      congrArg
        (fun point : CAPProjectionPlane => point.1)
        overlap
    simp only [Prod.smul_fst, Prod.fst_add,
      Prod.fst_sub, smul_eq_mul] at coordinateEquation ⊢
    field_simp [heta]
    linarith
  ·
    have coordinateEquation :=
      congrArg
        (fun point : CAPProjectionPlane => point.2)
        overlap
    simp only [Prod.smul_snd, Prod.snd_add,
      Prod.snd_sub, smul_eq_mul] at coordinateEquation ⊢
    field_simp [heta]
    linarith

/--
Every overlap of equal-depth finite triangle cylinders descends all the way
to a source-triangle overlap at the recursively computed terminal shift.
-/
theorem finiteWordTriangleOverlap_descends
    {depth : ℕ}
    {leftInitial rightInitial
      leftTerminal rightTerminal : CAPWindowClass}
    (shift : CAPCoeff)
    (left :
      CAPWindowFiniteWord depth
        leftInitial leftTerminal)
    (right :
      CAPWindowFiniteWord depth
        rightInitial rightTerminal)
    (overlap :
      FiniteWordTriangleOverlap shift left right) :
    SourceTriangleOverlap
      (descendFiniteWordPair shift left right) := by
  induction left generalizing
      rightInitial rightTerminal shift with
  | nil component =>
      cases right
      simpa [FiniteWordTriangleOverlap,
        SourceTriangleOverlap,
        descendFiniteWordPair,
        windowWordAffine] using overlap
  | @cons depth initial next terminal
      leftEdge leftTarget leftSource leftTail
      inductionHypothesis =>
      cases right with
      | @cons _ rightInitial rightNext rightTerminal
          rightEdge rightTarget rightSource rightTail =>
          rcases overlap with
            ⟨leftPoint, leftMembership,
              rightPoint, rightMembership,
              pointEquation⟩
          refine
            inductionHypothesis
              (descendShift shift
                leftEdge rightEdge)
              rightTail ?_
          exact
            ⟨leftPoint, leftMembership,
              rightPoint, rightMembership,
                affineOverlap_descend
                  shift leftEdge rightEdge
                  (windowWordAffine leftTail leftPoint)
                  (windowWordAffine rightTail rightPoint)
                  pointEquation⟩

/--
Recursive synchronous descent preserves reachability from the initial shift.
-/
theorem descendFiniteWordPair_reachable
    {depth : ℕ}
    {leftInitial rightInitial
      leftTerminal rightTerminal : CAPWindowClass}
    {shift : CAPCoeff}
    (reachable : SynchronouslyReachableShift shift)
    (left :
      CAPWindowFiniteWord depth
        leftInitial leftTerminal)
    (right :
      CAPWindowFiniteWord depth
        rightInitial rightTerminal) :
    SynchronouslyReachableShift
      (descendFiniteWordPair shift left right) := by
  induction left generalizing
      rightInitial rightTerminal shift with
  | nil component =>
      cases right
      simpa [descendFiniteWordPair] using reachable
  | @cons depth initial next terminal
      leftEdge leftTarget leftSource leftTail
      inductionHypothesis =>
      cases right with
      | @cons _ rightInitial rightNext rightTerminal
          rightEdge rightTarget rightSource rightTail =>
          exact
            inductionHypothesis
              (SynchronouslyReachableShift.step
                reachable leftEdge rightEdge)
              rightTail

/--
Every equal-depth overlap, started at zero shift, lands in the finite terminal
contact set.
-/
theorem descendFiniteWordPair_zero_mem_terminalContacts
    {depth : ℕ}
    {leftInitial rightInitial
      leftTerminal rightTerminal : CAPWindowClass}
    (left :
      CAPWindowFiniteWord depth
        leftInitial leftTerminal)
    (right :
      CAPWindowFiniteWord depth
        rightInitial rightTerminal)
    (overlap :
      FiniteWordTriangleOverlap 0 left right) :
    descendFiniteWordPair 0 left right ∈
      SynchronousTerminalContactShifts := by
  exact
    ⟨descendFiniteWordPair_reachable
        SynchronouslyReachableShift.zero left right,
      finiteWordTriangleOverlap_descends
        0 left right overlap⟩

end

end EEPRH.HatHull.CAPFWindowSynchronousContactFinite
