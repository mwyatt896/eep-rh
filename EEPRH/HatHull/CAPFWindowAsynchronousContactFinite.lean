import EEPRH.HatHull.CAPFWindowSynchronousContactFinite

/-!
# Finite asynchronous terminal contacts

Paired contact descent stops when either finite word is exhausted.  If both
words have the same depth, the terminal carrier is `sourceT × sourceT`; that
case was handled in `CAPFWindowSynchronousContactFinite`.

For unequal depths, one side is `sourceT` and the other is a residual finite
Hat cylinder.  Descending the residual side alone would expand the exhausted
carrier and destroy the fixed-state recurrence.  The correct construction is
therefore to stop immediately.

This file proves that the coefficient part of every such stopped state is
nevertheless finite:

* every edge digit has one finite internal norm bound;
* every finite-word code is bounded by the corresponding geometric series;
* every image of `sourceT` under every finite word has one uniform norm bound;
* hence an overlap uniformly bounds the internal projection of its shift;
* synchronous reachability already uniformly bounds its physical projection;
* the full rank-four CAP lattice is discrete.

Thus both equal-depth and unequal-depth paired descent have only finitely many
terminal coefficient shifts.  The remaining datum is not a growing lattice
coordinate: it is which residual first-passage language is active.  Since the
Hat window graph has finitely many component colours and two choices of
exhausted side, this is a finite symbolic interface.
-/

namespace EEPRH.HatHull.CAPFWindowAsynchronousContactFinite

open Set
open MetaTile
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPWindowContactScaffold
open CAPFWindowTriangleVertices
open CAPFWindowTriangleReturnCover
open CAPFWindowSynchronousContactFinite
open CAPModelSetUnbounded
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Uniform bounds for every finite Hat cylinder -/

/-- Sum bound for the finitely many internal edge digits. -/
def edgeInternalDigitBound : ℝ :=
  ∑ edge : CAPWindowEdge,
    ‖edgeInternalTranslation edge‖

theorem edgeInternalDigitBound_nonneg :
    0 ≤ edgeInternalDigitBound := by
  unfold edgeInternalDigitBound
  positivity

theorem norm_edgeInternalTranslation_le_digitBound
    (edge : CAPWindowEdge) :
    ‖edgeInternalTranslation edge‖ ≤
      edgeInternalDigitBound := by
  unfold edgeInternalDigitBound
  exact
    Finset.single_le_sum
      (fun candidate _ =>
        norm_nonneg (edgeInternalTranslation candidate))
      (Finset.mem_univ edge)

/-- Geometric-series radius for every finite-word translation code. -/
def finiteWordCodeNormBound : ℝ :=
  edgeInternalDigitBound /
    (1 - etaConjReal)

theorem finiteWordCodeNormBound_nonneg :
    0 ≤ finiteWordCodeNormBound := by
  exact
    div_nonneg edgeInternalDigitBound_nonneg
      (sub_nonneg.mpr etaConjReal_lt_one.le)

theorem edgeDigit_add_scaled_codeBound :
    edgeInternalDigitBound +
        etaConjReal * finiteWordCodeNormBound =
      finiteWordCodeNormBound := by
  have denominatorPositive :
      0 < 1 - etaConjReal :=
    sub_pos.mpr etaConjReal_lt_one
  unfold finiteWordCodeNormBound
  field_simp [ne_of_gt denominatorPositive]
  ring

/-- Every typed finite-word translation code lies in one fixed ball. -/
theorem norm_windowWordCode_le
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal) :
    ‖windowWordCode word‖ ≤
      finiteWordCodeNormBound := by
  induction word with
  | nil component =>
      simpa [windowWordCode] using
        finiteWordCodeNormBound_nonneg
  | @cons depth initial next terminal
      edge target_eq source_eq tail inductionHypothesis =>
      simp only [windowWordCode]
      calc
        ‖edgeInternalTranslation edge +
            etaConjReal • windowWordCode tail‖ ≤
          ‖edgeInternalTranslation edge‖ +
            ‖etaConjReal • windowWordCode tail‖ :=
          norm_add_le _ _
        _ =
          ‖edgeInternalTranslation edge‖ +
            etaConjReal * ‖windowWordCode tail‖ := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_pos etaConjReal_pos]
        _ ≤
          edgeInternalDigitBound +
            etaConjReal * finiteWordCodeNormBound := by
          exact add_le_add
            (norm_edgeInternalTranslation_le_digitBound edge)
            (mul_le_mul_of_nonneg_left
              inductionHypothesis etaConjReal_pos.le)
        _ = finiteWordCodeNormBound :=
          edgeDigit_add_scaled_codeBound

/--
One uniform image radius, relative to any supplied norm bound for the common
source triangle.
-/
def finiteWordTriangleImageNormBound
    (sourceBound : ℝ) : ℝ :=
  finiteWordCodeNormBound + sourceBound

/-- Every finite-word image of a source-triangle point has uniform norm. -/
theorem norm_windowWordAffine_le
    (sourceBound : ℝ)
    (sourceNormBound :
      ∀ point : CAPProjectionPlane,
        point ∈ sourceT →
          ‖point‖ ≤ sourceBound)
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal)
    (point : CAPProjectionPlane)
    (membership : point ∈ sourceT) :
    ‖windowWordAffine word point‖ ≤
      finiteWordTriangleImageNormBound sourceBound := by
  rw [windowWordAffine_eq_code]
  calc
    ‖windowWordCode word +
        etaConjReal ^ depth • point‖ ≤
      ‖windowWordCode word‖ +
        ‖etaConjReal ^ depth • point‖ :=
      norm_add_le _ _
    _ =
      ‖windowWordCode word‖ +
        etaConjReal ^ depth * ‖point‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (pow_pos etaConjReal_pos depth)]
    _ ≤
      finiteWordCodeNormBound +
        1 * sourceBound := by
      apply add_le_add (norm_windowWordCode_le word)
      exact
        mul_le_mul
          (pow_le_one₀ etaConjReal_pos.le
            etaConjReal_lt_one.le)
          (sourceNormBound point membership)
          (norm_nonneg point)
          (by norm_num)
    _ =
      finiteWordTriangleImageNormBound sourceBound := by
      simp [finiteWordTriangleImageNormBound]

/-! ## Arbitrary-depth overlap and finite stopped shifts -/

/-- Triangle overlap for two typed finite words of arbitrary depths. -/
def ArbitraryFiniteWordTriangleOverlap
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
  ∃ leftPoint ∈ sourceT,
    ∃ rightPoint ∈ sourceT,
      windowWordAffine left leftPoint =
        windowWordAffine right rightPoint +
          capInternalProjection shift

/-- A reachable shift supported by some arbitrary-depth triangle overlap. -/
def FiniteWordSupportedReachableShift
    (shift : CAPCoeff) : Prop :=
  SynchronouslyReachableShift shift ∧
    ∃ (leftDepth rightDepth : ℕ)
      (leftInitial rightInitial
        leftTerminal rightTerminal : CAPWindowClass)
      (left :
        CAPWindowFiniteWord leftDepth
          leftInitial leftTerminal)
      (right :
        CAPWindowFiniteWord rightDepth
          rightInitial rightTerminal),
      ArbitraryFiniteWordTriangleOverlap
        shift left right

theorem norm_internalProjection_le_of_arbitraryFiniteWordOverlap
    (sourceBound : ℝ)
    (sourceNormBound :
      ∀ point : CAPProjectionPlane,
        point ∈ sourceT →
          ‖point‖ ≤ sourceBound)
    {leftDepth rightDepth : ℕ}
    {leftInitial rightInitial
      leftTerminal rightTerminal : CAPWindowClass}
    {shift : CAPCoeff}
    (left :
      CAPWindowFiniteWord leftDepth
        leftInitial leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth
        rightInitial rightTerminal)
    (overlap :
      ArbitraryFiniteWordTriangleOverlap
        shift left right) :
    ‖capInternalProjection shift‖ ≤
      2 * finiteWordTriangleImageNormBound sourceBound := by
  rcases overlap with
    ⟨leftPoint, leftMembership,
      rightPoint, rightMembership, pointEquation⟩
  have shiftEquation :
      capInternalProjection shift =
        windowWordAffine left leftPoint -
          windowWordAffine right rightPoint := by
    rw [pointEquation]
    abel
  rw [shiftEquation]
  calc
    ‖windowWordAffine left leftPoint -
        windowWordAffine right rightPoint‖ ≤
      ‖windowWordAffine left leftPoint‖ +
        ‖windowWordAffine right rightPoint‖ :=
      norm_sub_le _ _
    _ ≤
      finiteWordTriangleImageNormBound sourceBound +
        finiteWordTriangleImageNormBound sourceBound :=
      add_le_add
        (norm_windowWordAffine_le
          sourceBound sourceNormBound
          left leftPoint leftMembership)
        (norm_windowWordAffine_le
          sourceBound sourceNormBound
          right rightPoint rightMembership)
    _ =
      2 * finiteWordTriangleImageNormBound sourceBound := by
      ring

/--
The coefficient projection of every stopped synchronous/asynchronous contact
belongs to one finite set.
-/
theorem finite_finiteWordSupportedReachableShift :
    {shift : CAPCoeff |
      FiniteWordSupportedReachableShift shift}.Finite := by
  obtain ⟨sourceBound, sourceBoundPositive, sourceNormBound⟩ :=
    exists_sourceTriangle_norm_bound
  have finiteJointBall :=
    finite_jointlyBoundedCAPCoefficients
      synchronousPhysicalBound
      (2 * finiteWordTriangleImageNormBound sourceBound)
  apply finiteJointBall.subset
  intro shift membership
  rcases membership with
    ⟨reachable, leftDepth, rightDepth,
      leftInitial, rightInitial,
      leftTerminal, rightTerminal,
      left, right, overlap⟩
  exact
    ⟨norm_physicalProjection_le_of_synchronouslyReachable
        reachable,
      norm_internalProjection_le_of_arbitraryFiniteWordOverlap
        sourceBound sourceNormBound left right overlap⟩

/-! ## Exact stopped-descent interface -/

/--
One-side-exhausted terminal contact.  The residual word may have any finite
depth, but its coefficient shift belongs to the finite set above.
-/
def OneSideExhaustedTriangleContact
    (shift : CAPCoeff) : Prop :=
  (∃ (rightDepth : ℕ)
      (leftComponent rightInitial
        rightTerminal : CAPWindowClass)
      (right :
        CAPWindowFiniteWord rightDepth
          rightInitial rightTerminal),
      ArbitraryFiniteWordTriangleOverlap
        shift (.nil leftComponent) right) ∨
  (∃ (leftDepth : ℕ)
      (rightComponent leftInitial
        leftTerminal : CAPWindowClass)
      (left :
        CAPWindowFiniteWord leftDepth
          leftInitial leftTerminal),
      ArbitraryFiniteWordTriangleOverlap
        shift left (.nil rightComponent))

/-- Both-ended or one-side-ended terminal contact. -/
def StoppedTriangleContact
    (shift : CAPCoeff) : Prop :=
  SourceTriangleOverlap shift ∨
    OneSideExhaustedTriangleContact shift

theorem finite_stoppedTriangleContactShifts :
    {shift : CAPCoeff |
      SynchronouslyReachableShift shift ∧
        StoppedTriangleContact shift}.Finite := by
  apply finite_finiteWordSupportedReachableShift.subset
  intro shift membership
  refine ⟨membership.1, ?_⟩
  rcases membership.2 with sourceOverlap | asynchronous
  · rcases sourceOverlap with
      ⟨leftPoint, leftMembership,
        rightPoint, rightMembership, pointEquation⟩
    exact
      ⟨0, 0,
        (F, 0), (F, 0), (F, 0), (F, 0),
        .nil (F, 0), .nil (F, 0),
        ⟨leftPoint, leftMembership,
          rightPoint, rightMembership,
          pointEquation⟩⟩
  · rcases asynchronous with leftEnded | rightEnded
    · rcases leftEnded with
        ⟨rightDepth, leftComponent,
          rightInitial, rightTerminal,
          right, overlap⟩
      exact
        ⟨0, rightDepth,
          leftComponent, rightInitial,
          leftComponent, rightTerminal,
          .nil leftComponent, right, overlap⟩
    · rcases rightEnded with
        ⟨leftDepth, rightComponent,
          leftInitial, leftTerminal,
          left, overlap⟩
      exact
        ⟨leftDepth, 0,
          leftInitial, rightComponent,
          leftTerminal, rightComponent,
          left, .nil rightComponent, overlap⟩

/--
Paired descent of arbitrary-depth words always reaches a stopped contact:
both words end together, or exactly one residual word remains.
-/
theorem arbitraryFiniteWordOverlap_reduces_to_stoppedContact
    {leftDepth rightDepth : ℕ}
    {leftInitial rightInitial
      leftTerminal rightTerminal : CAPWindowClass}
    {shift : CAPCoeff}
    (reachable : SynchronouslyReachableShift shift)
    (left :
      CAPWindowFiniteWord leftDepth
        leftInitial leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth
        rightInitial rightTerminal)
    (overlap :
      ArbitraryFiniteWordTriangleOverlap
        shift left right) :
    ∃ terminalShift : CAPCoeff,
      SynchronouslyReachableShift terminalShift ∧
        StoppedTriangleContact terminalShift := by
  induction left generalizing
      rightDepth rightInitial rightTerminal shift with
  | nil leftComponent =>
      cases right with
      | nil rightComponent =>
          exact
            ⟨shift, reachable, Or.inl <| by
              simpa [ArbitraryFiniteWordTriangleOverlap,
                SourceTriangleOverlap,
                windowWordAffine] using overlap⟩
      | @cons depth initial next terminal
          rightEdge rightTarget rightSource rightTail =>
          exact
            ⟨shift, reachable, Or.inr <| Or.inl
              ⟨depth + 1, leftComponent,
                _, _,
                .cons rightEdge rightTarget
                  rightSource rightTail,
                overlap⟩⟩
  | @cons leftTailDepth leftInitial leftNext leftTerminal
      leftEdge leftTarget leftSource leftTail
      inductionHypothesis =>
      cases right with
      | nil rightComponent =>
          exact
            ⟨shift, reachable, Or.inr <| Or.inr
              ⟨leftTailDepth + 1, _,
                _, _,
                .cons leftEdge leftTarget
                  leftSource leftTail,
                overlap⟩⟩
      | @cons rightTailDepth rightInitial rightNext rightTerminal
          rightEdge rightTarget rightSource rightTail =>
          rcases overlap with
            ⟨leftPoint, leftMembership,
              rightPoint, rightMembership,
              pointEquation⟩
          exact
            inductionHypothesis
              (SynchronouslyReachableShift.step
                reachable leftEdge rightEdge)
              rightTail
              ⟨leftPoint, leftMembership,
                rightPoint, rightMembership,
                affineOverlap_descend
                  shift leftEdge rightEdge
                  (windowWordAffine leftTail leftPoint)
                  (windowWordAffine rightTail rightPoint)
                  pointEquation⟩

/--
End-to-end finite-shift reduction, starting from an unshifted pair of
arbitrary finite Hat triangle cylinders.
-/
theorem arbitraryFiniteWordZeroOverlap_has_finite_terminalShift
    {leftDepth rightDepth : ℕ}
    {leftInitial rightInitial
      leftTerminal rightTerminal : CAPWindowClass}
    (left :
      CAPWindowFiniteWord leftDepth
        leftInitial leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth
        rightInitial rightTerminal)
    (overlap :
      ArbitraryFiniteWordTriangleOverlap 0 left right) :
    ∃ terminalShift ∈
        {shift : CAPCoeff |
          SynchronouslyReachableShift shift ∧
            StoppedTriangleContact shift},
      True := by
  rcases
      arbitraryFiniteWordOverlap_reduces_to_stoppedContact
        SynchronouslyReachableShift.zero
        left right overlap with
    ⟨terminalShift, reachable, terminal⟩
  exact
    ⟨terminalShift, ⟨reachable, terminal⟩, trivial⟩

/-! ## First-passage specialization -/

open CAPFWindowFirstReturn

/--
Stopped contact specialized to the nonreturn first-passage language.  The
active residual word still terminates at `F⁰` and has no intermediate visit
to `F⁰`, because it is an actual tail of `CAPF0FirstPassageWord`.
-/
def FirstPassageStoppedTriangleContact
    (shift : CAPCoeff) : Prop :=
  SourceTriangleOverlap shift ∨
  (∃ (rightDepth : ℕ)
      (rightInitial : CAPWindowClass)
      (right :
        CAPF0FirstPassageWord
          rightDepth rightInitial),
      ArbitraryFiniteWordTriangleOverlap
        shift (.nil f0WindowClass)
          right.toFiniteWord) ∨
  (∃ (leftDepth : ℕ)
      (leftInitial : CAPWindowClass)
      (left :
        CAPF0FirstPassageWord
          leftDepth leftInitial),
      ArbitraryFiniteWordTriangleOverlap
        shift left.toFiniteWord
          (.nil f0WindowClass))

theorem finite_firstPassageStoppedContactShifts :
    {shift : CAPCoeff |
      SynchronouslyReachableShift shift ∧
        FirstPassageStoppedTriangleContact shift}.Finite := by
  apply finite_stoppedTriangleContactShifts.subset
  intro shift membership
  refine ⟨membership.1, ?_⟩
  rcases membership.2 with sourceOverlap | leftEnded | rightEnded
  · exact Or.inl sourceOverlap
  · rcases leftEnded with
      ⟨rightDepth, rightInitial, right, overlap⟩
    exact
      Or.inr <| Or.inl
        ⟨rightDepth, f0WindowClass,
          rightInitial, f0WindowClass,
          right.toFiniteWord, overlap⟩
  · rcases rightEnded with
      ⟨leftDepth, leftInitial, left, overlap⟩
    exact
      Or.inr <| Or.inr
        ⟨leftDepth, f0WindowClass,
          leftInitial, f0WindowClass,
          left.toFiniteWord, overlap⟩

/--
Paired descent preserves the genuine first-passage restriction.  It ends in
the finite coefficient interface above, with either two `F⁰` source
triangles or one actual nonreturn residual passage.
-/
theorem firstPassagePairOverlap_reduces_to_stoppedContact
    {leftDepth : ℕ}
    {leftInitial : CAPWindowClass}
    {shift : CAPCoeff}
    (reachable : SynchronouslyReachableShift shift)
    (left :
      CAPF0FirstPassageWord leftDepth leftInitial) :
    ∀ {rightDepth : ℕ}
      {rightInitial : CAPWindowClass}
      (right :
        CAPF0FirstPassageWord
          rightDepth rightInitial),
      ArbitraryFiniteWordTriangleOverlap
        shift left.toFiniteWord right.toFiniteWord →
      ∃ terminalShift : CAPCoeff,
        SynchronouslyReachableShift terminalShift ∧
          FirstPassageStoppedTriangleContact
            terminalShift := by
  induction left generalizing shift with
  | finish leftEdge leftTarget leftSource =>
      intro rightDepth rightInitial right overlap
      cases right with
      | finish rightEdge rightTarget rightSource =>
          rcases overlap with
            ⟨leftPoint, leftMembership,
              rightPoint, rightMembership,
              pointEquation⟩
          refine
            ⟨descendShift shift leftEdge rightEdge,
              SynchronouslyReachableShift.step
                reachable leftEdge rightEdge,
              Or.inl ?_⟩
          exact
            ⟨leftPoint, leftMembership,
              rightPoint, rightMembership,
              affineOverlap_descend
                shift leftEdge rightEdge
                leftPoint rightPoint pointEquation⟩
      | @step rightTailDepth rightInitial rightNext
          rightEdge rightTarget rightSource
          rightNextNe rightTail =>
          rcases overlap with
            ⟨leftPoint, leftMembership,
              rightPoint, rightMembership,
              pointEquation⟩
          refine
            ⟨descendShift shift leftEdge rightEdge,
              SynchronouslyReachableShift.step
                reachable leftEdge rightEdge,
              Or.inr <| Or.inl
                ⟨rightTailDepth, rightNext,
                  rightTail, ?_⟩⟩
          exact
            ⟨leftPoint, leftMembership,
              rightPoint, rightMembership,
              affineOverlap_descend
                shift leftEdge rightEdge
                leftPoint
                (windowWordAffine
                  rightTail.toFiniteWord rightPoint)
                pointEquation⟩
  | @step leftTailDepth leftInitial leftNext
      leftEdge leftTarget leftSource leftNextNe
      leftTail inductionHypothesis =>
      intro rightDepth rightInitial right overlap
      cases right with
      | finish rightEdge rightTarget rightSource =>
          rcases overlap with
            ⟨leftPoint, leftMembership,
              rightPoint, rightMembership,
              pointEquation⟩
          refine
            ⟨descendShift shift leftEdge rightEdge,
              SynchronouslyReachableShift.step
                reachable leftEdge rightEdge,
              Or.inr <| Or.inr
                ⟨leftTailDepth, leftNext,
                  leftTail, ?_⟩⟩
          exact
            ⟨leftPoint, leftMembership,
              rightPoint, rightMembership,
              affineOverlap_descend
                shift leftEdge rightEdge
                (windowWordAffine
                  leftTail.toFiniteWord leftPoint)
                rightPoint pointEquation⟩
      | @step rightTailDepth rightInitial rightNext
          rightEdge rightTarget rightSource
          rightNextNe rightTail =>
          rcases overlap with
            ⟨leftPoint, leftMembership,
              rightPoint, rightMembership,
              pointEquation⟩
          exact
            inductionHypothesis
              (SynchronouslyReachableShift.step
                reachable leftEdge rightEdge)
              rightTail
              ⟨leftPoint, leftMembership,
                rightPoint, rightMembership,
                affineOverlap_descend
                  shift leftEdge rightEdge
                  (windowWordAffine
                    leftTail.toFiniteWord leftPoint)
                  (windowWordAffine
                    rightTail.toFiniteWord rightPoint)
                  pointEquation⟩

/--
Every unshifted overlap of two genuine first-passage triangle cylinders has a
terminal representative in the finite first-passage contact set.
-/
theorem firstPassageZeroOverlap_has_finite_terminalShift
    {leftDepth rightDepth : ℕ}
    {leftInitial rightInitial : CAPWindowClass}
    (left :
      CAPF0FirstPassageWord
        leftDepth leftInitial)
    (right :
      CAPF0FirstPassageWord
        rightDepth rightInitial)
    (overlap :
      ArbitraryFiniteWordTriangleOverlap
        0 left.toFiniteWord right.toFiniteWord) :
    ∃ terminalShift ∈
        {shift : CAPCoeff |
          SynchronouslyReachableShift shift ∧
            FirstPassageStoppedTriangleContact shift},
      True := by
  rcases
      firstPassagePairOverlap_reduces_to_stoppedContact
        SynchronouslyReachableShift.zero left right overlap with
    ⟨terminalShift, reachable, terminal⟩
  exact
    ⟨terminalShift, ⟨reachable, terminal⟩, trivial⟩

end

end EEPRH.HatHull.CAPFWindowAsynchronousContactFinite
