import EEPRH.HatHull.CAPFWindowFirstReturnPacking

/-!
# Reduction of all-depth first-return packing to first-divergent heads

`CAPFWindowFirstReturnPacking` proves that a common leading occurrence
multiplies both sides of the normalized `L¹` packing inequality by exactly
the positive contraction `η₋`.  This file performs the remaining structural
induction on authenticated first-passage words.

The result is an exact reduction: the complete countable first-return packing
theorem follows from the same inequality only for word pairs whose first
incoming occurrence edges already differ.
-/

namespace EEPRH.HatHull.CAPFWindowFirstReturnPackingReduction

open MetaTile
open CAPReturnFourierModule
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPFWindowFirstReturn
open CAPFWindowFirstReturnTopology
open CAPFWindowFirstReturnTriangleFixedPoint
open CAPFWindowFirstReturnPacking
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

set_option maxHeartbeats 2000000

/-- The first incoming occurrence edge of a nonempty first-passage word. -/
def firstPassageHeadEdge :
    {depth : ℕ} →
      {initial : CAPWindowClass} →
      CAPF0FirstPassageWord depth initial →
      CAPWindowEdge
  | _, _, .finish edge _ _ => edge
  | _, _, .step edge _ _ _ _ => edge

@[simp] theorem firstPassageHeadEdge_finish
    {initial : CAPWindowClass}
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = initial)
    (source_eq : edgeSource edge = f0WindowClass) :
    firstPassageHeadEdge
        (.finish edge target_eq source_eq) = edge :=
  rfl

@[simp] theorem firstPassageHeadEdge_step
    {depth : ℕ}
    {initial next : CAPWindowClass}
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = initial)
    (source_eq : edgeSource edge = next)
    (next_ne_f0 : next ≠ f0WindowClass)
    (tail : CAPF0FirstPassageWord depth next) :
    firstPassageHeadEdge
        (.step edge target_eq source_eq next_ne_f0 tail) =
      edge :=
  rfl

/--
The residual first-divergence interface.  It has no common-prefix cases:
the two authenticated words begin at the same component and their very first
incoming occurrence edges differ.
-/
def FirstDivergentEdgeLowerL1Packing : Prop :=
  ∀ {leftDepth rightDepth : ℕ}
    {initial : CAPWindowClass}
    (left : CAPF0FirstPassageWord leftDepth initial)
    (right : CAPF0FirstPassageWord rightDepth initial),
    firstPassageHeadEdge left ≠
        firstPassageHeadEdge right →
      etaConjReal ^ leftDepth +
          etaConjReal ^ rightDepth ≤
        finiteWordLowerL1
          left.toFiniteWord right.toFiniteWord

/--
The first-divergent-edge barycentric packing interface, written in the
normalized `L¹` coordinates in which common-prefix cancellation is exact.
`CAPFWindowFirstReturnPacking` proves that this normalized inequality is
equivalent to the max-barrier barycentric inequality on complete first
returns.
-/
abbrev FirstDivergentEdgeBarycentricPacking : Prop :=
  FirstDivergentEdgeLowerL1Packing

/-- Dependent carrier of arbitrary-depth first-passage words from one
initial component. -/
abbrev AnyFirstPassage
    (initial : CAPWindowClass) :=
  Σ depth : ℕ,
    CAPF0FirstPassageWord depth initial

/--
Assuming the first-divergent-head interface, any two distinct authenticated
first-passage words satisfy the normalized `L¹` packing inequality.
-/
theorem firstPassageLowerL1Packing_of_ne
    (hdivergent : FirstDivergentEdgeLowerL1Packing)
    {leftDepth : ℕ}
    {initial : CAPWindowClass}
    (left : CAPF0FirstPassageWord leftDepth initial) :
    ∀ {rightDepth : ℕ}
      (right : CAPF0FirstPassageWord rightDepth initial),
      (⟨leftDepth, left⟩ : AnyFirstPassage initial) ≠
          ⟨rightDepth, right⟩ →
        etaConjReal ^ leftDepth +
            etaConjReal ^ rightDepth ≤
          finiteWordLowerL1
            left.toFiniteWord right.toFiniteWord := by
  induction left with
  | finish leftEdge leftTarget leftSource =>
      intro rightDepth right hne
      cases right with
      | finish rightEdge rightTarget rightSource =>
          by_cases hedge : leftEdge = rightEdge
          · subst rightEdge
            exfalso
            apply hne
            congr
          · exact
              hdivergent
                (.finish leftEdge leftTarget leftSource)
                (.finish rightEdge rightTarget rightSource)
                hedge
      | step rightEdge rightTarget rightSource
          rightNextNe rightTail =>
          apply hdivergent
          intro hedge
          change leftEdge = rightEdge at hedge
          subst rightEdge
          exact
            rightNextNe
              (rightSource.symm.trans leftSource)
  | @step leftTailDepth initial leftNext
      leftEdge leftTarget leftSource leftNextNe
      leftTail inductionHypothesis =>
      intro rightDepth right hne
      cases right with
      | finish rightEdge rightTarget rightSource =>
          apply hdivergent
          intro hedge
          change leftEdge = rightEdge at hedge
          subst rightEdge
          exact
            leftNextNe
              (leftSource.symm.trans rightSource)
      | @step rightTailDepth _ rightNext
          rightEdge rightTarget rightSource
          rightNextNe rightTail =>
          by_cases hedge : leftEdge = rightEdge
          · subst rightEdge
            cases leftSource
            cases rightSource
            have htailNe :
                (⟨leftTailDepth, leftTail⟩ :
                    AnyFirstPassage (edgeSource leftEdge)) ≠
                  ⟨rightTailDepth, rightTail⟩ := by
              intro htail
              apply hne
              cases htail
              rfl
            have htail :=
              inductionHypothesis rightTail htailNe
            exact
              (finiteWordLowerL1_packing_cons_iff
                leftEdge leftTarget rightTarget
                rfl rfl
                leftTail.toFiniteWord
                rightTail.toFiniteWord).2 htail
          · exact
              hdivergent
                (.step leftEdge leftTarget leftSource
                  leftNextNe leftTail)
                (.step rightEdge rightTarget rightSource
                  rightNextNe rightTail)
                hedge

/--
The first-divergent-head interface implies the complete all-depth
first-return `L¹` packing theorem.
-/
theorem firstReturnLowerL1Packing_of_firstDivergentEdge
    (hdivergent : FirstDivergentEdgeLowerL1Packing) :
    FirstReturnLowerL1Packing := by
  intro left right hne
  exact
    firstPassageLowerL1Packing_of_ne
      hdivergent left.2 right.2 hne

/--
Hence the same first-divergent-head interface implies the original
max-barrier barycentric packing theorem.
-/
theorem firstReturnBarycentricPacking_of_firstDivergentEdge
    (hdivergent : FirstDivergentEdgeLowerL1Packing) :
    FirstReturnBarycentricPacking :=
  firstReturnBarycentricPacking_iff_lowerL1.mpr
    (firstReturnLowerL1Packing_of_firstDivergentEdge
      hdivergent)

/--
Requested end-to-end reduction: it is enough to prove barycentric packing
only for pairs whose first occurrence edges already diverge.  Every shared
prefix is removed by exact contraction cancellation.
-/
theorem firstReturnBarycentricPacking_of_firstDivergentEdgeBarycentricPacking
    (hdivergent : FirstDivergentEdgeBarycentricPacking) :
    FirstReturnBarycentricPacking :=
  firstReturnBarycentricPacking_of_firstDivergentEdge hdivergent

end

end EEPRH.HatHull.CAPFWindowFirstReturnPackingReduction
