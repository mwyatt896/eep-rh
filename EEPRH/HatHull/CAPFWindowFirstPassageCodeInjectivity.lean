import EEPRH.HatHull.CAPFWindowFirstPassageZeroCollision
import EEPRH.HatHull.CAPWindowFiniteCoefficientCoding

/-!
# First-passage zero collision as exact finite-word code injectivity

`CAPFWindowFirstPassageZeroCollision` identifies a zero terminal collision
with equality of two recursively deflated stopped-path codes.  This file
connects those normalized codes to the ordinary integral coefficient code of
the corresponding equal-depth CAP occurrence words.

The result is an exact reformulation of the remaining theorem.  A zero
collision exists if and only if two genuinely divergent simultaneous
first-passage paths have the same rank-four finite-word coefficient.  No
depth cutoff, floating-point geometry, or sampled cover occurs here.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageCodeInjectivity

open CAPReturnFourierModule
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPWindowFiniteCoding
open CAPWindowFiniteCoefficientCoding
open CAPFWindowFirstReturn
open CAPFWindowFirstPassageTerminalPacking
open CAPFWindowFirstPassageTerminalHexTable
open CAPFWindowFirstPassageZeroCollision

noncomputable section

/-! ## Snoc and exact inflation scale -/

/-- Append one authenticated incoming occurrence to the terminal end of a
typed finite word.  This is the snoc operation dual to the head-recursive
constructor of `CAPWindowFiniteWord`. -/
def appendWindowEdge :
    {depth : ℕ} →
      {initial terminal next : CAPWindowClass} →
      CAPWindowFiniteWord depth initial terminal →
      (edge : CAPWindowEdge) →
      edgeTarget edge = terminal →
      edgeSource edge = next →
      CAPWindowFiniteWord (depth + 1) initial next
  | _, _, _, _, .nil component, edge, target_eq, source_eq =>
      .cons edge target_eq source_eq (.nil _)
  | _, _, _, _, .cons head headTarget headSource tail,
      edge, target_eq, source_eq =>
      .cons head headTarget headSource
        (appendWindowEdge tail edge target_eq source_eq)

/-- Exact `n`-fold Hat inflation on the rank-four coefficient carrier. -/
def inflateCoefficientN : ℕ → CAPCoeff → CAPCoeff
  | 0, coefficient => coefficient
  | depth + 1, coefficient =>
      capInflate (inflateCoefficientN depth coefficient)

@[simp] theorem inflateCoefficientN_zero
    (coefficient : CAPCoeff) :
    inflateCoefficientN 0 coefficient = coefficient :=
  rfl

@[simp] theorem inflateCoefficientN_succ
    (depth : ℕ)
    (coefficient : CAPCoeff) :
    inflateCoefficientN (depth + 1) coefficient =
      capInflate (inflateCoefficientN depth coefficient) :=
  rfl

theorem inflateCoefficientN_add
    (depth : ℕ)
    (left right : CAPCoeff) :
    inflateCoefficientN depth (left + right) =
      inflateCoefficientN depth left +
        inflateCoefficientN depth right := by
  induction depth with
  | zero => rfl
  | succ depth inductionHypothesis =>
      simp only [inflateCoefficientN_succ,
        inductionHypothesis, map_add]

theorem inflateCoefficientN_deflate_succ
    (depth : ℕ)
    (coefficient : CAPCoeff) :
    inflateCoefficientN (depth + 1)
        (capDeflate coefficient) =
      inflateCoefficientN depth coefficient := by
  induction depth with
  | zero =>
      simp only [inflateCoefficientN_succ,
        inflateCoefficientN_zero,
        capInflate_capDeflate]
  | succ depth inductionHypothesis =>
      change
        capInflate
            (inflateCoefficientN (depth + 1)
              (capDeflate coefficient)) =
          capInflate (inflateCoefficientN depth coefficient)
      exact congrArg capInflate inductionHypothesis

theorem inflateCoefficientN_injective
    (depth : ℕ) :
    Function.Injective (inflateCoefficientN depth) := by
  induction depth with
  | zero =>
      intro left right equality
      exact equality
  | succ depth inductionHypothesis =>
      intro left right equality
      apply inductionHypothesis
      have := congrArg capDeflate equality
      simpa only [inflateCoefficientN_succ,
        capDeflate_capInflate] using this

/-- Snoc adds the new occurrence digit at precisely the old word's inflation
level. -/
theorem windowWordCoefficient_appendWindowEdge
    {depth : ℕ}
    {initial terminal next : CAPWindowClass}
    (word : CAPWindowFiniteWord depth initial terminal)
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = terminal)
    (source_eq : edgeSource edge = next) :
    windowWordCoefficient
        (appendWindowEdge word edge target_eq source_eq) =
      windowWordCoefficient word +
        inflateCoefficientN depth
          (edgeCoefficientTranslation edge) := by
  induction word with
  | nil component =>
      simp [appendWindowEdge, windowWordCoefficient,
        inflateCoefficientN]
  | @cons tailDepth initial middle terminal head
      headTarget headSource tail inductionHypothesis =>
      simp only [appendWindowEdge, windowWordCoefficient,
        inductionHypothesis, inflateCoefficientN_succ,
        map_add]
      abel

/-! ## Stopped paths as ordinary integral occurrence words -/

/-- The common initial oriented window of a stopped divergent pair. -/
def stoppedPairInitial :
    {depth : ℕ} →
      {leftCurrent rightCurrent : CAPWindowClass} →
      StoppedDivergentPathPair depth leftCurrent rightCurrent →
      CAPWindowClass
  | _, _, _, .first leftEdge _ _ _ => edgeTarget leftEdge
  | _, _, _, .step path _ _ _ _ => stoppedPairInitial path

/-- The left stopped path as an ordinary exact typed finite word. -/
def stoppedLeftWord :
    {depth : ℕ} →
      {leftCurrent rightCurrent : CAPWindowClass} →
      (pair : StoppedDivergentPathPair
        depth leftCurrent rightCurrent) →
      CAPWindowFiniteWord depth
        (stoppedPairInitial pair) leftCurrent
  | _, _, _, .first leftEdge _ _ _ =>
      .cons leftEdge rfl rfl (.nil _)
  | _, _, _, .step path _ _ leftEdge _ =>
      appendWindowEdge (stoppedLeftWord path)
        leftEdge.1 leftEdge.2 rfl

/-- The right stopped path as an ordinary exact typed finite word. -/
def stoppedRightWord :
    {depth : ℕ} →
      {leftCurrent rightCurrent : CAPWindowClass} →
      (pair : StoppedDivergentPathPair
        depth leftCurrent rightCurrent) →
      CAPWindowFiniteWord depth
        (stoppedPairInitial pair) rightCurrent
  | _, _, _, .first leftEdge rightEdge sameTarget _ =>
      .cons rightEdge sameTarget.symm rfl (.nil _)
  | _, _, _, .step path _ _ _ rightEdge =>
      appendWindowEdge (stoppedRightWord path)
        rightEdge.1 rightEdge.2 rfl

/-- The unequal first left occurrence retained by a stopped pair. -/
def stoppedLeftHeadEdge :
    {depth : ℕ} →
      {leftCurrent rightCurrent : CAPWindowClass} →
      StoppedDivergentPathPair depth leftCurrent rightCurrent →
      CAPWindowEdge
  | _, _, _, .first leftEdge _ _ _ => leftEdge
  | _, _, _, .step path _ _ _ _ => stoppedLeftHeadEdge path

/-- The unequal first right occurrence retained by a stopped pair. -/
def stoppedRightHeadEdge :
    {depth : ℕ} →
      {leftCurrent rightCurrent : CAPWindowClass} →
      StoppedDivergentPathPair depth leftCurrent rightCurrent →
      CAPWindowEdge
  | _, _, _, .first _ rightEdge _ _ => rightEdge
  | _, _, _, .step path _ _ _ _ => stoppedRightHeadEdge path

/-- Divergence of the reconstructed ordinary paths is genuine at their
first occurrence edge. -/
theorem stoppedHeadEdges_ne
    {depth : ℕ}
    {leftCurrent rightCurrent : CAPWindowClass}
    (pair : StoppedDivergentPathPair
      depth leftCurrent rightCurrent) :
    stoppedLeftHeadEdge pair ≠ stoppedRightHeadEdge pair := by
  induction pair with
  | first leftEdge rightEdge sameTarget different =>
      exact different
  | step path left_not_terminal right_not_terminal
      leftEdge rightEdge inductionHypothesis =>
      exact inductionHypothesis

/-! ## Normalized and ordinary code equality -/

/-- Inflating a normalized left terminal code by the path depth recovers the
ordinary coefficient word exactly. -/
theorem inflate_stoppedLeftCode_eq_windowWordCoefficient
    {depth : ℕ}
    {leftCurrent rightCurrent : CAPWindowClass}
    (pair : StoppedDivergentPathPair
      depth leftCurrent rightCurrent) :
    inflateCoefficientN depth (stoppedLeftCode pair) =
      windowWordCoefficient (stoppedLeftWord pair) := by
  induction pair with
  | first leftEdge rightEdge sameTarget different =>
      simp [stoppedLeftCode, stoppedLeftWord,
        inflateCoefficientN, windowWordCoefficient]
  | @step depth leftCurrent rightCurrent path
      left_not_terminal right_not_terminal
      leftEdge rightEdge inductionHypothesis =>
      simp only [stoppedLeftCode, stoppedLeftWord,
        inflateCoefficientN_deflate_succ,
        inflateCoefficientN_add,
        inductionHypothesis]
      dsimp only [stoppedPairInitial]
      rw [windowWordCoefficient_appendWindowEdge
        (stoppedLeftWord path) leftEdge.1 leftEdge.2 rfl]

/-- Inflating a normalized right terminal code by the path depth recovers the
ordinary coefficient word exactly. -/
theorem inflate_stoppedRightCode_eq_windowWordCoefficient
    {depth : ℕ}
    {leftCurrent rightCurrent : CAPWindowClass}
    (pair : StoppedDivergentPathPair
      depth leftCurrent rightCurrent) :
    inflateCoefficientN depth (stoppedRightCode pair) =
      windowWordCoefficient (stoppedRightWord pair) := by
  induction pair with
  | first leftEdge rightEdge sameTarget different =>
      simp [stoppedRightCode, stoppedRightWord,
        inflateCoefficientN, windowWordCoefficient]
  | @step depth leftCurrent rightCurrent path
      left_not_terminal right_not_terminal
      leftEdge rightEdge inductionHypothesis =>
      simp only [stoppedRightCode, stoppedRightWord,
        inflateCoefficientN_deflate_succ,
        inflateCoefficientN_add,
        inductionHypothesis]
      dsimp only [stoppedPairInitial]
      rw [windowWordCoefficient_appendWindowEdge
        (stoppedRightWord path) rightEdge.1 rightEdge.2 rfl]

/-- Equality of normalized stopped codes is exactly equality of the two
ordinary coefficient word codes.  The reverse direction uses injectivity of
the invertible Hat inflation action, not coordinates or numerical sampling. -/
theorem stoppedCodes_eq_iff_windowWordCoefficients_eq
    {depth : ℕ}
    {leftCurrent rightCurrent : CAPWindowClass}
    (pair : StoppedDivergentPathPair
      depth leftCurrent rightCurrent) :
    stoppedLeftCode pair = stoppedRightCode pair ↔
      windowWordCoefficient (stoppedLeftWord pair) =
        windowWordCoefficient (stoppedRightWord pair) := by
  constructor
  · intro equality
    rw [← inflate_stoppedLeftCode_eq_windowWordCoefficient,
      ← inflate_stoppedRightCode_eq_windowWordCoefficient,
      equality]
  · intro equality
    apply inflateCoefficientN_injective depth
    simpa only [inflate_stoppedLeftCode_eq_windowWordCoefficient,
      inflate_stoppedRightCode_eq_windowWordCoefficient] using equality

/-! ## Exact injectivity boundary -/

/-- The exact finite-word injectivity statement left by the stopped
first-passage reduction.  Every quantified pair consists of equal-depth,
same-initial, simultaneous first-passage paths to `F0`, and its first edges
are unequal by `stoppedHeadEdges_ne`. -/
def FirstPassageFiniteWordCodeInjective : Prop :=
  ∀ (depth : ℕ)
    (pair : StoppedDivergentPathPair
      depth f0WindowClass f0WindowClass),
    windowWordCoefficient (stoppedLeftWord pair) ≠
      windowWordCoefficient (stoppedRightWord pair)

/-- The sharp zero-collision theorem is exactly finite-word coefficient-code
injectivity on the stopped first-passage language. -/
theorem firstPassageZeroCollisionFree_iff_finiteWordCodeInjective :
    FirstPassageZeroCollisionFree ↔
      FirstPassageFiniteWordCodeInjective := by
  rw [firstPassageZeroCollisionFree_iff_no_coefficientSingularPair]
  constructor
  · intro noSingular depth pair equality
    apply noSingular
    exact ⟨depth, pair,
      (stoppedCodes_eq_iff_windowWordCoefficients_eq pair).2 equality⟩
  · intro injective singular
    rcases singular with ⟨depth, pair, normalizedEquality⟩
    exact injective depth pair
      ((stoppedCodes_eq_iff_windowWordCoefficients_eq pair).1
        normalizedEquality)

/-- A direct code-injectivity proof closes the exact terminal zero state. -/
theorem firstPassageZeroCollisionFree_of_finiteWordCodeInjective
    (injective : FirstPassageFiniteWordCodeInjective) :
    FirstPassageZeroCollisionFree :=
  firstPassageZeroCollisionFree_iff_finiteWordCodeInjective.2 injective

end

end EEPRH.HatHull.CAPFWindowFirstPassageCodeInjectivity
