import EEPRH.HatHull.CAPFWindowRenewalMarkov
import EEPRH.HatHull.CAPFWindowFirstReturnWindowSeparation

/-!
# The `F⁰` non-return tail is null

This file connects the exact Perron-normalized backward kernel to the actual
CAP-window cylinders.  The proof has three layers.

* `BackwardPrefix` is the finite probability space of incoming occurrence
  prefixes.  Its total mass is one.
* Killing a prefix as soon as its source is `F⁰` gives an escape probability.
  The authenticated twelve-step route into `F⁰` removes a common positive
  amount of mass in every twelve-step block.
* `nonreturnSurvivor` is the corresponding nested geometric union of actual
  full-window cylinders.  Planar subadditivity and exact affine area scaling
  dominate its volume by the killed Markov mass.

The exact non-return tail from
`CAPFWindowFirstReturnWindowSeparation` lies in every survivor.  The geometric
block bound therefore makes it planar null.  No triangle approximation,
boundary regularity premise, finite sampling, or new dynamical assumption is
used.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowNonreturnTailNull

open scoped BigOperators
open Set
open MeasureTheory
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPWindowVolumeEquations
open CAPWindowInteriorDisjointness
open CAPWindowPrimitivity
open CAPFWindowFirstReturn
open CAPFWindowFirstReturnWindowSeparation
open CAPFWindowRenewalMarkov

noncomputable section

/-! ## Finite backward-prefix probability spaces -/

/--
An unterminalled backward prefix of fixed length.  At every step an incoming
occurrence of the current target is chosen and the process continues from its
source.
-/
def BackwardPrefix :
    (depth : ℕ) → CAPWindowClass → Type
  | 0, _ => PUnit
  | depth + 1, target =>
      Σ edge : IncomingEdge target,
        BackwardPrefix depth (edgeSource edge.1)

instance backwardPrefixFintype
    (depth : ℕ)
    (target : CAPWindowClass) :
    Fintype (BackwardPrefix depth target) := by
  induction depth generalizing target with
  | zero =>
      exact inferInstanceAs (Fintype PUnit)
  | succ depth inductionHypothesis =>
      exact
        inferInstanceAs
          (Fintype
            (Σ edge : IncomingEdge target,
              BackwardPrefix depth
                (edgeSource edge.1)))

/-- Terminal source component of a backward prefix. -/
def backwardPrefixTerminal :
    {depth : ℕ} →
      {target : CAPWindowClass} →
      BackwardPrefix depth target →
        CAPWindowClass
  | 0, target, _ => target
  | _ + 1, _, route =>
      backwardPrefixTerminal route.2

/-- Exact product of Perron-normalized edge probabilities along a prefix. -/
def backwardPrefixProbability :
    {depth : ℕ} →
      {target : CAPWindowClass} →
      BackwardPrefix depth target → ℝ
  | 0, _, _ => 1
  | _ + 1, target, route =>
      backwardKernel target route.1 *
        backwardPrefixProbability route.2

/-- Boolean record that every selected source component is different from
`F⁰`. -/
def BackwardPrefix.avoidsF0 :
    {depth : ℕ} →
      {target : CAPWindowClass} →
      BackwardPrefix depth target → Bool
  | 0, _, _ => true
  | _ + 1, _, route =>
      decide
          (edgeSource route.1.1 ≠ f0WindowClass) &&
        route.2.avoidsF0

theorem backwardPrefixProbability_nonneg
    {depth : ℕ}
    {target : CAPWindowClass}
    (route : BackwardPrefix depth target) :
    0 ≤ backwardPrefixProbability route := by
  induction depth using Nat.strong_induction_on
      generalizing target with
  | h depth inductionHypothesis =>
    cases depth with
    | zero =>
      simp [backwardPrefixProbability]
    | succ depth =>
      exact
        mul_nonneg
          (backwardKernel_nonneg target route.1)
          (inductionHypothesis depth
            (Nat.lt_succ_self depth) route.2)

/-- The full depth-`n` backward-prefix distribution has total mass one. -/
theorem sum_backwardPrefixProbability_eq_one
    (depth : ℕ)
    (target : CAPWindowClass) :
    (∑ route : BackwardPrefix depth target,
        backwardPrefixProbability route) = 1 := by
  induction depth generalizing target with
  | zero =>
      change (∑ _prefix : PUnit, (1 : ℝ)) = 1
      calc
        (∑ _prefix : PUnit, (1 : ℝ)) =
            (1 : ℝ) := Fintype.sum_unique _
        _ = 1 := rfl
  | succ depth inductionHypothesis =>
      change
        (∑ route :
            (Σ edge : IncomingEdge target,
              BackwardPrefix depth
                (edgeSource edge.1)),
          backwardKernel target route.1 *
            backwardPrefixProbability route.2) = 1
      rw [Fintype.sum_sigma]
      calc
        (∑ edge : IncomingEdge target,
            ∑ route :
                BackwardPrefix depth
                  (edgeSource edge.1),
              backwardKernel target edge *
                backwardPrefixProbability route) =
            ∑ edge : IncomingEdge target,
              backwardKernel target edge := by
          apply Finset.sum_congr rfl
          intro edge _
          rw [← Finset.mul_sum,
            inductionHypothesis, mul_one]
        _ = 1 := sum_backwardKernel_eq_one target

/-- Total mass of prefixes that have not yet returned to `F⁰`. -/
def escapeProbability
    (depth : ℕ)
    (target : CAPWindowClass) : ℝ :=
  ∑ route : BackwardPrefix depth target,
    if route.avoidsF0 then
      backwardPrefixProbability route
    else 0

theorem escapeProbability_nonneg
    (depth : ℕ)
    (target : CAPWindowClass) :
    0 ≤ escapeProbability depth target := by
  unfold escapeProbability
  exact Finset.sum_nonneg fun route _ => by
    split_ifs
    · exact backwardPrefixProbability_nonneg route
    · exact le_rfl

theorem escapeProbability_le_one
    (depth : ℕ)
    (target : CAPWindowClass) :
    escapeProbability depth target ≤ 1 := by
  rw [← sum_backwardPrefixProbability_eq_one depth target]
  unfold escapeProbability
  apply Finset.sum_le_sum
  intro route _
  split_ifs
  · exact le_rfl
  · exact backwardPrefixProbability_nonneg route

@[simp] theorem escapeProbability_zero
    (target : CAPWindowClass) :
    escapeProbability 0 target = 1 := by
  unfold escapeProbability
  change
    (∑ route : PUnit,
      if true then (1 : ℝ) else 0) = 1
  calc
    (∑ route : PUnit,
        if true then (1 : ℝ) else 0) =
      (if true then (1 : ℝ) else 0) :=
        Fintype.sum_unique _
    _ = 1 := rfl

theorem escapeProbability_succ
    (depth : ℕ)
    (target : CAPWindowClass) :
    escapeProbability (depth + 1) target =
      ∑ edge : IncomingEdge target,
        if edgeSource edge.1 = f0WindowClass then
          0
        else
          backwardKernel target edge *
            escapeProbability depth
              (edgeSource edge.1) := by
  unfold escapeProbability
  change
    (∑ route :
        (Σ edge : IncomingEdge target,
          BackwardPrefix depth
            (edgeSource edge.1)),
      if decide
            (edgeSource route.1.1 ≠ f0WindowClass) &&
          route.2.avoidsF0 then
        backwardKernel target route.1 *
          backwardPrefixProbability route.2
      else 0) =
      ∑ edge : IncomingEdge target,
        if edgeSource edge.1 = f0WindowClass then
          0
        else
          backwardKernel target edge *
            escapeProbability depth
              (edgeSource edge.1)
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro edge _
  by_cases hsource :
      edgeSource edge.1 = f0WindowClass
  · simp [hsource]
  · have hdecide :
        decide
            (edgeSource edge.1 ≠ f0WindowClass) =
          true := by
      simp [hsource]
    simp only [hsource, hdecide, Bool.true_and, ↓reduceIte]
    unfold escapeProbability
    calc
      (∑ route,
          if route.avoidsF0 = true then
            backwardKernel target edge *
              backwardPrefixProbability route
          else 0) =
          ∑ route,
            backwardKernel target edge *
              (if route.avoidsF0 = true then
                backwardPrefixProbability route
              else 0) := by
        apply Finset.sum_congr rfl
        intro route _
        by_cases havoid : route.avoidsF0 = true
        · simp [havoid]
        · simp [havoid]
      _ =
          backwardKernel target edge *
            ∑ route,
              if route.avoidsF0 = true then
                backwardPrefixProbability route
              else 0 := by
        rw [Finset.mul_sum]

/-! ## The authenticated twelve-step prefix -/

/--
Append one final incoming edge to a backward prefix.  Its target is the
current terminal component.
-/
def backwardPrefixSnoc :
    {depth : ℕ} →
      {target : CAPWindowClass} →
      (route : BackwardPrefix depth target) →
      IncomingEdge (backwardPrefixTerminal route) →
        BackwardPrefix (depth + 1) target
  | 0, _, _, edge => ⟨edge, PUnit.unit⟩
  | _ + 1, _, route, edge =>
      ⟨route.1, backwardPrefixSnoc route.2 edge⟩

theorem backwardPrefixTerminal_snoc
    {depth : ℕ}
    {target : CAPWindowClass}
    (route : BackwardPrefix depth target)
    (edge :
      IncomingEdge (backwardPrefixTerminal route)) :
    backwardPrefixTerminal
        (backwardPrefixSnoc route edge) =
      edgeSource edge.1 := by
  induction depth generalizing target with
  | zero =>
      rfl
  | succ depth inductionHypothesis =>
      exact inductionHypothesis route.2 edge

theorem backwardPrefixProbability_snoc
    {depth : ℕ}
    {target : CAPWindowClass}
    (route : BackwardPrefix depth target)
    (edge :
      IncomingEdge (backwardPrefixTerminal route)) :
    backwardPrefixProbability
        (backwardPrefixSnoc route edge) =
      backwardPrefixProbability route *
        backwardKernel
          (backwardPrefixTerminal route) edge := by
  induction depth generalizing target with
  | zero =>
      rcases route with ⟨⟩
      simp [backwardPrefixSnoc,
        backwardPrefixProbability,
        backwardPrefixTerminal]
  | succ depth inductionHypothesis =>
      rcases route with ⟨head, tail⟩
      simp only [backwardPrefixSnoc,
        backwardPrefixProbability]
      change
        backwardKernel target head *
            backwardPrefixProbability
              (backwardPrefixSnoc tail edge) =
          (backwardKernel target head *
              backwardPrefixProbability tail) *
            backwardKernel
              (backwardPrefixTerminal tail) edge
      rw [inductionHypothesis tail edge]
      ring

/-- Reverse a typed forward source-table path into its incoming-prefix
presentation, retaining the terminal-source proof. -/
def reversePathPrefixWithTerminal
    {source target : CAPWindowClass}
    (path : CAPWindowPath source target) :
    {route : BackwardPrefix path.length target //
      backwardPrefixTerminal route = source} := by
  induction path with
  | nil state =>
      exact ⟨PUnit.unit, rfl⟩
  | cons edge tail inductionHypothesis =>
      let incoming :
          IncomingEdge
            (backwardPrefixTerminal
              inductionHypothesis.1) :=
        ⟨edge, by
          simpa using inductionHypothesis.2.symm⟩
      change
        {route :
            BackwardPrefix (tail.length + 1) _ //
          backwardPrefixTerminal route =
            edgeSource edge}
      refine
        ⟨backwardPrefixSnoc
            inductionHypothesis.1 incoming,
          ?_⟩
      rw [backwardPrefixTerminal_snoc]

/-- Reverse prefix without the bundled terminal proof. -/
def reversePathPrefix
    {source target : CAPWindowClass}
    (path : CAPWindowPath source target) :
    BackwardPrefix path.length target :=
  (reversePathPrefixWithTerminal path).1

/-- The reversed prefix ends at the forward source. -/
theorem reversePathPrefix_terminal
    {source target : CAPWindowClass}
    (path : CAPWindowPath source target) :
    backwardPrefixTerminal
        (reversePathPrefix path) = source := by
  exact (reversePathPrefixWithTerminal path).2

/-- Reversal preserves the exact product probability. -/
theorem backwardPrefixProbability_eq
    {depth : ℕ}
    {target : CAPWindowClass}
    (route : BackwardPrefix depth target) :
    backwardPrefixProbability route =
      (AnalyticEEP.NativeHatFrequencyModule.etaConjReal ^
          2) ^ depth *
        renewalStateWeight
          (backwardPrefixTerminal route) /
          renewalStateWeight target := by
  induction depth generalizing target with
  | zero =>
      rcases route with ⟨⟩
      simp [backwardPrefixProbability,
        backwardPrefixTerminal,
        renewalStateWeight_pos target |>.ne']
  | succ depth inductionHypothesis =>
      rcases route with ⟨edge, tail⟩
      simp only [backwardPrefixProbability,
        backwardPrefixTerminal]
      rw [inductionHypothesis]
      unfold backwardKernel
      have hsource :
          renewalStateWeight (edgeSource edge.1) ≠ 0 :=
        ne_of_gt
          (renewalStateWeight_pos
            (edgeSource edge.1))
      have htarget :
          renewalStateWeight target ≠ 0 :=
        ne_of_gt (renewalStateWeight_pos target)
      field_simp
      rw [pow_succ']
      ring

theorem reversePathPrefix_probability
    {source target : CAPWindowClass}
    (path : CAPWindowPath source target) :
    backwardPrefixProbability
        (reversePathPrefix path) =
      reversePathProbability path := by
  rw [backwardPrefixProbability_eq,
    reversePathPrefix_terminal,
    reversePathProbability_eq]

/--
Every positive escaping prefix has terminal source different from `F⁰`.
-/
theorem backwardPrefixTerminal_ne_f0_of_avoids
    {depth : ℕ}
    {target : CAPWindowClass}
    (route : BackwardPrefix (depth + 1) target)
    (havoid : route.avoidsF0 = true) :
    backwardPrefixTerminal route ≠ f0WindowClass := by
  induction depth using Nat.strong_induction_on
      generalizing target with
  | h depth inductionHypothesis =>
    rcases route with ⟨edge, tail⟩
    cases depth with
    | zero =>
        simp only [BackwardPrefix.avoidsF0,
          Bool.and_eq_true, decide_eq_true_eq] at havoid
        simpa [backwardPrefixTerminal] using havoid.1
    | succ depth =>
        change
          (decide
              (edgeSource edge.1 ≠ f0WindowClass) &&
            tail.avoidsF0) = true at havoid
        rw [Bool.and_eq_true] at havoid
        exact
          inductionHypothesis depth
            (Nat.lt_succ_self depth) tail havoid.2

theorem backwardPrefixTerminal_ne_f0_of_positive_avoids
    {depth : ℕ}
    {target : CAPWindowClass}
    (route : BackwardPrefix depth target)
    (hpositive : 0 < depth)
    (havoid : route.avoidsF0 = true) :
    backwardPrefixTerminal route ≠ f0WindowClass := by
  cases depth with
  | zero =>
      simp at hpositive
  | succ depth =>
      exact
        backwardPrefixTerminal_ne_f0_of_avoids
          route havoid

/--
A positive reversed path whose forward source is `F⁰` cannot be an escaping
prefix, since its final selected source is exactly `F⁰`.
-/
theorem reversePathPrefix_avoidsF0_eq_false
    {target : CAPWindowClass}
    (path : CAPWindowPath f0WindowClass target)
    (hpositive : 0 < path.length) :
    (reversePathPrefix path).avoidsF0 = false := by
  apply Bool.eq_false_of_not_eq_true
  intro htrue
  have hne :=
    backwardPrefixTerminal_ne_f0_of_positive_avoids
      (reversePathPrefix path)
      hpositive htrue
  apply hne
  exact reversePathPrefix_terminal path

/--
The escaping mass plus the mass of any one killed prefix is at most the full
probability one.
-/
theorem escapeProbability_add_killed_le_one
    {depth : ℕ}
    {target : CAPWindowClass}
    (killed : BackwardPrefix depth target)
    (hkilled : killed.avoidsF0 = false) :
    escapeProbability depth target +
        backwardPrefixProbability killed ≤ 1 := by
  classical
  rw [← sum_backwardPrefixProbability_eq_one depth target]
  unfold escapeProbability
  calc
    (∑ route : BackwardPrefix depth target,
          if route.avoidsF0 then
            backwardPrefixProbability route
          else 0) +
        backwardPrefixProbability killed =
      (∑ route : BackwardPrefix depth target,
          ((if route.avoidsF0 then
                backwardPrefixProbability route
              else 0) +
            (if route = killed then
                backwardPrefixProbability killed
              else 0))) := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp
    _ ≤
      ∑ route : BackwardPrefix depth target,
        backwardPrefixProbability route := by
      apply Finset.sum_le_sum
      intro route _
      by_cases heq : route = killed
      · subst route
        simp [hkilled]
      · simp only [heq, ↓reduceIte, add_zero]
        by_cases havoid : route.avoidsF0 = true
        · simp [havoid]
        · simp [havoid,
            backwardPrefixProbability_nonneg route]

/--
Every twelve-step block loses at least the common authenticated return mass.
-/
theorem escapeProbability_twelve_le_factor
    (target : CAPWindowClass) :
    escapeProbability 12 target ≤ twelveStepEscapeFactor := by
  obtain ⟨path, hlength, hlower⟩ :=
    exists_uniform_twelve_step_return_route target
  have hpositive : 0 < path.length := by
    omega
  have hkilled :
      (reversePathPrefix path).avoidsF0 = false :=
    reversePathPrefix_avoidsF0_eq_false path hpositive
  have hmass :=
    escapeProbability_add_killed_le_one
      (reversePathPrefix path) hkilled
  rw [reversePathPrefix_probability] at hmass
  unfold twelveStepEscapeFactor
  rw [hlength] at hmass
  linarith

/-! ## Block iteration of the killed kernel -/

/-- One backward Perron step, killed whenever its selected source is `F⁰`. -/
def killedTransfer
    (function : CAPWindowClass → ℝ)
    (target : CAPWindowClass) : ℝ :=
  ∑ edge : IncomingEdge target,
    if edgeSource edge.1 = f0WindowClass then
      0
    else
      backwardKernel target edge *
        function (edgeSource edge.1)

/-- Iteration of the killed transfer operator. -/
def killedTransferIterate :
    ℕ → (CAPWindowClass → ℝ) →
      CAPWindowClass → ℝ
  | 0, function => function
  | depth + 1, function =>
      killedTransfer
        (killedTransferIterate depth function)

theorem escapeProbability_eq_killedTransferIterate
    (depth : ℕ)
    (target : CAPWindowClass) :
    escapeProbability depth target =
      killedTransferIterate depth (fun _ => 1) target := by
  induction depth generalizing target with
  | zero =>
      simp [killedTransferIterate]
  | succ depth inductionHypothesis =>
      rw [escapeProbability_succ]
      simp only [killedTransferIterate, killedTransfer]
      apply Finset.sum_congr rfl
      intro edge _
      by_cases hsource :
          edgeSource edge.1 = f0WindowClass
      · simp [hsource]
      · simp [hsource,
          inductionHypothesis (edgeSource edge.1)]

theorem killedTransfer_mono
    {left right : CAPWindowClass → ℝ}
    (hle : ∀ state, left state ≤ right state)
    (target : CAPWindowClass) :
    killedTransfer left target ≤
      killedTransfer right target := by
  unfold killedTransfer
  apply Finset.sum_le_sum
  intro edge _
  by_cases hsource :
      edgeSource edge.1 = f0WindowClass
  · simp [hsource]
  · simp only [hsource, ↓reduceIte]
    exact
      mul_le_mul_of_nonneg_left
        (hle (edgeSource edge.1))
        (backwardKernel_nonneg target edge)

theorem killedTransferIterate_mono
    (depth : ℕ)
    {left right : CAPWindowClass → ℝ}
    (hle : ∀ state, left state ≤ right state)
    (target : CAPWindowClass) :
    killedTransferIterate depth left target ≤
      killedTransferIterate depth right target := by
  induction depth generalizing target with
  | zero =>
      exact hle target
  | succ depth inductionHypothesis =>
      exact
        killedTransfer_mono
          (fun state =>
            inductionHypothesis state)
          target

theorem killedTransfer_smul
    (scalar : ℝ)
    (function : CAPWindowClass → ℝ)
    (target : CAPWindowClass) :
    killedTransfer (fun state =>
        scalar * function state) target =
      scalar * killedTransfer function target := by
  unfold killedTransfer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro edge _
  by_cases hsource :
      edgeSource edge.1 = f0WindowClass
  · simp [hsource]
  · simp [hsource]
    ring

theorem killedTransferIterate_smul
    (depth : ℕ)
    (scalar : ℝ)
    (function : CAPWindowClass → ℝ)
    (target : CAPWindowClass) :
    killedTransferIterate depth
        (fun state => scalar * function state) target =
      scalar *
        killedTransferIterate depth function target := by
  induction depth generalizing target with
  | zero =>
      rfl
  | succ depth inductionHypothesis =>
      simp only [killedTransferIterate]
      rw [show
          killedTransferIterate depth
              (fun state => scalar * function state) =
            fun state =>
              scalar *
                killedTransferIterate depth function state by
        funext state
        exact inductionHypothesis state]
      exact killedTransfer_smul scalar _ target

theorem killedTransferIterate_add
    (left right : ℕ)
    (function : CAPWindowClass → ℝ)
    (target : CAPWindowClass) :
    killedTransferIterate (left + right)
        function target =
      killedTransferIterate left
        (killedTransferIterate right function) target := by
  induction left generalizing target with
  | zero =>
      simp [killedTransferIterate]
  | succ left inductionHypothesis =>
      simp only [Nat.succ_add, killedTransferIterate]
      unfold killedTransfer
      apply Finset.sum_congr rfl
      intro edge _
      by_cases hsource :
          edgeSource edge.1 = f0WindowClass
      · simp [hsource]
      · simp [hsource,
          inductionHypothesis (edgeSource edge.1)]

/--
The killed mass after `b` complete twelve-step blocks is bounded by the
geometric escape envelope.
-/
theorem escapeProbability_twelve_mul_le_pow
    (blocks : ℕ)
    (target : CAPWindowClass) :
    escapeProbability (12 * blocks) target ≤
      twelveStepEscapeFactor ^ blocks := by
  induction blocks generalizing target with
  | zero =>
      simp
  | succ blocks inductionHypothesis =>
      rw [escapeProbability_eq_killedTransferIterate]
      have hlength :
          12 * (blocks + 1) =
            12 + 12 * blocks := by omega
      rw [hlength,
        killedTransferIterate_add]
      have hmono :
          killedTransferIterate 12
              (killedTransferIterate
                (12 * blocks) (fun _ => 1))
              target ≤
            killedTransferIterate 12
              (fun _ =>
                twelveStepEscapeFactor ^ blocks)
              target := by
        apply killedTransferIterate_mono
        intro state
        rw [←
          escapeProbability_eq_killedTransferIterate]
        exact inductionHypothesis state
      calc
        killedTransferIterate 12
              (killedTransferIterate
                (12 * blocks) (fun _ => 1))
              target ≤
            killedTransferIterate 12
              (fun _ =>
                twelveStepEscapeFactor ^ blocks)
              target := hmono
        _ =
            twelveStepEscapeFactor ^ blocks *
              escapeProbability 12 target := by
          rw [show
              (fun _ : CAPWindowClass =>
                twelveStepEscapeFactor ^ blocks) =
              (fun state =>
                twelveStepEscapeFactor ^ blocks *
                  (fun _ : CAPWindowClass => (1 : ℝ))
                    state) by
            funext state
            simp]
          rw [killedTransferIterate_smul,
            ← escapeProbability_eq_killedTransferIterate]
        _ ≤
            twelveStepEscapeFactor ^ blocks *
              twelveStepEscapeFactor := by
          exact
            mul_le_mul_of_nonneg_left
              (escapeProbability_twelve_le_factor target)
              (pow_nonneg
                twelveStepEscapeFactor_nonneg blocks)
        _ =
            twelveStepEscapeFactor ^ (blocks + 1) := by
          rw [pow_succ]

/-! ## Nested actual-window survivor sets -/

/--
Points of one component that admit a backward prefix of length `depth`
without selecting `F⁰` as a source.
-/
def nonreturnSurvivor :
    ℕ → CAPWindowClass → Set CAPProjectionPlane
  | 0, target =>
      (capInternalWindows target :
        Set CAPProjectionPlane)
  | depth + 1, target =>
      ⋃ edge : IncomingEdge target,
        if edgeSource edge.1 = f0WindowClass then
          ∅
        else
          edgeAffine edge.1 ''
            nonreturnSurvivor depth
              (edgeSource edge.1)

theorem isCompact_nonreturnSurvivor
    (depth : ℕ)
    (target : CAPWindowClass) :
    IsCompact (nonreturnSurvivor depth target) := by
  induction depth generalizing target with
  | zero =>
      exact (capInternalWindows target).isCompact
  | succ depth inductionHypothesis =>
      apply isCompact_iUnion
      intro edge
      by_cases hsource :
          edgeSource edge.1 = f0WindowClass
      · simp [hsource]
      · simp only [hsource, ↓reduceIte]
        exact
          (inductionHypothesis (edgeSource edge.1)).image
            (continuous_edgeAffine edge.1)

/-- Exact real planar scaling for an arbitrary compact body under one CAP
edge map. -/
theorem volumeReal_edgeAffine_image
    (edge : CAPWindowEdge)
    (body : Set CAPProjectionPlane) :
    volume.real (edgeAffine edge '' body) =
      AnalyticEEP.NativeHatFrequencyModule.etaConjReal ^
          2 *
        volume.real body := by
  rw [Measure.real_def, volume_edgeAffine_image,
    ENNReal.toReal_mul]
  have hetaNorm :
      ‖AnalyticEEP.NativeHatFrequencyModule.etaConjReal‖ =
        AnalyticEEP.NativeHatFrequencyModule.etaConjReal :=
    abs_of_pos
      AnalyticEEP.NativeHatFrequencyModule.etaConjReal_pos
  congr 1
  simp [hetaNorm]

/-- A common finite scale dominating every component area by its positive
Perron state weight. -/
def survivorVolumeScale : ℝ :=
  ∑ state : CAPWindowClass,
    componentWindowVolumeReal state /
      renewalStateWeight state

theorem componentWindowVolumeReal_nonneg
    (state : CAPWindowClass) :
    0 ≤ componentWindowVolumeReal state :=
  MeasureTheory.measureReal_nonneg

theorem survivorVolumeScale_nonneg :
    0 ≤ survivorVolumeScale := by
  unfold survivorVolumeScale
  exact Finset.sum_nonneg fun state _ =>
    div_nonneg
      (componentWindowVolumeReal_nonneg state)
      (renewalStateWeight_pos state).le

theorem componentWindowVolumeReal_le_scaledWeight
    (state : CAPWindowClass) :
    componentWindowVolumeReal state ≤
      survivorVolumeScale *
        renewalStateWeight state := by
  have hratio :
      componentWindowVolumeReal state /
          renewalStateWeight state ≤
        survivorVolumeScale := by
    unfold survivorVolumeScale
    exact
      Finset.single_le_sum
        (fun candidate _ =>
          div_nonneg
            (componentWindowVolumeReal_nonneg candidate)
            (renewalStateWeight_pos candidate).le)
        (Finset.mem_univ state)
  calc
    componentWindowVolumeReal state =
        componentWindowVolumeReal state /
            renewalStateWeight state *
          renewalStateWeight state := by
      rw [div_mul_cancel₀ _
        (ne_of_gt (renewalStateWeight_pos state))]
    _ ≤
        survivorVolumeScale *
          renewalStateWeight state :=
      mul_le_mul_of_nonneg_right hratio
        (renewalStateWeight_pos state).le

/--
The real area of every actual survivor is dominated by the killed Perron
mass with one common finite scale.
-/
theorem volumeReal_nonreturnSurvivor_le
    (depth : ℕ)
    (target : CAPWindowClass) :
    volume.real (nonreturnSurvivor depth target) ≤
      survivorVolumeScale *
        renewalStateWeight target *
          escapeProbability depth target := by
  induction depth generalizing target with
  | zero =>
      simp only [nonreturnSurvivor,
        escapeProbability_zero, mul_one]
      exact componentWindowVolumeReal_le_scaledWeight target
  | succ depth inductionHypothesis =>
      calc
        volume.real
            (nonreturnSurvivor (depth + 1) target) ≤
          ∑ edge : IncomingEdge target,
            volume.real
              (if edgeSource edge.1 = f0WindowClass then
                ∅
              else
                edgeAffine edge.1 ''
                  nonreturnSurvivor depth
                    (edgeSource edge.1)) := by
          exact
            MeasureTheory.measureReal_iUnion_fintype_le _
        _ ≤
          ∑ edge : IncomingEdge target,
            if edgeSource edge.1 = f0WindowClass then
              0
            else
              AnalyticEEP.NativeHatFrequencyModule.etaConjReal ^
                  2 *
                (survivorVolumeScale *
                  renewalStateWeight
                    (edgeSource edge.1) *
                  escapeProbability depth
                    (edgeSource edge.1)) := by
          apply Finset.sum_le_sum
          intro edge _
          by_cases hsource :
              edgeSource edge.1 = f0WindowClass
          · simp [hsource]
          · simp only [hsource, ↓reduceIte]
            rw [volumeReal_edgeAffine_image]
            exact
              mul_le_mul_of_nonneg_left
                (inductionHypothesis
                  (edgeSource edge.1))
                (sq_nonneg _)
        _ =
          survivorVolumeScale *
            renewalStateWeight target *
              escapeProbability (depth + 1) target := by
          rw [escapeProbability_succ]
          unfold backwardKernel
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro edge _
          by_cases hsource :
              edgeSource edge.1 = f0WindowClass
          · simp [hsource]
          · simp only [hsource, ↓reduceIte]
            have htarget :
                renewalStateWeight target ≠ 0 :=
              ne_of_gt (renewalStateWeight_pos target)
            field_simp

/-! ## The exact first-passage core lies in every survivor -/

/-- Union of every finite genuine first-passage cylinder from one component
to `F⁰`. -/
def firstPassageWindowUnion
    (initial : CAPWindowClass) :
    Set CAPProjectionPlane :=
  ⋃ word : AnyFirstPassage initial,
    anyFirstPassageWindowCylinder word

/-- Points in one full component window admitting no finite first passage to
`F⁰`. -/
def firstPassageNonreturnCore
    (initial : CAPWindowClass) :
    Set CAPProjectionPlane :=
  (capInternalWindows initial :
    Set CAPProjectionPlane) \
      firstPassageWindowUnion initial

theorem firstPassageNonreturnCore_subset_survivor
    (depth : ℕ)
    (initial : CAPWindowClass) :
    firstPassageNonreturnCore initial ⊆
      nonreturnSurvivor depth initial := by
  induction depth generalizing initial with
  | zero =>
      intro point membership
      exact membership.1
  | succ depth inductionHypothesis =>
      intro point membership
      have hwindow :
          point ∈
            (capInternalWindows initial :
              Set CAPProjectionPlane) :=
        membership.1
      rw [capInternalWindows_eq_iUnion_siblingImage]
        at hwindow
      rcases Set.mem_iUnion.1 hwindow with
        ⟨edge, sourcePoint, sourceMembership,
          point_eq⟩
      by_cases hsource :
          edgeSource edge.1 = f0WindowClass
      · exfalso
        apply membership.2
        rw [firstPassageWindowUnion]
        let word :
            AnyFirstPassage initial :=
          ⟨1,
            .finish edge.1 edge.2 hsource⟩
        exact Set.mem_iUnion.2
          ⟨word, by
            change
              point ∈
                edgeAffine edge.1 ''
                  (capInternalWindows
                    f0WindowClass :
                      Set CAPProjectionPlane)
            exact
              ⟨sourcePoint, by
                simpa [hsource] using sourceMembership,
                point_eq⟩⟩
      · have hsourceCore :
            sourcePoint ∈
              firstPassageNonreturnCore
                (edgeSource edge.1) := by
          refine ⟨sourceMembership, ?_⟩
          intro hpassage
          apply membership.2
          rw [firstPassageWindowUnion] at hpassage ⊢
          rcases Set.mem_iUnion.1 hpassage with
            ⟨tailWord, htailWord⟩
          rcases tailWord with ⟨tailDepth, tailWord⟩
          let word :
              AnyFirstPassage initial :=
            ⟨tailDepth + 1,
              .step edge.1 edge.2 rfl hsource
                tailWord⟩
          refine Set.mem_iUnion.2 ⟨word, ?_⟩
          dsimp [word, anyFirstPassageWindowCylinder]
          rw [firstPassageWindowCylinder_step]
          exact
            ⟨sourcePoint, htailWord, point_eq⟩
        have hsourceSurvivor :=
          inductionHypothesis
            (edgeSource edge.1) hsourceCore
        rw [nonreturnSurvivor]
        exact
          Set.mem_iUnion.2
            ⟨edge, by
              simp only [hsource, ↓reduceIte]
              exact
                ⟨sourcePoint, hsourceSurvivor,
                  point_eq⟩⟩

/-- At the distinguished initial component, the generalized non-return core
is definitionally the exact non-return tail. -/
theorem firstPassageNonreturnCore_f0 :
    firstPassageNonreturnCore f0WindowClass =
      firstReturnNonreturnTail := by
  rfl

theorem firstReturnNonreturnTail_subset_survivor
    (depth : ℕ) :
    firstReturnNonreturnTail ⊆
      nonreturnSurvivor depth f0WindowClass := by
  rw [← firstPassageNonreturnCore_f0]
  exact
    firstPassageNonreturnCore_subset_survivor
      depth f0WindowClass

/-! ## Nullity of the exact non-return tail -/

theorem volumeReal_firstReturnNonreturnTail_eq_zero :
    volume.real firstReturnNonreturnTail = 0 := by
  let amplitude : ℝ :=
    survivorVolumeScale *
      renewalStateWeight f0WindowClass
  have hamplitude_nonneg :
      0 ≤ amplitude := by
    exact mul_nonneg survivorVolumeScale_nonneg
      (renewalStateWeight_pos f0WindowClass).le
  have hupper :
      ∀ blocks : ℕ,
        volume.real firstReturnNonreturnTail ≤
          amplitude *
            twelveStepEscapeFactor ^ blocks := by
    intro blocks
    calc
      volume.real firstReturnNonreturnTail ≤
          volume.real
            (nonreturnSurvivor
              (12 * blocks) f0WindowClass) := by
        exact
          MeasureTheory.measureReal_mono
            (firstReturnNonreturnTail_subset_survivor
              (12 * blocks))
            ((isCompact_nonreturnSurvivor
              (12 * blocks) f0WindowClass).measure_lt_top.ne)
      _ ≤
          survivorVolumeScale *
            renewalStateWeight f0WindowClass *
              escapeProbability
                (12 * blocks) f0WindowClass :=
        volumeReal_nonreturnSurvivor_le
          (12 * blocks) f0WindowClass
      _ ≤
          amplitude *
            twelveStepEscapeFactor ^ blocks := by
        exact
          mul_le_mul_of_nonneg_left
            (escapeProbability_twelve_mul_le_pow
              blocks f0WindowClass)
            hamplitude_nonneg
  have hboundTendsto :
      Filter.Tendsto
        (fun blocks : ℕ =>
          amplitude *
            twelveStepEscapeFactor ^ blocks)
        Filter.atTop (nhds 0) := by
    simpa using
      tendsto_twelveStepEscapeFactor_pow_zero.const_mul
        amplitude
  have hconstantTendsto :
      Filter.Tendsto
        (fun _blocks : ℕ =>
          volume.real firstReturnNonreturnTail)
        Filter.atTop (nhds 0) :=
    squeeze_zero
      (fun _ => MeasureTheory.measureReal_nonneg)
      hupper hboundTendsto
  exact
    tendsto_nhds_unique
      (tendsto_const_nhds :
        Filter.Tendsto
          (fun _blocks : ℕ =>
            volume.real firstReturnNonreturnTail)
          Filter.atTop
          (nhds
            (volume.real
              firstReturnNonreturnTail)))
      hconstantTendsto

/--
The exact set of `F⁰` points with no finite genuine return has planar volume
zero.
-/
theorem volume_firstReturnNonreturnTail_eq_zero :
    volume firstReturnNonreturnTail = 0 := by
  apply
    (MeasureTheory.measureReal_eq_zero_iff ?_).1
      volumeReal_firstReturnNonreturnTail_eq_zero
  exact
    ne_of_lt
      (calc
        volume firstReturnNonreturnTail ≤
            volume
              (capInternalWindows f0WindowClass :
                Set CAPProjectionPlane) :=
          measure_mono
            (by
              intro point membership
              exact membership.1)
        _ < ⊤ :=
          (capInternalWindows
            f0WindowClass).isCompact.measure_lt_top)

/--
Consequently the union of all genuine finite first-return cylinders has the
full planar volume of the `F⁰` component window.
-/
theorem volume_firstReturnWindowUnion_eq_f0 :
    volume firstReturnWindowUnion =
      volume
        (capInternalWindows f0WindowClass :
          Set CAPProjectionPlane) := by
  apply le_antisymm
  · exact measure_mono firstReturnWindowUnion_subset_f0
  · rw [f0Window_eq_firstReturnUnion_union_nonreturnTail]
    calc
      volume
          (firstReturnWindowUnion ∪
            firstReturnNonreturnTail) ≤
        volume firstReturnWindowUnion +
          volume firstReturnNonreturnTail :=
        MeasureTheory.measure_union_le _ _
      _ = volume firstReturnWindowUnion := by
        rw [volume_firstReturnNonreturnTail_eq_zero,
          add_zero]

end

end CAPFWindowNonreturnTailNull
end HatHull
end EEPRH
