import EEPRH.HatHull.CAPWindowInteriorCylinder
import EEPRH.HatHull.CAPFWindowNonreturnTailNull
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Strict dimension of CAP component frontiers from one interior cylinder

This file implements the symbolic ``deleted cylinder'' argument.  One seed
component with nonempty interior contains a complete finite CAP cylinder.
The exact twelve-step primitivity paths transport that cylinder into the
interior of every oriented component at one common block depth.  Component
frontiers therefore recurse through every block cylinder except one strictly
positive Perron-mass cylinder.

The resulting finite block transfer has strict loss at exponent two.  By
continuity the same transfer remains strictly contracting at some exponent
strictly below two.  No semantic contact enumeration and no native numerical
search enter the argument.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowBoundaryStrictDimension

open scoped BigOperators MeasureTheory ENNReal NNReal Topology
open Set
open Filter
open MeasureTheory
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open CAPWindowFiniteCoding
open CAPWindowPrimitivity
open CAPWindowTopologicalRegularity
open CAPWindowInteriorCylinder
open CAPFWindowRenewalMarkov
open CAPFWindowNonreturnTailNull
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Backward prefixes as affine block cylinders -/

/-- Affine map carried by an unterminalled backward prefix. -/
def backwardPrefixAffine :
    {depth : ℕ} →
      {target : CAPWindowClass} →
      BackwardPrefix depth target →
        CAPProjectionPlane → CAPProjectionPlane
  | 0, _, _ => id
  | _ + 1, _, route =>
      edgeAffine route.1.1 ∘
        backwardPrefixAffine route.2

/-- Full terminal-window cylinder carried by a backward prefix. -/
def backwardPrefixCylinder
    {depth : ℕ}
    {target : CAPWindowClass}
    (route : BackwardPrefix depth target) :
    Set CAPProjectionPlane :=
  backwardPrefixAffine route ''
    (capInternalWindows
      (backwardPrefixTerminal route) :
        Set CAPProjectionPlane)

/-- Frontier cylinder carried by a backward prefix. -/
def backwardPrefixFrontierCylinder
    {depth : ℕ}
    {target : CAPWindowClass}
    (route : BackwardPrefix depth target) :
    Set CAPProjectionPlane :=
  backwardPrefixAffine route ''
    frontier
      (capInternalWindows
        (backwardPrefixTerminal route) :
          Set CAPProjectionPlane)

/-- Append a second backward prefix at the terminal of the first. -/
def backwardPrefixAppend :
    {leftDepth rightDepth : ℕ} →
      {target : CAPWindowClass} →
      (left : BackwardPrefix leftDepth target) →
      BackwardPrefix rightDepth
        (backwardPrefixTerminal left) →
      BackwardPrefix (rightDepth + leftDepth) target
  | 0, _, _, PUnit.unit, right => right
  | _ + 1, _, _, left, right =>
      ⟨left.1, backwardPrefixAppend left.2 right⟩

@[simp] theorem backwardPrefixTerminal_append
    {leftDepth rightDepth : ℕ}
    {target : CAPWindowClass}
    (left : BackwardPrefix leftDepth target)
    (right : BackwardPrefix rightDepth
      (backwardPrefixTerminal left)) :
    backwardPrefixTerminal
        (backwardPrefixAppend left right) =
      backwardPrefixTerminal right := by
  induction leftDepth generalizing target with
  | zero =>
      rcases left with ⟨⟩
      simp [backwardPrefixAppend]
      rfl
  | succ leftDepth inductionHypothesis =>
      rcases left with ⟨edge, tail⟩
      simpa [backwardPrefixAppend,
        backwardPrefixTerminal] using
          inductionHypothesis tail right

theorem backwardPrefixAffine_append
    {leftDepth rightDepth : ℕ}
    {target : CAPWindowClass}
    (left : BackwardPrefix leftDepth target)
    (right : BackwardPrefix rightDepth
      (backwardPrefixTerminal left)) :
    backwardPrefixAffine
        (backwardPrefixAppend left right) =
      backwardPrefixAffine left ∘
        backwardPrefixAffine right := by
  induction leftDepth generalizing target with
  | zero =>
      rcases left with ⟨⟩
      simp [backwardPrefixAppend,
        backwardPrefixAffine]
      rfl
  | succ leftDepth inductionHypothesis =>
      rcases left with ⟨edge, tail⟩
      simp only [backwardPrefixAppend,
        backwardPrefixAffine]
      rw [inductionHypothesis tail right]
      rfl

/-- Appending a prefix refines its first cylinder. -/
theorem backwardPrefixCylinder_append
    {leftDepth rightDepth : ℕ}
    {target : CAPWindowClass}
    (left : BackwardPrefix leftDepth target)
    (right : BackwardPrefix rightDepth
      (backwardPrefixTerminal left)) :
    backwardPrefixCylinder
        (backwardPrefixAppend left right) =
      backwardPrefixAffine left ''
        backwardPrefixCylinder right := by
  rw [backwardPrefixCylinder,
    backwardPrefixCylinder,
    backwardPrefixAffine_append,
    backwardPrefixTerminal_append]
  exact Set.image_comp _ _ _

/-- Every backward-prefix map sends terminal interior into target interior. -/
theorem backwardPrefixAffine_mem_interior
    {depth : ℕ}
    {target : CAPWindowClass}
    (route : BackwardPrefix depth target)
    {point : CAPProjectionPlane}
    (membership :
      point ∈
        interior
          (capInternalWindows
            (backwardPrefixTerminal route) :
              Set CAPProjectionPlane)) :
    backwardPrefixAffine route point ∈
      interior
        (capInternalWindows target :
          Set CAPProjectionPlane) := by
  induction depth generalizing target with
  | zero =>
      simpa [backwardPrefixAffine,
        backwardPrefixTerminal] using membership
  | succ depth inductionHypothesis =>
      rcases route with ⟨edge, tail⟩
      have htail :
          backwardPrefixAffine tail point ∈
            interior
              (capInternalWindows
                (edgeSource edge.1) :
                  Set CAPProjectionPlane) :=
        inductionHypothesis tail membership
      have himage :
          edgeAffine edge.1
              (backwardPrefixAffine tail point) ∈
            interior
              (capInternalWindows
                (edgeTarget edge.1) :
                  Set CAPProjectionPlane) := by
        have hopen :=
          (CAPWindowPrimitivity.isOpenMap_edgeAffine
            edge.1).image_interior_subset
              (capInternalWindows
                (edgeSource edge.1) :
                  Set CAPProjectionPlane)
        have hsubset :
            edgeAffine edge.1 ''
                (capInternalWindows
                  (edgeSource edge.1) :
                    Set CAPProjectionPlane) ⊆
              (capInternalWindows
                (edgeTarget edge.1) :
                  Set CAPProjectionPlane) :=
          CAPWindowPrimitivity.edgeAffine_image_subset
            edge.1
        exact
          interior_mono hsubset
            (hopen ⟨_, htail, rfl⟩)
      simpa [backwardPrefixAffine, edge.2] using himage

/-! ## One common interior block -/

/-- A complete cylinder omitted from the frontier cover in every component. -/
structure UniformInteriorBlock where
  depth : ℕ
  depth_pos : 0 < depth
  hole : ∀ target : CAPWindowClass,
    BackwardPrefix depth target
  hole_subset_interior :
    ∀ target : CAPWindowClass,
      backwardPrefixCylinder (hole target) ⊆
        interior
          (capInternalWindows target :
            Set CAPProjectionPlane)

/-- Cast only the depth index of a backward prefix. -/
def castBackwardPrefixDepth
    {leftDepth rightDepth : ℕ}
    {target : CAPWindowClass}
    (route : BackwardPrefix leftDepth target)
    (hdepth : leftDepth = rightDepth) :
    BackwardPrefix rightDepth target :=
  hdepth ▸ route

/-- Cast only the target index of a backward prefix. -/
def castBackwardPrefixTarget
    {depth : ℕ}
    {leftTarget rightTarget : CAPWindowClass}
    (route : BackwardPrefix depth leftTarget)
    (htarget : leftTarget = rightTarget) :
    BackwardPrefix depth rightTarget :=
  htarget ▸ route

@[simp] theorem backwardPrefixTerminal_castDepth
    {leftDepth rightDepth : ℕ}
    {target : CAPWindowClass}
    (route : BackwardPrefix leftDepth target)
    (hdepth : leftDepth = rightDepth) :
    backwardPrefixTerminal
        (castBackwardPrefixDepth route hdepth) =
      backwardPrefixTerminal route := by
  subst rightDepth
  rfl

@[simp] theorem backwardPrefixTerminal_castTarget
    {depth : ℕ}
    {leftTarget rightTarget : CAPWindowClass}
    (route : BackwardPrefix depth leftTarget)
    (htarget : leftTarget = rightTarget) :
    backwardPrefixTerminal
        (castBackwardPrefixTarget route htarget) =
      backwardPrefixTerminal route := by
  subst rightTarget
  rfl

@[simp] theorem backwardPrefixAffine_castTarget
    {depth : ℕ}
    {leftTarget rightTarget : CAPWindowClass}
    (route : BackwardPrefix depth leftTarget)
    (htarget : leftTarget = rightTarget) :
    backwardPrefixAffine
        (castBackwardPrefixTarget route htarget) =
      backwardPrefixAffine route := by
  subst rightTarget
  rfl

@[simp] theorem backwardPrefixCylinder_castTarget
    {depth : ℕ}
    {leftTarget rightTarget : CAPWindowClass}
    (route : BackwardPrefix depth leftTarget)
    (htarget : leftTarget = rightTarget) :
    backwardPrefixCylinder
        (castBackwardPrefixTarget route htarget) =
      backwardPrefixCylinder route := by
  subst rightTarget
  rfl

/-- Convert the already typed finite-word carrier to the finite Markov carrier. -/
def finiteWordToBackwardPrefix
    : {depth : ℕ} →
      {initial terminal : CAPWindowClass} →
      CAPWindowFiniteWord depth initial terminal →
        BackwardPrefix depth initial
  | _, _, _, .nil component => PUnit.unit
  | _, _, _, .cons edge rfl rfl tail =>
      ⟨⟨edge, rfl⟩,
        finiteWordToBackwardPrefix tail⟩

@[simp] theorem backwardPrefixTerminal_finiteWord
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word : CAPWindowFiniteWord depth initial terminal) :
    backwardPrefixTerminal
        (finiteWordToBackwardPrefix word) = terminal := by
  induction word with
  | nil component => rfl
  | @cons depth initial next terminal edge
      target_eq source_eq tail inductionHypothesis =>
      cases target_eq
      cases source_eq
      have hconvert :
          finiteWordToBackwardPrefix
              (.cons edge rfl rfl tail) =
            (⟨⟨edge, rfl⟩,
                finiteWordToBackwardPrefix tail⟩ :
              BackwardPrefix (depth + 1)
                (edgeTarget edge)) :=
        rfl
      rw [hconvert]
      exact inductionHypothesis

theorem backwardPrefixAffine_finiteWord
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word : CAPWindowFiniteWord depth initial terminal) :
    backwardPrefixAffine
        (finiteWordToBackwardPrefix word) =
      windowWordAffine word := by
  induction word with
  | nil component => rfl
  | @cons depth initial next terminal edge
      target_eq source_eq tail inductionHypothesis =>
      cases target_eq
      cases source_eq
      change
        edgeAffine edge ∘
            backwardPrefixAffine
              (finiteWordToBackwardPrefix tail) =
          (fun point =>
            edgeAffine edge
              (windowWordAffine tail point))
      rw [inductionHypothesis]
      rfl

theorem backwardPrefixCylinder_finiteWord
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word : CAPWindowFiniteWord depth initial terminal) :
    backwardPrefixCylinder
        (finiteWordToBackwardPrefix word) =
      windowWordCylinder word := by
  rw [backwardPrefixCylinder, windowWordCylinder,
    backwardPrefixAffine_finiteWord,
    backwardPrefixTerminal_finiteWord]

/-- Prefix of an infinite backward address in `BackwardPrefix` form. -/
def backwardAddressPrefix :
    (depth : ℕ) →
      (address : CAPWindowBackwardAddress) →
      BackwardPrefix depth
        (edgeTarget (address.1 0))
  | depth, address =>
      finiteWordToBackwardPrefix
        (windowWordPrefix depth address)

theorem backwardPrefixAffine_addressPrefix
    (depth : ℕ)
    (address : CAPWindowBackwardAddress) :
    backwardPrefixAffine
        (backwardAddressPrefix depth address) =
      windowWordAffine
        (windowWordPrefix depth address) := by
  exact
    backwardPrefixAffine_finiteWord
      (windowWordPrefix depth address)

theorem backwardPrefixTerminal_addressPrefix
    (depth : ℕ)
    (address : CAPWindowBackwardAddress) :
    backwardPrefixTerminal
        (backwardAddressPrefix depth address) =
      edgeTarget (address.1 depth) := by
  exact
    backwardPrefixTerminal_finiteWord
      (windowWordPrefix depth address)

theorem backwardPrefixCylinder_addressPrefix
    (depth : ℕ)
    (address : CAPWindowBackwardAddress) :
    backwardPrefixCylinder
        (backwardAddressPrefix depth address) =
      windowWordCylinder
        (windowWordPrefix depth address) := by
  rw [backwardPrefixCylinder,
    windowWordCylinder,
    backwardPrefixAffine_addressPrefix,
    backwardPrefixTerminal_addressPrefix]

/-- One interior point produces a full backward-prefix cylinder in its component interior. -/
theorem exists_backwardPrefixCylinder_subset_interior
    (target : CAPWindowClass)
    (hinterior :
      (interior
        (capInternalWindows target :
          Set CAPProjectionPlane)).Nonempty) :
    ∃ (depth : ℕ)
      (route : BackwardPrefix depth target),
      backwardPrefixCylinder route ⊆
        interior
          (capInternalWindows target :
            Set CAPProjectionPlane) := by
  obtain ⟨point, hpoint⟩ := hinterior
  obtain ⟨address, htarget, hphase⟩ :=
    exists_windowAddressPhase_eq_of_mem
      target point (interior_subset hpoint)
  -- Reuse the shrinking-prefix argument directly so that the result is in
  -- the finite probability-space carrier used below.
  obtain ⟨radius, hradiusPos, hball⟩ :=
    Metric.isOpen_iff.mp isOpen_interior
      point hpoint
  have hsmall :
      ∀ᶠ n : ℕ in atTop,
        Metric.diam
            (windowWordCylinder
              (windowWordPrefix n address)) <
          radius :=
    (tendsto_order.1
      (tendsto_diam_windowWordPrefixCylinder_zero
        address)).2 radius hradiusPos
  obtain ⟨n, hdiameter⟩ := hsmall.exists
  let raw := backwardAddressPrefix n address
  let route : BackwardPrefix n target :=
    castBackwardPrefixTarget raw htarget
  refine ⟨n, route, ?_⟩
  intro candidate hcandidate
  have hcylinderRaw :
      candidate ∈
        backwardPrefixCylinder raw := by
    rw [← backwardPrefixCylinder_castTarget raw htarget]
    exact hcandidate
  rw [backwardPrefixCylinder_addressPrefix] at hcylinderRaw
  have hpointCylinder :
      point ∈
        windowWordCylinder
          (windowWordPrefix n address) := by
    rw [← hphase]
    exact windowAddressPhase_mem_prefixCylinder n address
  have hcandidateBall :
      candidate ∈ Metric.ball point radius := by
    rw [Metric.mem_ball]
    exact
      (Metric.dist_le_diam_of_mem
        (isCompact_windowWordCylinder
          (windowWordPrefix n address)).isBounded
        hcylinderRaw hpointCylinder).trans_lt
        hdiameter
  exact hball hcandidateBall

/-
The route from `target` backwards to `seed` is the reversal of the exact
twelve-step primitive forward path `seed → target`.
-/
def twelveStepPrefixWithTerminal
    (seed target : CAPWindowClass) :
    {route : BackwardPrefix 12 target //
      backwardPrefixTerminal route = seed} := by
  let path := primitiveWindowPath seed target
  have route := reversePathPrefixWithTerminal path
  have hlength : path.length = 12 :=
    primitiveWindowPath_length seed target
  rw [hlength] at route
  exact route

def twelveStepPrefix
    (seed target : CAPWindowClass) :
    BackwardPrefix 12 target :=
  (twelveStepPrefixWithTerminal seed target).1

@[simp] theorem twelveStepPrefix_terminal
    (seed target : CAPWindowClass) :
  backwardPrefixTerminal
        (twelveStepPrefix seed target) = seed := by
  exact
    (twelveStepPrefixWithTerminal seed target).2

/-- One seed interior yields one omitted cylinder at a common finite depth in all 24 components. -/
theorem exists_uniformInteriorBlock
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty) :
    Nonempty UniformInteriorBlock := by
  obtain ⟨seedDepth, seedHole, hseedHole⟩ :=
    exists_backwardPrefixCylinder_subset_interior
      seed hseed
  let blockDepth := seedDepth + 12
  let hole : ∀ target : CAPWindowClass,
      BackwardPrefix blockDepth target :=
    fun target =>
      let headRoute := twelveStepPrefix seed target
      let tail : BackwardPrefix seedDepth
          (backwardPrefixTerminal headRoute) :=
        castBackwardPrefixTarget seedHole
          (twelveStepPrefix_terminal seed target).symm
      backwardPrefixAppend headRoute tail
  refine ⟨⟨blockDepth, by omega, hole, ?_⟩⟩
  intro target point hpoint
  let headRoute := twelveStepPrefix seed target
  let tail : BackwardPrefix seedDepth
      (backwardPrefixTerminal headRoute) :=
    castBackwardPrefixTarget seedHole
      (twelveStepPrefix_terminal seed target).symm
  have htail :
      backwardPrefixCylinder tail ⊆
        interior
          (capInternalWindows
            (backwardPrefixTerminal headRoute) :
              Set CAPProjectionPlane) := by
    rw [backwardPrefixCylinder_castTarget]
    simpa [headRoute,
      twelveStepPrefix_terminal] using hseedHole
  have happend :
      backwardPrefixCylinder (hole target) =
        backwardPrefixAffine headRoute ''
          backwardPrefixCylinder tail := by
    exact backwardPrefixCylinder_append headRoute tail
  rw [happend] at hpoint
  rcases hpoint with ⟨sourcePoint, hsourcePoint, rfl⟩
  exact
    backwardPrefixAffine_mem_interior headRoute
      (htail hsourcePoint)

/-! ## Frontier recursion with the interior cylinder deleted -/

/-- Every component frontier is covered by all depth-`n` terminal frontiers. -/
theorem frontier_subset_backwardPrefixFrontiers
    (depth : ℕ)
    (target : CAPWindowClass) :
    frontier
        (capInternalWindows target :
          Set CAPProjectionPlane) ⊆
      ⋃ route : BackwardPrefix depth target,
        backwardPrefixFrontierCylinder route := by
  induction depth generalizing target with
  | zero =>
      intro point hpoint
      rw [Set.mem_iUnion]
      refine ⟨PUnit.unit, ?_⟩
      exact ⟨point, hpoint, rfl⟩
  | succ depth inductionHypothesis =>
      intro point hpoint
      obtain ⟨edge, sourcePoint,
          hsourcePoint, hpointEq⟩ :=
        Set.mem_iUnion.mp
          (frontier_capInternalWindows_subset_incoming_frontiers
            target hpoint)
      obtain ⟨tail, terminalPoint,
          hterminalPoint, hsourceEq⟩ :=
        Set.mem_iUnion.mp
          (inductionHypothesis
            (edgeSource edge.1) hsourcePoint)
      rw [Set.mem_iUnion]
      refine
        ⟨⟨edge, tail⟩,
          terminalPoint, hterminalPoint, ?_⟩
      change
        edgeAffine edge.1
            (backwardPrefixAffine tail terminalPoint) =
          point
      rw [hsourceEq]
      exact hpointEq

/-- The finite family of depth-block prefixes other than the interior hole. -/
abbrev AllowedBlock
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :=
  {route : BackwardPrefix block.depth target //
    route ≠ block.hole target}

noncomputable instance allowedBlockFintype
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    Fintype (AllowedBlock block target) :=
  Fintype.ofFinite _

/-- The omitted hole branch cannot meet its source component frontier. -/
theorem holeFrontierCylinder_disjoint
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    Disjoint
      (frontier
        (capInternalWindows target :
          Set CAPProjectionPlane))
      (backwardPrefixFrontierCylinder
        (block.hole target)) := by
  rw [Set.disjoint_left]
  intro point hpointFrontier hpointHole
  apply hpointFrontier.2
  apply block.hole_subset_interior target
  rcases hpointHole with
    ⟨terminalPoint, hterminalFrontier, rfl⟩
  refine ⟨terminalPoint, ?_, rfl⟩
  rw [←
    (capInternalWindows
      (backwardPrefixTerminal
        (block.hole target))).isCompact.isClosed.closure_eq]
  exact hterminalFrontier.1

/-- Delete the one complete interior cylinder from every block frontier cover. -/
theorem frontier_subset_allowedBlockFrontiers
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    frontier
        (capInternalWindows target :
          Set CAPProjectionPlane) ⊆
      ⋃ route : AllowedBlock block target,
        backwardPrefixFrontierCylinder route.1 := by
  intro point hpoint
  obtain ⟨route, hroute⟩ :=
    Set.mem_iUnion.mp
      (frontier_subset_backwardPrefixFrontiers
        block.depth target hpoint)
  by_cases heq : route = block.hole target
  · exfalso
    exact
      Set.disjoint_left.mp
        (holeFrontierCylinder_disjoint block target)
        hpoint (heq ▸ hroute)
  · rw [Set.mem_iUnion]
    exact ⟨⟨route, heq⟩, hroute⟩

/-! ## Exact Perron mass deleted at exponent two -/

/-- Total normalized probability of the allowed block prefixes. -/
def allowedBlockProbability
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) : ℝ :=
  ∑ route : AllowedBlock block target,
    backwardPrefixProbability route.1

theorem allowedBlockProbability_nonneg
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    0 ≤ allowedBlockProbability block target := by
  unfold allowedBlockProbability
  exact Finset.sum_nonneg fun route _ =>
    backwardPrefixProbability_nonneg route.1

/-- Allowed mass plus the one deleted positive cylinder is exactly one. -/
theorem allowedBlockProbability_add_hole
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    allowedBlockProbability block target +
        backwardPrefixProbability (block.hole target) =
      1 := by
  classical
  rw [←
    sum_backwardPrefixProbability_eq_one
      block.depth target]
  unfold allowedBlockProbability
  calc
    (∑ route : AllowedBlock block target,
          backwardPrefixProbability route.1) +
        backwardPrefixProbability (block.hole target) =
      (∑ route ∈
          Finset.univ.erase (block.hole target),
          backwardPrefixProbability route) +
        backwardPrefixProbability (block.hole target) := by
      congr 1
      symm
      exact
        Finset.sum_subtype
          (Finset.univ.erase (block.hole target))
          (by intro route; simp)
          backwardPrefixProbability
    _ =
      ∑ route : BackwardPrefix block.depth target,
        backwardPrefixProbability route := by
      exact
        Finset.sum_erase_add
          Finset.univ
          backwardPrefixProbability
          (Finset.mem_univ (block.hole target))

theorem allowedBlockProbability_lt_one
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    allowedBlockProbability block target < 1 := by
  have hpositive :=
    backwardPrefixProbability_eq
      (block.hole target)
  have hhole :
      0 < backwardPrefixProbability
        (block.hole target) := by
    rw [hpositive]
    exact div_pos
      (mul_pos
        (pow_pos (sq_pos_of_pos etaConjReal_pos)
          block.depth)
        (renewalStateWeight_pos
          (backwardPrefixTerminal
            (block.hole target))))
      (renewalStateWeight_pos target)
  linarith [allowedBlockProbability_add_hole
    block target]

/-! ## Strict weighted transfer below ambient exponent -/

/-- Similarity ratio of one common interior block. -/
def blockContraction
    (block : UniformInteriorBlock) : ℝ :=
  etaConjReal ^ block.depth

theorem blockContraction_pos
    (block : UniformInteriorBlock) :
    0 < blockContraction block := by
  exact pow_pos etaConjReal_pos block.depth

/--
The deleted-cylinder block transfer at Hausdorff exponent `exponent`.

The terminal Perron weight is the positive eigenweight already used by the
exact backward Markov chain.  Only the one complete interior cylinder is
removed from the sum.
-/
def allowedBlockTransfer
    (block : UniformInteriorBlock)
    (exponent : ℝ)
    (target : CAPWindowClass) : ℝ :=
  (blockContraction block) ^ exponent *
    ∑ route : AllowedBlock block target,
      renewalStateWeight
        (backwardPrefixTerminal route.1)

theorem allowedBlockTransfer_nonneg
    (block : UniformInteriorBlock)
    (exponent : ℝ)
    (target : CAPWindowClass) :
    0 ≤ allowedBlockTransfer block exponent target := by
  unfold allowedBlockTransfer
  exact mul_nonneg
    (Real.rpow_nonneg (blockContraction_pos block).le exponent)
    (Finset.sum_nonneg fun _ _ =>
      (renewalStateWeight_pos _).le)

theorem continuous_allowedBlockTransfer
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    Continuous
      (fun exponent =>
        allowedBlockTransfer block exponent target) := by
  unfold allowedBlockTransfer
  exact
    (Real.continuous_const_rpow
      (ne_of_gt (blockContraction_pos block))).mul
        continuous_const

/--
At ambient exponent two, the weighted transfer is exactly the surviving
Markov probability times the target Perron weight.
-/
theorem allowedBlockTransfer_two
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    allowedBlockTransfer block 2 target =
      renewalStateWeight target *
        allowedBlockProbability block target := by
  classical
  unfold allowedBlockTransfer allowedBlockProbability
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro route _
  rw [backwardPrefixProbability_eq route.1]
  have hpow :
      (blockContraction block) ^ (2 : ℝ) =
        (etaConjReal ^ 2) ^ block.depth := by
    rw [Real.rpow_two]
    unfold blockContraction
    calc
      (etaConjReal ^ block.depth) ^ 2 =
          etaConjReal ^ (block.depth * 2) :=
        (pow_mul etaConjReal block.depth 2).symm
      _ = etaConjReal ^ (2 * block.depth) := by
        rw [Nat.mul_comm]
      _ = (etaConjReal ^ 2) ^ block.depth :=
        pow_mul etaConjReal 2 block.depth
  rw [hpow]
  field_simp [ne_of_gt (renewalStateWeight_pos target)]

theorem allowedBlockTransfer_two_lt_weight
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    allowedBlockTransfer block 2 target <
      renewalStateWeight target := by
  rw [allowedBlockTransfer_two]
  have hweight := renewalStateWeight_pos target
  nlinarith [allowedBlockProbability_nonneg block target,
    allowedBlockProbability_lt_one block target]

/-- Uniform surviving probability over the finite component family. -/
theorem capWindowClass_univ_nonempty :
    (Finset.univ : Finset CAPWindowClass).Nonempty := by
  refine ⟨CAPFWindowFirstReturn.f0WindowClass, ?_⟩
  exact Finset.mem_univ _

def blockDecay
    (block : UniformInteriorBlock) : ℝ :=
  Finset.univ.sup'
    capWindowClass_univ_nonempty
    (allowedBlockProbability block)

theorem allowedBlockProbability_le_decay
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    allowedBlockProbability block target ≤
      blockDecay block := by
  exact Finset.le_sup'
    (allowedBlockProbability block)
    (Finset.mem_univ target)

theorem blockDecay_nonneg
    (block : UniformInteriorBlock) :
    0 ≤ blockDecay block := by
  exact
    (allowedBlockProbability_nonneg
      block CAPFWindowFirstReturn.f0WindowClass).trans
      (allowedBlockProbability_le_decay
        block CAPFWindowFirstReturn.f0WindowClass)

theorem blockDecay_lt_one
    (block : UniformInteriorBlock) :
    blockDecay block < 1 := by
  unfold blockDecay
  rw [Finset.sup'_lt_iff]
  intro target _
  exact allowedBlockProbability_lt_one block target

theorem allowedBlockTransfer_two_le_decay_weight
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    allowedBlockTransfer block 2 target ≤
      blockDecay block * renewalStateWeight target := by
  rw [allowedBlockTransfer_two]
  rw [mul_comm (renewalStateWeight target)]
  exact mul_le_mul_of_nonneg_right
    (allowedBlockProbability_le_decay block target)
    (renewalStateWeight_pos target).le

/-! ## Immediate planar nullity by a finite fixed-point argument -/

theorem continuous_backwardPrefixAffine
    {depth : ℕ}
    {target : CAPWindowClass}
    (route : BackwardPrefix depth target) :
    Continuous (backwardPrefixAffine route) := by
  induction depth generalizing target with
  | zero =>
      exact continuous_id
  | succ depth inductionHypothesis =>
      rcases route with ⟨edge, tail⟩
      exact
        (continuous_edgeAffine edge.1).comp
          (inductionHypothesis tail)

theorem isCompact_componentFrontier
    (target : CAPWindowClass) :
    IsCompact
      (frontier
        (capInternalWindows target :
          Set CAPProjectionPlane)) := by
  apply
    (capInternalWindows target).isCompact.of_isClosed_subset
      isClosed_frontier
  simpa only [
    (capInternalWindows target).isCompact.isClosed.closure_eq] using
      (frontier_subset_closure :
        frontier
            (capInternalWindows target :
              Set CAPProjectionPlane) ⊆
          closure
            (capInternalWindows target :
              Set CAPProjectionPlane))

theorem isCompact_allowedBlockFrontierUnion
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    IsCompact
      (⋃ route : AllowedBlock block target,
        backwardPrefixFrontierCylinder route.1) := by
  apply isCompact_iUnion
  intro route
  exact
    (isCompact_componentFrontier
      (backwardPrefixTerminal route.1)).image
        (continuous_backwardPrefixAffine route.1)

/-- Exact planar scaling for an arbitrary finite backward-prefix map. -/
theorem volumeReal_backwardPrefixAffine_image
    {depth : ℕ}
    {target : CAPWindowClass}
    (route : BackwardPrefix depth target)
    (body : Set CAPProjectionPlane) :
    volume.real
        (backwardPrefixAffine route '' body) =
      (etaConjReal ^ 2) ^ depth *
        volume.real body := by
  induction depth generalizing target with
  | zero =>
      simp [backwardPrefixAffine]
  | succ depth inductionHypothesis =>
      rcases route with ⟨edge, tail⟩
      simp only [backwardPrefixAffine]
      rw [Set.image_comp]
      rw [volumeReal_edgeAffine_image]
      rw [inductionHypothesis tail]
      rw [pow_succ]
      ring

/-- One allowed-block cover bounds frontier area by the sum of its images. -/
theorem volumeReal_frontier_le_allowedBlockSum
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    volume.real
        (frontier
          (capInternalWindows target :
            Set CAPProjectionPlane)) ≤
      ∑ route : AllowedBlock block target,
        (etaConjReal ^ 2) ^ block.depth *
          volume.real
            (frontier
              (capInternalWindows
                (backwardPrefixTerminal route.1) :
                  Set CAPProjectionPlane)) := by
  calc
    volume.real
          (frontier
            (capInternalWindows target :
              Set CAPProjectionPlane))
        ≤
          volume.real
            (⋃ route : AllowedBlock block target,
              backwardPrefixFrontierCylinder route.1) :=
      MeasureTheory.measureReal_mono
        (frontier_subset_allowedBlockFrontiers block target)
        ((isCompact_allowedBlockFrontierUnion
          block target).measure_lt_top.ne)
    _ ≤
        ∑ route : AllowedBlock block target,
          volume.real
            (backwardPrefixFrontierCylinder route.1) :=
      MeasureTheory.measureReal_iUnion_fintype_le _
    _ =
        ∑ route : AllowedBlock block target,
          (etaConjReal ^ 2) ^ block.depth *
            volume.real
              (frontier
                (capInternalWindows
                  (backwardPrefixTerminal route.1) :
                    Set CAPProjectionPlane)) := by
      apply Finset.sum_congr rfl
      intro route _
      exact
        volumeReal_backwardPrefixAffine_image
          route.1
          (frontier
            (capInternalWindows
              (backwardPrefixTerminal route.1) :
                Set CAPProjectionPlane))

/-- Real planar volume of one component frontier. -/
def componentFrontierVolumeReal
    (target : CAPWindowClass) : ℝ :=
  volume.real
    (frontier
      (capInternalWindows target :
        Set CAPProjectionPlane))

theorem componentFrontierVolumeReal_nonneg
    (target : CAPWindowClass) :
    0 ≤ componentFrontierVolumeReal target :=
  MeasureTheory.measureReal_nonneg

/-- Frontier area normalized by the strictly positive Perron state mass. -/
def componentFrontierVolumeRatio
    (target : CAPWindowClass) : ℝ :=
  componentFrontierVolumeReal target /
    renewalStateWeight target

/-- Maximum normalized frontier area over the finite component family. -/
def componentFrontierVolumeScale : ℝ :=
  Finset.univ.sup' capWindowClass_univ_nonempty
    componentFrontierVolumeRatio

theorem componentFrontierVolumeRatio_le_scale
    (target : CAPWindowClass) :
    componentFrontierVolumeRatio target ≤
      componentFrontierVolumeScale := by
  exact Finset.le_sup' componentFrontierVolumeRatio
    (Finset.mem_univ target)

theorem componentFrontierVolumeScale_nonneg :
    0 ≤ componentFrontierVolumeScale := by
  have hratio :
      0 ≤
        componentFrontierVolumeRatio
          CAPFWindowFirstReturn.f0WindowClass := by
    exact div_nonneg
      (componentFrontierVolumeReal_nonneg _)
      (renewalStateWeight_pos _).le
  exact hratio.trans
    (componentFrontierVolumeRatio_le_scale _)

theorem componentFrontierVolumeReal_le_scaledWeight
    (target : CAPWindowClass) :
    componentFrontierVolumeReal target ≤
      componentFrontierVolumeScale *
        renewalStateWeight target := by
  have hratio := componentFrontierVolumeRatio_le_scale target
  unfold componentFrontierVolumeRatio at hratio
  calc
    componentFrontierVolumeReal target =
        componentFrontierVolumeReal target /
            renewalStateWeight target *
          renewalStateWeight target := by
      rw [div_mul_cancel₀ _
        (ne_of_gt (renewalStateWeight_pos target))]
    _ ≤
        componentFrontierVolumeScale *
          renewalStateWeight target :=
      mul_le_mul_of_nonneg_right hratio
        (renewalStateWeight_pos target).le

theorem allowedBlockTransfer_two_eq_geometricSum
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    allowedBlockTransfer block 2 target =
      (etaConjReal ^ 2) ^ block.depth *
        ∑ route : AllowedBlock block target,
          renewalStateWeight
            (backwardPrefixTerminal route.1) := by
  unfold allowedBlockTransfer
  congr 1
  rw [Real.rpow_two]
  unfold blockContraction
  calc
    (etaConjReal ^ block.depth) ^ 2 =
        etaConjReal ^ (block.depth * 2) :=
      (pow_mul etaConjReal block.depth 2).symm
    _ = etaConjReal ^ (2 * block.depth) := by
      rw [Nat.mul_comm]
    _ = (etaConjReal ^ 2) ^ block.depth :=
      pow_mul etaConjReal 2 block.depth

/-- The one-block frontier inequality closes on the finite maximum scale. -/
theorem componentFrontierVolumeReal_le_decayScale
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    componentFrontierVolumeReal target ≤
      blockDecay block *
        componentFrontierVolumeScale *
          renewalStateWeight target := by
  calc
    componentFrontierVolumeReal target ≤
        ∑ route : AllowedBlock block target,
          (etaConjReal ^ 2) ^ block.depth *
            componentFrontierVolumeReal
              (backwardPrefixTerminal route.1) := by
      exact volumeReal_frontier_le_allowedBlockSum block target
    _ ≤
        ∑ route : AllowedBlock block target,
          (etaConjReal ^ 2) ^ block.depth *
            (componentFrontierVolumeScale *
              renewalStateWeight
                (backwardPrefixTerminal route.1)) := by
      apply Finset.sum_le_sum
      intro route _
      exact mul_le_mul_of_nonneg_left
        (componentFrontierVolumeReal_le_scaledWeight
          (backwardPrefixTerminal route.1))
        (pow_nonneg (sq_nonneg etaConjReal) block.depth)
    _ =
        componentFrontierVolumeScale *
          allowedBlockTransfer block 2 target := by
      rw [allowedBlockTransfer_two_eq_geometricSum]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro route _
      ring
    _ ≤
        componentFrontierVolumeScale *
          (blockDecay block *
            renewalStateWeight target) :=
      mul_le_mul_of_nonneg_left
        (allowedBlockTransfer_two_le_decay_weight
          block target)
        componentFrontierVolumeScale_nonneg
    _ =
        blockDecay block *
          componentFrontierVolumeScale *
            renewalStateWeight target := by
      ring

/-- The finite maximum normalized frontier area is forced to vanish. -/
theorem componentFrontierVolumeScale_eq_zero
    (block : UniformInteriorBlock) :
    componentFrontierVolumeScale = 0 := by
  obtain ⟨target, _htargetMem, htargetMax⟩ :=
    Finset.exists_mem_eq_sup'
      capWindowClass_univ_nonempty
      componentFrontierVolumeRatio
  have hratio :
      componentFrontierVolumeRatio target ≤
        blockDecay block *
          componentFrontierVolumeScale := by
    unfold componentFrontierVolumeRatio
    apply
      (div_le_iff₀
        (renewalStateWeight_pos target)).2
    exact componentFrontierVolumeReal_le_decayScale
      block target
  have hscaleLe :
      componentFrontierVolumeScale ≤
        blockDecay block *
          componentFrontierVolumeScale := by
    calc
      componentFrontierVolumeScale =
          componentFrontierVolumeRatio target :=
        htargetMax
      _ ≤
          blockDecay block *
            componentFrontierVolumeScale := hratio
  have hscale := componentFrontierVolumeScale_nonneg
  have hdecay := blockDecay_lt_one block
  by_contra hne
  have hscalePos : 0 < componentFrontierVolumeScale :=
    lt_of_le_of_ne hscale (Ne.symm hne)
  have hstrict :
      blockDecay block * componentFrontierVolumeScale <
        1 * componentFrontierVolumeScale :=
    mul_lt_mul_of_pos_right hdecay hscalePos
  have hstrict' :
      blockDecay block * componentFrontierVolumeScale <
        componentFrontierVolumeScale := by
    simpa only [one_mul] using hstrict
  exact (not_lt_of_ge hscaleLe) hstrict'

/-- Every oriented component frontier has zero real planar area. -/
theorem componentFrontierVolumeReal_eq_zero
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    componentFrontierVolumeReal target = 0 := by
  apply le_antisymm
  · calc
      componentFrontierVolumeReal target ≤
          componentFrontierVolumeScale *
            renewalStateWeight target :=
        componentFrontierVolumeReal_le_scaledWeight target
      _ = 0 := by
        rw [componentFrontierVolumeScale_eq_zero block]
        simp
  · exact componentFrontierVolumeReal_nonneg target

/-- Every oriented component frontier is planar-null. -/
theorem volume_componentFrontier_eq_zero
    (block : UniformInteriorBlock)
    (target : CAPWindowClass) :
    volume
        (frontier
          (capInternalWindows target :
            Set CAPProjectionPlane)) = 0 := by
  apply
    (MeasureTheory.measureReal_eq_zero_iff
      (isCompact_componentFrontier target).measure_lt_top.ne).1
  exact componentFrontierVolumeReal_eq_zero block target

/--
One seed component with nonempty interior therefore forces planar nullity of
every component frontier, without any contact enumeration.
-/
theorem volume_componentFrontier_eq_zero_of_seed
    (seed target : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty) :
    volume
        (frontier
          (capInternalWindows target :
            Set CAPProjectionPlane)) = 0 := by
  obtain ⟨block⟩ := exists_uniformInteriorBlock seed hseed
  exact volume_componentFrontier_eq_zero block target

/-! ## Continuity produces a contracting exponent strictly below two -/

structure SubtwoTransferCertificate
    (block : UniformInteriorBlock) where
  exponent : ℝ
  exponent_pos : 0 < exponent
  exponent_lt_two : exponent < 2
  transfer_lt :
    ∀ target : CAPWindowClass,
      allowedBlockTransfer block exponent target <
        renewalStateWeight target

theorem eventually_allowedBlockTransfer_lt_weight
    (block : UniformInteriorBlock) :
    ∀ᶠ exponent in nhds (2 : ℝ),
      ∀ target : CAPWindowClass,
        allowedBlockTransfer block exponent target <
          renewalStateWeight target := by
  rw [Filter.eventually_all]
  intro target
  exact
    (continuous_allowedBlockTransfer
      block target).continuousAt.eventually_lt
        continuousAt_const
        (allowedBlockTransfer_two_lt_weight
          block target)

/-- The deleted block remains strictly contracting at one positive exponent below two. -/
theorem exists_subtwoTransferCertificate
    (block : UniformInteriorBlock) :
    Nonempty (SubtwoTransferCertificate block) := by
  obtain ⟨epsilon, hepsilonPos, hball⟩ :=
    Metric.mem_nhds_iff.mp
      (eventually_allowedBlockTransfer_lt_weight block)
  let delta : ℝ := min epsilon 1 / 2
  let exponent : ℝ := 2 - delta
  have hminPos : 0 < min epsilon 1 :=
    lt_min hepsilonPos zero_lt_one
  have hdeltaPos : 0 < delta := by
    exact div_pos hminPos (by norm_num)
  have hdeltaLeHalf : delta ≤ (1 : ℝ) / 2 := by
    dsimp [delta]
    exact div_le_div_of_nonneg_right
      (min_le_right epsilon 1) (by norm_num)
  have hdeltaLtEpsilon : delta < epsilon := by
    have hle : delta ≤ epsilon / 2 := by
      dsimp [delta]
      exact div_le_div_of_nonneg_right
        (min_le_left epsilon 1) (by norm_num)
    nlinarith
  have hexponentPos : 0 < exponent := by
    dsimp [exponent]
    nlinarith
  have hexponentLtTwo : exponent < 2 := by
    dsimp [exponent]
    linarith
  have hexponentBall :
      exponent ∈ Metric.ball (2 : ℝ) epsilon := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [exponent]
    rw [abs_of_nonpos]
    · linarith
    · linarith
  exact
    ⟨⟨exponent, hexponentPos, hexponentLtTwo,
      hball hexponentBall⟩⟩

/-- Normalized surviving transfer at the selected subcritical exponent. -/
def SubtwoTransferCertificate.normalizedTransfer
    {block : UniformInteriorBlock}
    (certificate : SubtwoTransferCertificate block)
    (target : CAPWindowClass) : ℝ :=
  allowedBlockTransfer block certificate.exponent target /
    renewalStateWeight target

/-- Uniform subcritical transfer ratio over the finite component family. -/
def SubtwoTransferCertificate.decayReal
    {block : UniformInteriorBlock}
    (certificate : SubtwoTransferCertificate block) : ℝ :=
  Finset.univ.sup' capWindowClass_univ_nonempty
    certificate.normalizedTransfer

theorem SubtwoTransferCertificate.normalizedTransfer_nonneg
    {block : UniformInteriorBlock}
    (certificate : SubtwoTransferCertificate block)
    (target : CAPWindowClass) :
    0 ≤ certificate.normalizedTransfer target := by
  exact div_nonneg
    (allowedBlockTransfer_nonneg
      block certificate.exponent target)
    (renewalStateWeight_pos target).le

theorem SubtwoTransferCertificate.normalizedTransfer_le_decay
    {block : UniformInteriorBlock}
    (certificate : SubtwoTransferCertificate block)
    (target : CAPWindowClass) :
    certificate.normalizedTransfer target ≤
      certificate.decayReal := by
  exact Finset.le_sup' certificate.normalizedTransfer
    (Finset.mem_univ target)

theorem SubtwoTransferCertificate.decayReal_nonneg
    {block : UniformInteriorBlock}
    (certificate : SubtwoTransferCertificate block) :
    0 ≤ certificate.decayReal := by
  exact
    (certificate.normalizedTransfer_nonneg
      CAPFWindowFirstReturn.f0WindowClass).trans
        (certificate.normalizedTransfer_le_decay
          CAPFWindowFirstReturn.f0WindowClass)

theorem SubtwoTransferCertificate.decayReal_lt_one
    {block : UniformInteriorBlock}
    (certificate : SubtwoTransferCertificate block) :
    certificate.decayReal < 1 := by
  unfold SubtwoTransferCertificate.decayReal
  rw [Finset.sup'_lt_iff]
  intro target _
  unfold SubtwoTransferCertificate.normalizedTransfer
  exact
    (div_lt_one (renewalStateWeight_pos target)).2
      (certificate.transfer_lt target)

theorem SubtwoTransferCertificate.transfer_le_decay_weight
    {block : UniformInteriorBlock}
    (certificate : SubtwoTransferCertificate block)
    (target : CAPWindowClass) :
    allowedBlockTransfer block certificate.exponent target ≤
      certificate.decayReal *
        renewalStateWeight target := by
  have hratio :=
    certificate.normalizedTransfer_le_decay target
  unfold SubtwoTransferCertificate.normalizedTransfer at hratio
  exact
    (div_le_iff₀ (renewalStateWeight_pos target)).1 hratio

/-- Nonnegative contraction ratio of one common block. -/
def blockRatio
    (block : UniformInteriorBlock) : ℝ≥0 :=
  ⟨blockContraction block,
    (blockContraction_pos block).le⟩

theorem blockRatio_pos
    (block : UniformInteriorBlock) :
    0 < blockRatio block :=
  blockContraction_pos block

theorem blockRatio_lt_one
    (block : UniformInteriorBlock) :
    blockRatio block < 1 := by
  change etaConjReal ^ block.depth < 1
  exact pow_lt_one₀ etaConjReal_pos.le etaConjReal_lt_one
    (Nat.ne_of_gt block.depth_pos)

/-- Perron state weight as a nonnegative real. -/
def renewalStateWeightNN
    (target : CAPWindowClass) : ℝ≥0 :=
  ⟨renewalStateWeight target,
    (renewalStateWeight_pos target).le⟩

theorem renewalStateWeightNN_pos
    (target : CAPWindowClass) :
    0 < renewalStateWeightNN target :=
  renewalStateWeight_pos target

/-- Finite allowed-block transfer on arbitrary nonnegative state mass. -/
def allowedBlockTransferNN
    (block : UniformInteriorBlock)
    (exponent : ℝ)
    (mass : CAPWindowClass → ℝ≥0)
    (target : CAPWindowClass) : ℝ≥0 :=
  ⟨(blockContraction block) ^ exponent *
      ∑ route : AllowedBlock block target,
        (mass (backwardPrefixTerminal route.1) : ℝ),
    mul_nonneg
      (Real.rpow_nonneg (blockContraction_pos block).le exponent)
      (Finset.sum_nonneg fun route _ =>
        (mass (backwardPrefixTerminal route.1)).property)⟩

theorem coe_allowedBlockTransferNN_weight
    (block : UniformInteriorBlock)
    (exponent : ℝ)
    (target : CAPWindowClass) :
    (allowedBlockTransferNN block exponent
        renewalStateWeightNN target : ℝ) =
      allowedBlockTransfer block exponent target := by
  unfold allowedBlockTransferNN allowedBlockTransfer
  simp only [renewalStateWeightNN]
  rfl

/-- A fully nonnegative finite certificate for the Hausdorff path argument. -/
structure StrictDimensionCertificate
    (block : UniformInteriorBlock) where
  exponent : ℝ≥0
  exponent_pos : 0 < exponent
  exponent_lt_two : exponent < 2
  decay : ℝ≥0
  decay_lt_one : decay < 1
  superharmonic :
    ∀ target : CAPWindowClass,
      allowedBlockTransferNN block (exponent : ℝ)
          renewalStateWeightNN target ≤
        decay * renewalStateWeightNN target

theorem exists_strictDimensionCertificate
    (block : UniformInteriorBlock) :
    Nonempty (StrictDimensionCertificate block) := by
  obtain ⟨subcritical⟩ :=
    exists_subtwoTransferCertificate block
  let exponentNN : ℝ≥0 :=
    ⟨subcritical.exponent,
      subcritical.exponent_pos.le⟩
  let decayNN : ℝ≥0 :=
    ⟨subcritical.decayReal,
      subcritical.decayReal_nonneg⟩
  refine ⟨⟨exponentNN, ?_, ?_, decayNN, ?_, ?_⟩⟩
  · exact subcritical.exponent_pos
  · exact subcritical.exponent_lt_two
  · exact subcritical.decayReal_lt_one
  · intro target
    dsimp [exponentNN, decayNN]
    change
      allowedBlockTransfer block subcritical.exponent target ≤
        subcritical.decayReal * renewalStateWeight target
    exact subcritical.transfer_le_decay_weight target

end
end CAPWindowBoundaryStrictDimension
end HatHull
end EEPRH
