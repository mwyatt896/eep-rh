import EEPRH.HatHull.CAPInternalWindowCoding

/-!
# Finite symbolic cylinders for the abstract CAP internal-window attractor

`CAPInternalWindowCoding` proves that the abstract graph-directed fixed
family is exactly coded by legal infinite backward edge addresses.  This file
packages the finite prefixes of those addresses.

A finite word is indexed by its depth, initial target component, and terminal
source component.  Its edge typing follows the same backward direction as the
infinite coding:

`edgeTarget current = current component`,

`edgeSource current = next component`.

For these words this file constructs:

* the exact composed affine map and its closed code form;
* the cylinder image of the terminal compact component;
* finite prefixes of infinite backward addresses;
* the exact prefix/tail decomposition of an infinite code; and
* a uniform cylinder-diameter bound
  `η₋^depth * capInternalWindowDiameterBound` tending to zero.

The shrinking-cylinder theorem is purely metric and symbolic.  It does not
assert uniqueness of coding, nonempty interior, boundary regularity,
disjointness, recognizability, equality with a cut-and-project window, or
identification with the physical Hat hull.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowFiniteCoding

open scoped BigOperators Topology
open Filter
open Set
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Typed finite backward words -/

/--
A finite backward word from `initial` to `terminal`.

The head edge ends at `initial`, begins at `next`, and the tail continues
from `next` to `terminal`.
-/
inductive CAPWindowFiniteWord :
    (depth : ℕ) →
      CAPWindowClass → CAPWindowClass → Type
  | nil (component : CAPWindowClass) :
      CAPWindowFiniteWord 0 component component
  | cons
      {depth : ℕ}
      {initial next terminal : CAPWindowClass}
      (edge : CAPWindowEdge)
      (target_eq : edgeTarget edge = initial)
      (source_eq : edgeSource edge = next)
      (tail :
        CAPWindowFiniteWord depth next terminal) :
      CAPWindowFiniteWord
        (depth + 1) initial terminal

/-- The ordered occurrence-edge list carried by a finite word. -/
def windowWordEdges :
    {depth : ℕ} →
      {initial terminal : CAPWindowClass} →
      CAPWindowFiniteWord depth initial terminal →
      List CAPWindowEdge
  | _, _, _, .nil _ => []
  | _, _, _, .cons edge _ _ tail =>
      edge :: windowWordEdges tail

@[simp] theorem length_windowWordEdges
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal) :
    (windowWordEdges word).length = depth := by
  induction word with
  | nil component =>
      rfl
  | cons edge target_eq source_eq tail
      inductionHypothesis =>
      simp only [windowWordEdges, List.length_cons,
        inductionHypothesis]

/-! ## Composed affine action and exact code form -/

/-- The translation code accumulated by a typed finite word. -/
def windowWordCode :
    {depth : ℕ} →
      {initial terminal : CAPWindowClass} →
      CAPWindowFiniteWord depth initial terminal →
      CAPProjectionPlane
  | _, _, _, .nil _ => 0
  | _, _, _, .cons edge _ _ tail =>
      edgeInternalTranslation edge +
        etaConjReal • windowWordCode tail

/--
The actual ordered composition of the edge-affine maps of a finite word.
-/
def windowWordAffine :
    {depth : ℕ} →
      {initial terminal : CAPWindowClass} →
      CAPWindowFiniteWord depth initial terminal →
      CAPProjectionPlane → CAPProjectionPlane
  | _, _, _, .nil _ => id
  | _, _, _, .cons edge _ _ tail =>
      fun point =>
        edgeAffine edge
          (windowWordAffine tail point)

/--
Closed form of the composed affine action: finite code plus the terminal
point contracted by exactly `η₋^depth`.
-/
theorem windowWordAffine_eq_code
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal)
    (point : CAPProjectionPlane) :
    windowWordAffine word point =
      windowWordCode word +
        etaConjReal ^ depth • point := by
  induction word with
  | nil component =>
      simp [windowWordAffine, windowWordCode]
  | @cons depth initial next terminal edge
      target_eq source_eq tail
      inductionHypothesis =>
      change
        edgeAffine edge
            (windowWordAffine tail point) =
          (edgeInternalTranslation edge +
              etaConjReal • windowWordCode tail) +
            etaConjReal ^ (depth + 1) • point
      rw [inductionHypothesis,
        edgeAffine, smul_add, smul_smul,
        pow_succ']
      abel

/-- The composed finite-word action is continuous. -/
theorem continuous_windowWordAffine
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal) :
    Continuous (windowWordAffine word) := by
  rw [funext
    (windowWordAffine_eq_code word)]
  fun_prop

/-- The composed action contracts distances by exactly `η₋^depth`. -/
theorem lipschitzWith_windowWordAffine
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal) :
    LipschitzWith
      ⟨etaConjReal ^ depth,
        pow_nonneg etaConjReal_pos.le depth⟩
      (windowWordAffine word) := by
  apply LipschitzWith.of_dist_le_mul
  intro left right
  rw [windowWordAffine_eq_code,
    windowWordAffine_eq_code,
    dist_add_left, dist_smul₀,
    Real.norm_eq_abs,
    abs_of_nonneg
      (pow_nonneg etaConjReal_pos.le depth)]
  change
    etaConjReal ^ depth * dist left right ≤
      etaConjReal ^ depth * dist left right
  exact le_rfl

/-!
The terminal component is the correct domain of the composed action, and the
image stays in the initial component.
-/
theorem windowWordAffine_mem
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal)
    {point : CAPProjectionPlane}
    (membership :
      point ∈ capInternalWindows terminal) :
    windowWordAffine word point ∈
      capInternalWindows initial := by
  induction word with
  | nil component =>
      simpa [windowWordAffine] using membership
  | @cons depth initial next terminal edge
      target_eq source_eq tail
      inductionHypothesis =>
      have tailMembership :
          windowWordAffine tail point ∈
            capInternalWindows
              (edgeSource edge) := by
        rw [source_eq]
        exact inductionHypothesis membership
      have imageMembership :
          edgeAffine edge
              (windowWordAffine tail point) ∈
            capInternalWindows
              (edgeTarget edge) :=
        (mem_capInternalWindows_iff
          (edgeTarget edge)
          (edgeAffine edge
            (windowWordAffine tail point))).2
          ⟨⟨edge, rfl⟩,
            windowWordAffine tail point,
            tailMembership, rfl⟩
      simpa only [windowWordAffine,
        target_eq] using imageMembership

/-! ## Finite cylinder images -/

/--
The symbolic cylinder of a finite word: the composed image of its terminal
fixed-window component.
-/
def windowWordCylinder
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal) :
    Set CAPProjectionPlane :=
  windowWordAffine word ''
    (capInternalWindows terminal :
      Set CAPProjectionPlane)

theorem windowWordCylinder_nonempty
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal) :
    (windowWordCylinder word).Nonempty :=
  (capInternalWindows terminal).nonempty.image
    (windowWordAffine word)

theorem isCompact_windowWordCylinder
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal) :
    IsCompact (windowWordCylinder word) :=
  (capInternalWindows terminal).isCompact.image
    (continuous_windowWordAffine word)

theorem windowWordCylinder_subset_initial
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal) :
    windowWordCylinder word ⊆
      (capInternalWindows initial :
        Set CAPProjectionPlane) := by
  rintro point ⟨sourcePoint,
    sourceMembership, rfl⟩
  exact
    windowWordAffine_mem word
      sourceMembership

/-! ## Prefixes of infinite backward addresses -/

/-- Drop a finite number of edges from an infinite backward address. -/
def windowAddressDrop :
    ℕ → CAPWindowBackwardAddress →
      CAPWindowBackwardAddress
  | 0, address => address
  | depth + 1, address =>
      windowAddressDrop depth
        (windowAddressShift address)

@[simp] theorem windowAddressDrop_zero
    (address : CAPWindowBackwardAddress) :
    windowAddressDrop 0 address = address :=
  rfl

@[simp] theorem windowAddressDrop_succ
    (depth : ℕ)
    (address : CAPWindowBackwardAddress) :
    windowAddressDrop (depth + 1) address =
      windowAddressDrop depth
        (windowAddressShift address) :=
  rfl

theorem windowAddressDrop_apply
    (depth index : ℕ)
    (address : CAPWindowBackwardAddress) :
    (windowAddressDrop depth address).1 index =
      address.1 (depth + index) := by
  induction depth generalizing address with
  | zero =>
      simp [windowAddressDrop]
  | succ depth inductionHypothesis =>
      rw [windowAddressDrop_succ,
        inductionHypothesis,
        windowAddressShift_apply,
        Nat.succ_add]

/--
The typed finite prefix of an infinite backward address.
-/
def windowWordPrefix :
    (depth : ℕ) →
      (address : CAPWindowBackwardAddress) →
      CAPWindowFiniteWord depth
        (edgeTarget (address.1 0))
        (edgeTarget (address.1 depth))
  | 0, address =>
      .nil (edgeTarget (address.1 0))
  | depth + 1, address =>
      .cons (address.1 0) rfl
        (address.2 0)
        (windowWordPrefix depth
          (windowAddressShift address))

/-- The finite-word code of a prefix is its finite infinite-series sum. -/
theorem windowWordCode_prefix
    (depth : ℕ)
    (address : CAPWindowBackwardAddress) :
    windowWordCode
        (windowWordPrefix depth address) =
      windowAddressPartialSum depth address := by
  induction depth generalizing address with
  | zero =>
      simp [windowWordPrefix,
        windowWordCode,
        windowAddressPartialSum]
  | succ depth inductionHypothesis =>
      change
        edgeInternalTranslation (address.1 0) +
            etaConjReal •
              windowWordCode
                (windowWordPrefix depth
                  (windowAddressShift address)) =
          windowAddressPartialSum
            (depth + 1) address
      rw [inductionHypothesis,
        windowAddressPartialSum_succ_front]

/--
Exact finite-prefix decomposition of an infinite code into its prefix code
and its contracted infinite tail.
-/
theorem windowAddressPhase_prefix_decomposition
    (depth : ℕ)
    (address : CAPWindowBackwardAddress) :
    windowAddressPhase address =
      windowWordCode
          (windowWordPrefix depth address) +
        etaConjReal ^ depth •
          windowAddressPhase
            (windowAddressDrop depth address) := by
  rw [windowWordCode_prefix]
  induction depth generalizing address with
  | zero =>
      simp [
        windowAddressPartialSum,
        windowAddressDrop]
  | succ depth inductionHypothesis =>
      rw [windowAddressPhase_cocycle,
        inductionHypothesis,
        windowAddressPartialSum_succ_front,
        windowAddressDrop,
        edgeAffine, smul_add, smul_smul,
        pow_succ']
      abel

/--
The phase of an infinite address lies in every cylinder determined by one of
its finite prefixes.
-/
theorem windowAddressPhase_mem_prefixCylinder
    (depth : ℕ)
    (address : CAPWindowBackwardAddress) :
    windowAddressPhase address ∈
      windowWordCylinder
        (windowWordPrefix depth address) := by
  let tailPhase :=
    windowAddressPhase
      (windowAddressDrop depth address)
  have tailMembership :=
    windowAddressPhase_mem_capInternalWindows
      (windowAddressDrop depth address)
  have terminalEquation :
      edgeTarget
          ((windowAddressDrop depth address).1 0) =
        edgeTarget (address.1 depth) := by
    rw [windowAddressDrop_apply,
      Nat.add_zero]
  change
    windowAddressPhase address ∈
      windowWordAffine
          (windowWordPrefix depth address) ''
        (capInternalWindows
          (edgeTarget (address.1 depth)) :
            Set CAPProjectionPlane)
  refine ⟨tailPhase, ?_, ?_⟩
  · change
      tailPhase ∈
        (capInternalWindows
          (edgeTarget
            ((windowAddressDrop depth address).1 0)) :
              Set CAPProjectionPlane)
      at tailMembership
    rw [terminalEquation] at tailMembership
    exact tailMembership
  · rw [windowWordAffine_eq_code]
    exact
      (windowAddressPhase_prefix_decomposition
        depth address).symm

/-! ## Uniform cylinder-diameter decay -/

/-- Sum of the diameters of all twenty-four compact components. -/
def capInternalWindowDiameterBound : ℝ :=
  ∑ target : CAPWindowClass,
    Metric.diam
      (capInternalWindows target :
        Set CAPProjectionPlane)

theorem capInternalWindowDiameterBound_nonneg :
    0 ≤ capInternalWindowDiameterBound := by
  exact Finset.sum_nonneg
    (fun _ _ => Metric.diam_nonneg)

theorem diam_capInternalWindows_le_bound
    (target : CAPWindowClass) :
    Metric.diam
        (capInternalWindows target :
          Set CAPProjectionPlane) ≤
      capInternalWindowDiameterBound := by
  rw [capInternalWindowDiameterBound]
  exact
    Finset.single_le_sum
      (fun (_candidate : CAPWindowClass) _ =>
        Metric.diam_nonneg
          (s :=
            (capInternalWindows _candidate :
              Set CAPProjectionPlane)))
      (Finset.mem_univ target)

/--
Every depth-`n` cylinder has diameter at most the same explicit
`η₋^n`-scaled finite-family bound.
-/
theorem diam_windowWordCylinder_le
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal) :
    Metric.diam (windowWordCylinder word) ≤
      etaConjReal ^ depth *
        capInternalWindowDiameterBound := by
  calc
    Metric.diam (windowWordCylinder word) ≤
        etaConjReal ^ depth *
          Metric.diam
            (capInternalWindows terminal :
              Set CAPProjectionPlane) := by
      have estimate :=
        (lipschitzWith_windowWordAffine word).diam_image_le
          (capInternalWindows terminal :
            Set CAPProjectionPlane)
          (capInternalWindows terminal).isCompact.isBounded
      change
        Metric.diam
            (windowWordAffine word ''
              (capInternalWindows terminal :
                Set CAPProjectionPlane)) ≤
          etaConjReal ^ depth *
            Metric.diam
              (capInternalWindows terminal :
                Set CAPProjectionPlane)
      change
        Metric.diam
            (windowWordAffine word ''
              (capInternalWindows terminal :
                Set CAPProjectionPlane)) ≤
          etaConjReal ^ depth *
            Metric.diam
              (capInternalWindows terminal :
                Set CAPProjectionPlane)
        at estimate
      exact estimate
    _ ≤
        etaConjReal ^ depth *
          capInternalWindowDiameterBound :=
      mul_le_mul_of_nonneg_left
        (diam_capInternalWindows_le_bound terminal)
        (pow_nonneg etaConjReal_pos.le depth)

/-- The explicit uniform cylinder bound tends to zero with prefix depth. -/
theorem tendsto_capWindowCylinderDiameterBound_zero :
    Tendsto
      (fun depth : ℕ =>
        etaConjReal ^ depth *
          capInternalWindowDiameterBound)
      atTop
      (𝓝 0) := by
  simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      etaConjReal_pos.le etaConjReal_lt_one).mul_const
        capInternalWindowDiameterBound

/-- Prefix cylinders of every infinite address shrink to zero diameter. -/
theorem tendsto_diam_windowWordPrefixCylinder_zero
    (address : CAPWindowBackwardAddress) :
    Tendsto
      (fun depth : ℕ =>
        Metric.diam
          (windowWordCylinder
            (windowWordPrefix depth address)))
      atTop
      (𝓝 0) := by
  apply squeeze_zero
    (fun depth => Metric.diam_nonneg)
    (fun depth =>
      diam_windowWordCylinder_le
        (windowWordPrefix depth address))
  exact
    tendsto_capWindowCylinderDiameterBound_zero

end

end CAPWindowFiniteCoding
end HatHull
end EEPRH
