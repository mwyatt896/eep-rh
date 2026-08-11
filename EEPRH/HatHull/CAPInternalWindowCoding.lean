import EEPRH.HatHull.CAPInternalWindowIFS
import EEPRH.HatHull.CAPAncestryPhaseCocycle

/-!
# Symbolic coding of the abstract CAP internal-window attractor

`CAPInternalWindowIFS` constructs the unique nonempty compact fixed family
of the exact twenty-four-state graph-directed star contraction.  This file
links that abstract attractor to legal infinite edge paths and then to the
already constructed outward CAP ancestry.

The direction matters.  A backward IFS address satisfies

`source(edge n) = target(edge (n+1))`.

This is exactly the typing direction of an outward supertile ancestry.  It
is opposite to the one-sided coarse-to-fine refinement address.

For every backward edge address this file proves:

* summability of its contracting translation series;
* the exact one-step affine coding equation;
* convergence of finite affine approximants chosen inside the fixed compact
  family; and
* membership of the coded phase in the appropriate abstract attractor
  component.

It then proves that the edge address induced by an outward CAP ancestry is
legal, that its code series is exactly `ancestryInternalPhase`, and hence
that the ancestry phase belongs to the corresponding component of
`capInternalWindows`.

Conversely, repeated use of the fixed-family equation supplies a legal
backward address for every point in every abstract component.  A uniform
finite-family compact bound makes the remaining contracted source point tend
to zero, yielding an exact component/range equality.

This converse is only a symbolic coding theorem for the abstract fixed
family.  It does not identify these compact components with a
cut-and-project window, the physical Hat hull, or a regular model set.  It
also proves no window interior, boundary regularity, disjointness,
recognizability, local finiteness, or uniqueness of symbolic coding.
-/

namespace EEPRH
namespace HatHull
namespace CAPInternalWindowCoding

open scoped BigOperators Topology
open Filter
open Set
open MetaTile
open CAPReturnFourierModule
open CAPSourceDisplacementTable
open CAPCutAndProjectDensity
open CAPHierarchyDigits
open CAPHierarchyTransversal
open CAPInternalHierarchyPhase
open CAPAncestryTransversal
open CAPAncestryInternalPhase
open CAPAncestryPhaseCocycle
open CAPInternalWindowIFS
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Infinite backward paths in the oriented occurrence graph -/

/--
Backward graph legality: the source colour of the current occurrence is the
target colour of the next, coarser occurrence.
-/
def BackwardWindowLegal
    (edges : ℕ → CAPWindowEdge) : Prop :=
  ∀ depth : ℕ,
    edgeSource (edges depth) =
      edgeTarget (edges (depth + 1))

/-- An infinite legal backward address of the graph-directed CAP IFS. -/
abbrev CAPWindowBackwardAddress :=
  {edges : ℕ → CAPWindowEdge //
    BackwardWindowLegal edges}

/-- Drop the first edge of a backward IFS address. -/
def windowAddressShift
    (address : CAPWindowBackwardAddress) :
    CAPWindowBackwardAddress :=
  ⟨fun depth => address.1 (depth + 1),
    by
      intro depth
      exact address.2 (depth + 1)⟩

@[simp] theorem windowAddressShift_apply
    (address : CAPWindowBackwardAddress)
    (depth : ℕ) :
    (windowAddressShift address).1 depth =
      address.1 (depth + 1) :=
  rfl

/-- Read an oriented source edge as the corresponding hierarchy letter. -/
def edgeHierarchyLetter
    (edge : CAPWindowEdge) :
    CAPHierarchyLetter :=
  ⟨⟨edge.1.1, edge.2⟩⟩

/--
The IFS translation of an edge is exactly the already bounded internal
oriented hierarchy digit.
-/
theorem edgeInternalTranslation_eq_internalOrientedDigit
    (edge : CAPWindowEdge) :
    edgeInternalTranslation edge =
      internalOrientedDigit
        edge.1.2
        (edgeHierarchyLetter edge) :=
  rfl

theorem norm_edgeInternalTranslation_le_bound
    (edge : CAPWindowEdge) :
    ‖edgeInternalTranslation edge‖ ≤
      internalHierarchyDigitBound := by
  rw [edgeInternalTranslation_eq_internalOrientedDigit]
  exact
    norm_internalOrientedDigit_le_bound
      edge.1.2 (edgeHierarchyLetter edge)

/-! ## The contracting address series -/

/-- Depth-`n` term of one backward edge code. -/
def windowAddressTerm
    (depth : ℕ)
    (address : CAPWindowBackwardAddress) :
    CAPProjectionPlane :=
  etaConjReal ^ depth •
    edgeInternalTranslation (address.1 depth)

theorem norm_windowAddressTerm_le_majorant
    (depth : ℕ)
    (address : CAPWindowBackwardAddress) :
    ‖windowAddressTerm depth address‖ ≤
      internalPhaseMajorant depth := by
  calc
    ‖windowAddressTerm depth address‖ =
        etaConjReal ^ depth *
          ‖edgeInternalTranslation
            (address.1 depth)‖ := by
      rw [windowAddressTerm, norm_smul,
        Real.norm_eq_abs,
        abs_of_nonneg
          (pow_nonneg etaConjReal_pos.le depth)]
    _ ≤
        etaConjReal ^ depth *
          internalHierarchyDigitBound :=
      mul_le_mul_of_nonneg_left
        (norm_edgeInternalTranslation_le_bound
          (address.1 depth))
        (pow_nonneg etaConjReal_pos.le depth)
    _ = internalPhaseMajorant depth := by
      rw [internalPhaseMajorant, mul_comm]

theorem summable_windowAddressTerm
    (address : CAPWindowBackwardAddress) :
    Summable
      (fun depth =>
        windowAddressTerm depth address) :=
  summable_internalPhaseMajorant.of_norm_bounded
    (fun depth =>
      norm_windowAddressTerm_le_majorant
        depth address)

/-- Canonical internal point coded by one backward edge address. -/
def windowAddressPhase
    (address : CAPWindowBackwardAddress) :
    CAPProjectionPlane :=
  ∑' depth : ℕ,
    windowAddressTerm depth address

theorem hasSum_windowAddressPhase
    (address : CAPWindowBackwardAddress) :
    HasSum
      (fun depth =>
        windowAddressTerm depth address)
      (windowAddressPhase address) :=
  (summable_windowAddressTerm address).hasSum

/-- Finite prefix sum of a backward edge address. -/
def windowAddressPartialSum
    (depth : ℕ)
    (address : CAPWindowBackwardAddress) :
    CAPProjectionPlane :=
  ∑ index ∈ Finset.range depth,
    windowAddressTerm index address

theorem tendsto_windowAddressPartialSum
    (address : CAPWindowBackwardAddress) :
    Tendsto
      (fun depth =>
        windowAddressPartialSum depth address)
      atTop
      (𝓝 (windowAddressPhase address)) :=
  (hasSum_windowAddressPhase address).tendsto_sum_nat

/-- Every positive-depth term is the contraction of the shifted term. -/
theorem windowAddressTerm_succ
    (address : CAPWindowBackwardAddress)
    (depth : ℕ) :
    windowAddressTerm (depth + 1) address =
      etaConjReal •
        windowAddressTerm depth
          (windowAddressShift address) := by
  rw [windowAddressTerm, windowAddressTerm,
    windowAddressShift_apply, pow_succ']
  rw [smul_smul]

/-- The positive-depth tail is the contracted phase of the shifted address. -/
theorem hasSum_shiftedWindowAddressTail
    (address : CAPWindowBackwardAddress) :
    HasSum
      (fun depth =>
        windowAddressTerm (depth + 1) address)
      (etaConjReal •
        windowAddressPhase
          (windowAddressShift address)) := by
  have shifted :=
    (hasSum_windowAddressPhase
      (windowAddressShift address)).const_smul
        etaConjReal
  convert shifted using 1
  funext depth
  exact windowAddressTerm_succ address depth

/-- Exact one-step affine coding equation for a backward graph path. -/
theorem windowAddressPhase_cocycle
    (address : CAPWindowBackwardAddress) :
    windowAddressPhase address =
      edgeAffine (address.1 0)
        (windowAddressPhase
          (windowAddressShift address)) := by
  have reconstructed :
      HasSum
        (fun depth =>
          windowAddressTerm depth address)
        (etaConjReal •
            windowAddressPhase
              (windowAddressShift address) +
          ∑ index ∈ Finset.range 1,
            windowAddressTerm index address) :=
    (hasSum_nat_add_iff 1).mp
      (hasSum_shiftedWindowAddressTail address)
  have equality :=
    (hasSum_windowAddressPhase address).unique
      reconstructed
  simpa [edgeAffine, windowAddressTerm,
    add_comm] using equality

/-! ## Finite approximants inside the fixed compact family -/

/-- One fixed point chosen from each nonempty compact attractor component. -/
def windowBasePoint
    (target : CAPWindowClass) :
    CAPProjectionPlane :=
  Classical.choose
    (capInternalWindows target).nonempty

theorem windowBasePoint_mem
    (target : CAPWindowClass) :
    windowBasePoint target ∈
      capInternalWindows target :=
  Classical.choose_spec
    (capInternalWindows target).nonempty

/-- A finite uniform bound for the finitely many chosen component points. -/
def windowBasePointNormBound : ℝ :=
  ∑ target : CAPWindowClass,
    ‖windowBasePoint target‖

theorem windowBasePointNormBound_nonneg :
    0 ≤ windowBasePointNormBound := by
  exact Finset.sum_nonneg
    (fun _ _ => norm_nonneg _)

theorem norm_windowBasePoint_le_bound
    (target : CAPWindowClass) :
    ‖windowBasePoint target‖ ≤
      windowBasePointNormBound := by
  rw [windowBasePointNormBound]
  exact
    Finset.single_le_sum
      (fun candidate _ => norm_nonneg
        (windowBasePoint candidate))
      (Finset.mem_univ target)

/--
Apply the first `depth` edge maps to a chosen point of the terminal
component.
-/
def windowAddressApproximation :
    ℕ → CAPWindowBackwardAddress →
      CAPProjectionPlane
  | 0, address =>
      windowBasePoint
        (edgeTarget (address.1 0))
  | depth + 1, address =>
      edgeAffine (address.1 0)
        (windowAddressApproximation depth
          (windowAddressShift address))

/-- Every finite affine approximant stays inside the initial target window. -/
theorem windowAddressApproximation_mem :
    ∀ (depth : ℕ)
      (address : CAPWindowBackwardAddress),
      windowAddressApproximation depth address ∈
        capInternalWindows
          (edgeTarget (address.1 0)) := by
  intro depth
  induction depth with
  | zero =>
      intro address
      exact windowBasePoint_mem _
  | succ depth inductionHypothesis =>
      intro address
      have shiftedMembership :=
        inductionHypothesis
          (windowAddressShift address)
      have sourceMembership :
          windowAddressApproximation depth
              (windowAddressShift address) ∈
            capInternalWindows
              (edgeSource (address.1 0)) := by
        rw [address.2 0]
        exact shiftedMembership
      exact
        (mem_capInternalWindows_iff
          (edgeTarget (address.1 0))
          (windowAddressApproximation
            (depth + 1) address)).2
          ⟨⟨address.1 0, rfl⟩,
            windowAddressApproximation depth
              (windowAddressShift address),
            sourceMembership,
            rfl⟩

/-- Front-recursion formula for finite address sums. -/
theorem windowAddressPartialSum_succ_front
    (depth : ℕ)
    (address : CAPWindowBackwardAddress) :
    windowAddressPartialSum (depth + 1) address =
      edgeInternalTranslation (address.1 0) +
        etaConjReal •
          windowAddressPartialSum depth
            (windowAddressShift address) := by
  rw [windowAddressPartialSum,
    Finset.sum_range_succ']
  simp only [windowAddressTerm, pow_zero,
    one_smul]
  rw [add_comm
    (∑ k ∈ Finset.range depth,
      etaConjReal ^ (k + 1) •
        edgeInternalTranslation
          (address.1 (k + 1)))
    (edgeInternalTranslation (address.1 0))]
  rw [add_right_inj]
  rw [windowAddressPartialSum]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro index membership
  exact windowAddressTerm_succ address index

/--
An approximant is its exact finite code sum plus the contracted chosen
terminal point.
-/
theorem windowAddressApproximation_eq :
    ∀ (depth : ℕ)
      (address : CAPWindowBackwardAddress),
      windowAddressApproximation depth address =
        windowAddressPartialSum depth address +
          etaConjReal ^ depth •
            windowBasePoint
              (edgeTarget (address.1 depth)) := by
  intro depth
  induction depth with
  | zero =>
      intro address
      simp [windowAddressApproximation,
        windowAddressPartialSum]
  | succ depth inductionHypothesis =>
      intro address
      rw [windowAddressApproximation,
        inductionHypothesis,
        edgeAffine,
        smul_add,
        smul_smul,
        windowAddressPartialSum_succ_front,
        pow_succ']
      simp only [windowAddressShift_apply]
      abel

theorem dist_windowAddressApproximation_partialSum_le
    (depth : ℕ)
    (address : CAPWindowBackwardAddress) :
    dist
        (windowAddressApproximation depth address)
        (windowAddressPartialSum depth address) ≤
      etaConjReal ^ depth *
        windowBasePointNormBound := by
  rw [windowAddressApproximation_eq,
    dist_eq_norm]
  simp only [add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs,
    abs_of_nonneg
      (pow_nonneg etaConjReal_pos.le depth)]
  exact
    mul_le_mul_of_nonneg_left
      (norm_windowBasePoint_le_bound
        (edgeTarget (address.1 depth)))
      (pow_nonneg etaConjReal_pos.le depth)

theorem tendsto_windowAddressApproximation
    (address : CAPWindowBackwardAddress) :
    Tendsto
      (fun depth =>
        windowAddressApproximation depth address)
      atTop
      (𝓝 (windowAddressPhase address)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero
    (fun depth => dist_nonneg)
    (fun depth => by
      calc
        dist
            (windowAddressApproximation depth address)
            (windowAddressPhase address) ≤
          dist
              (windowAddressApproximation depth address)
              (windowAddressPartialSum depth address) +
            dist
              (windowAddressPartialSum depth address)
              (windowAddressPhase address) :=
          dist_triangle _ _ _
        _ ≤
          etaConjReal ^ depth *
              windowBasePointNormBound +
            dist
              (windowAddressPartialSum depth address)
              (windowAddressPhase address) :=
          add_le_add
            (dist_windowAddressApproximation_partialSum_le
              depth address) le_rfl)
  simpa using
    (((tendsto_pow_atTop_nhds_zero_of_lt_one
          etaConjReal_pos.le etaConjReal_lt_one).mul_const
            windowBasePointNormBound).add
      (tendsto_iff_dist_tendsto_zero.mp
        (tendsto_windowAddressPartialSum address)))

/--
Every legal backward edge code belongs to the target component of the
abstract graph-directed fixed family.
-/
theorem windowAddressPhase_mem_capInternalWindows
    (address : CAPWindowBackwardAddress) :
    windowAddressPhase address ∈
      capInternalWindows
        (edgeTarget (address.1 0)) := by
  exact
    (capInternalWindows
      (edgeTarget (address.1 0))).isCompact.isClosed.mem_of_tendsto
        (tendsto_windowAddressApproximation address)
        (Eventually.of_forall
          (windowAddressApproximation_mem · address))

/-! ## Converse coding of every abstract attractor point -/

/--
A point together with the fixed-window component in which it lies.

This is an internal bookkeeping object for repeatedly applying the exact
fixed-family equation.  It does not identify the component with a physical
cut-and-project window.
-/
abbrev CAPWindowPoint :=
  Σ target : CAPWindowClass,
    {point : CAPProjectionPlane //
      point ∈ capInternalWindows target}

/--
One chosen predecessor witness for a point of the fixed family.

Existence follows directly from `mem_capInternalWindows_iff`; classical choice
only makes one coherent recursive address available as a definition.
-/
structure WindowPredecessor
    (state : CAPWindowPoint) where
  edge : IncomingEdge state.1
  sourcePoint : CAPProjectionPlane
  source_mem :
    sourcePoint ∈
      capInternalWindows
        (edgeSource edge.1)
  decomposition :
    state.2.1 =
      edgeAffine edge.1 sourcePoint

/-- The fixed-window equation supplies at least one predecessor witness. -/
theorem windowPredecessor_nonempty
    (state : CAPWindowPoint) :
    Nonempty (WindowPredecessor state) := by
  obtain ⟨edge, sourcePoint,
      sourceMembership, decomposition⟩ :=
    (mem_capInternalWindows_iff
      state.1 state.2.1).1 state.2.2
  exact
    ⟨{ edge := edge
       sourcePoint := sourcePoint
       source_mem := sourceMembership
       decomposition := decomposition }⟩

/-- Choose one predecessor witness supplied by the fixed-window equation. -/
noncomputable def windowPredecessor
    (state : CAPWindowPoint) :
    WindowPredecessor state :=
  Classical.choice
    (windowPredecessor_nonempty state)

/-- Move one step to the chosen source point and source component. -/
noncomputable def windowPredecessorState
    (state : CAPWindowPoint) :
    CAPWindowPoint :=
  ⟨edgeSource (windowPredecessor state).edge.1,
    ⟨(windowPredecessor state).sourcePoint,
      (windowPredecessor state).source_mem⟩⟩

/-- The recursively chosen tower of predecessor points. -/
noncomputable def windowBackwardState
    (initial : CAPWindowPoint) :
    ℕ → CAPWindowPoint
  | 0 => initial
  | depth + 1 =>
      windowPredecessorState
        (windowBackwardState initial depth)

/-- The occurrence edge chosen at each level of the predecessor tower. -/
noncomputable def windowBackwardEdge
    (initial : CAPWindowPoint)
    (depth : ℕ) :
    CAPWindowEdge :=
  (windowPredecessor
    (windowBackwardState initial depth)).edge.1

@[simp] theorem edgeTarget_windowBackwardEdge
    (initial : CAPWindowPoint)
    (depth : ℕ) :
    edgeTarget (windowBackwardEdge initial depth) =
      (windowBackwardState initial depth).1 :=
  (windowPredecessor
    (windowBackwardState initial depth)).edge.2

@[simp] theorem windowBackwardState_succ_target
    (initial : CAPWindowPoint)
    (depth : ℕ) :
    (windowBackwardState initial (depth + 1)).1 =
      edgeSource (windowBackwardEdge initial depth) :=
  rfl

@[simp] theorem windowBackwardState_succ_point
    (initial : CAPWindowPoint)
    (depth : ℕ) :
    (windowBackwardState initial (depth + 1)).2.1 =
      (windowPredecessor
        (windowBackwardState initial depth)).sourcePoint :=
  rfl

/-- Exact affine decomposition at every level of the chosen tower. -/
theorem windowBackwardState_decomposition
    (initial : CAPWindowPoint)
    (depth : ℕ) :
    (windowBackwardState initial depth).2.1 =
      edgeAffine
        (windowBackwardEdge initial depth)
        (windowBackwardState initial (depth + 1)).2.1 := by
  exact
    (windowPredecessor
      (windowBackwardState initial depth)).decomposition

/-- The chosen predecessor edges form a legal infinite backward address. -/
noncomputable def windowBackwardAddress
    (initial : CAPWindowPoint) :
    CAPWindowBackwardAddress :=
  ⟨windowBackwardEdge initial,
    by
      intro depth
      calc
        edgeSource
            (windowBackwardEdge initial depth) =
          (windowBackwardState initial
            (depth + 1)).1 := by
              rw [windowBackwardState_succ_target]
        _ =
          edgeTarget
            (windowBackwardEdge initial
              (depth + 1)) :=
            (edgeTarget_windowBackwardEdge
              initial (depth + 1)).symm⟩

@[simp] theorem windowBackwardAddress_apply
    (initial : CAPWindowPoint)
    (depth : ℕ) :
    (windowBackwardAddress initial).1 depth =
      windowBackwardEdge initial depth :=
  rfl

@[simp] theorem edgeTarget_windowBackwardAddress_zero
    (initial : CAPWindowPoint) :
    edgeTarget
        ((windowBackwardAddress initial).1 0) =
      initial.1 := by
  exact edgeTarget_windowBackwardEdge initial 0

/--
Uniform norm bound over all twenty-four compact fixed-window components.
-/
theorem exists_uniform_capInternalWindows_norm_bound :
    ∃ bound : ℝ,
      0 < bound ∧
      ∀ (target : CAPWindowClass)
        (point : CAPProjectionPlane),
        point ∈ capInternalWindows target →
          ‖point‖ ≤ bound := by
  let allWindows : Set CAPProjectionPlane :=
    ⋃ target : CAPWindowClass,
      (capInternalWindows target :
        Set CAPProjectionPlane)
  have compactAllWindows :
      IsCompact allWindows := by
    apply isCompact_iUnion
    intro target
    exact (capInternalWindows target).isCompact
  obtain ⟨bound, boundPositive, boundProperty⟩ :=
    compactAllWindows.isBounded.exists_pos_norm_le
  refine ⟨bound, boundPositive, ?_⟩
  intro target point membership
  apply boundProperty point
  exact Set.mem_iUnion.2 ⟨target, membership⟩

/-- Appending the last term to a finite address sum. -/
theorem windowAddressPartialSum_succ_back
    (depth : ℕ)
    (address : CAPWindowBackwardAddress) :
    windowAddressPartialSum (depth + 1) address =
      windowAddressPartialSum depth address +
        windowAddressTerm depth address := by
  change
    (∑ index ∈ Finset.range (depth + 1),
        windowAddressTerm index address) =
      (∑ index ∈ Finset.range depth,
        windowAddressTerm index address) +
          windowAddressTerm depth address
  rw [Finset.sum_range_succ]

/--
After `depth` predecessor choices, the initial point is the finite address
sum plus the contracted residual point in the terminal component.
-/
theorem windowBackwardState_finite_decomposition
    (initial : CAPWindowPoint) :
    ∀ depth : ℕ,
      initial.2.1 =
        windowAddressPartialSum depth
            (windowBackwardAddress initial) +
          etaConjReal ^ depth •
            (windowBackwardState initial depth).2.1 := by
  intro depth
  induction depth with
  | zero =>
      simp [windowAddressPartialSum,
        windowBackwardState]
  | succ depth inductionHypothesis =>
      rw [inductionHypothesis,
        windowBackwardState_decomposition,
        edgeAffine, smul_add, smul_smul,
        windowAddressPartialSum_succ_back,
        windowAddressTerm,
        windowBackwardAddress_apply,
        pow_succ']
      rw [mul_comm
        (etaConjReal ^ depth) etaConjReal]
      abel

/-- The contracted residual source point vanishes along the chosen tower. -/
theorem tendsto_windowBackwardState_residual_zero
    (initial : CAPWindowPoint) :
    Tendsto
      (fun depth =>
        etaConjReal ^ depth •
          (windowBackwardState initial depth).2.1)
      atTop
      (𝓝 0) := by
  obtain ⟨bound, _boundPositive,
      boundProperty⟩ :=
    exists_uniform_capInternalWindows_norm_bound
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero
    (g := fun depth =>
      etaConjReal ^ depth * bound)
    (fun depth => norm_nonneg
      (etaConjReal ^ depth •
        (windowBackwardState initial depth).2.1))
    (fun depth => by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg
          (pow_nonneg etaConjReal_pos.le depth)]
      exact
        mul_le_mul_of_nonneg_left
          (boundProperty
            (windowBackwardState initial depth).1
            (windowBackwardState initial depth).2.1
            (windowBackwardState initial depth).2.2)
          (pow_nonneg etaConjReal_pos.le depth))
  simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      etaConjReal_pos.le etaConjReal_lt_one).mul_const
        bound

/-- Finite address sums converge back to the initial fixed-window point. -/
theorem tendsto_windowBackwardAddress_partialSum
    (initial : CAPWindowPoint) :
    Tendsto
      (fun depth =>
        windowAddressPartialSum depth
          (windowBackwardAddress initial))
      atTop
      (𝓝 initial.2.1) := by
  have residualLimit :=
    tendsto_windowBackwardState_residual_zero
      initial
  have reconstructedLimit :=
    (tendsto_const_nhds
      (x := initial.2.1)).sub residualLimit
  have normalizedLimit :
      Tendsto
        (fun depth =>
          initial.2.1 -
            etaConjReal ^ depth •
              (windowBackwardState initial depth).2.1)
        atTop
        (𝓝 initial.2.1) := by
    simpa using reconstructedLimit
  convert normalizedLimit using 1
  funext depth
  have decomposition :=
    windowBackwardState_finite_decomposition
      initial depth
  rw [decomposition]
  abel

/-- The code of the recursively chosen backward address is the initial point. -/
theorem windowAddressPhase_windowBackwardAddress
    (initial : CAPWindowPoint) :
    windowAddressPhase
        (windowBackwardAddress initial) =
      initial.2.1 := by
  exact
    tendsto_nhds_unique
      (tendsto_windowAddressPartialSum
        (windowBackwardAddress initial))
      (tendsto_windowBackwardAddress_partialSum
        initial)

/--
Converse coding theorem: every point of every abstract fixed-window component
has a legal infinite backward edge code with the requested initial target.
-/
theorem exists_windowAddressPhase_eq_of_mem
    (target : CAPWindowClass)
    (point : CAPProjectionPlane)
    (membership :
      point ∈ capInternalWindows target) :
    ∃ address : CAPWindowBackwardAddress,
      edgeTarget (address.1 0) = target ∧
        windowAddressPhase address = point := by
  let initial : CAPWindowPoint :=
    ⟨target, ⟨point, membership⟩⟩
  exact
    ⟨windowBackwardAddress initial,
      edgeTarget_windowBackwardAddress_zero initial,
      windowAddressPhase_windowBackwardAddress initial⟩

/-- Backward addresses whose first edge ends in the requested component. -/
abbrev CAPWindowAddressesAt
    (target : CAPWindowClass) :=
  {address : CAPWindowBackwardAddress //
    edgeTarget (address.1 0) = target}

/--
Each abstract fixed-window component is exactly the range of its legal
backward symbolic codes.
-/
theorem capInternalWindows_eq_range_windowAddressPhase
    (target : CAPWindowClass) :
    (capInternalWindows target :
        Set CAPProjectionPlane) =
      Set.range
        (fun address : CAPWindowAddressesAt target =>
          windowAddressPhase address.1) := by
  ext point
  constructor
  · intro membership
    obtain ⟨address, targetEquation,
        phaseEquation⟩ :=
      exists_windowAddressPhase_eq_of_mem
        target point membership
    exact
      ⟨⟨address, targetEquation⟩,
        phaseEquation⟩
  · rintro ⟨address, phaseEquation⟩
    rw [← phaseEquation]
    change
      windowAddressPhase address.1 ∈
        (capInternalWindows target :
          Set CAPProjectionPlane)
    have membership :=
      windowAddressPhase_mem_capInternalWindows
        address.1
    change
      windowAddressPhase address.1 ∈
        (capInternalWindows
          (edgeTarget (address.1.1 0)) :
            Set CAPProjectionPlane)
      at membership
    rw [address.2] at membership
    exact membership

/-! ## Exact bridge from outward ancestry -/

/-- Oriented IFS edge belonging to one level of an outward ancestry. -/
def ancestryWindowEdge
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    CAPWindowEdge :=
  ⟨((ancestryLetter address depth).step.parent,
      ancestryParentOrientation address depth),
    (ancestryLetter address depth).step.2⟩

/-- Target class of the ancestry edge is the current child tile. -/
theorem edgeTarget_ancestryWindowEdge
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    edgeTarget (ancestryWindowEdge address depth) =
      ((ancestryLetter address depth).step.child,
        ancestryTileOrientation address depth) := by
  apply Prod.ext
  · rfl
  · exact
      ancestry_parent_add_relative_eq_child
        address depth

/-- Source class of one ancestry edge is the next edge's target class. -/
theorem ancestryWindowEdge_backward_legal
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    edgeSource (ancestryWindowEdge address depth) =
      edgeTarget
        (ancestryWindowEdge address (depth + 1)) := by
  rw [edgeTarget_ancestryWindowEdge]
  apply Prod.ext
  · exact
      congrArg CAPMetaTileLetter.tile
        (address.2 depth)
  · rfl

/-- Every outward CAP ancestry is a legal backward address of the IFS graph. -/
def ancestryWindowAddress
    (address : CAPAncestryAddress) :
    CAPWindowBackwardAddress :=
  ⟨ancestryWindowEdge address,
    ancestryWindowEdge_backward_legal address⟩

/-- IFS translation and ancestry digit are literally the same star digit. -/
theorem edgeInternalTranslation_ancestryWindowEdge
    (address : CAPAncestryAddress)
    (depth : ℕ) :
    edgeInternalTranslation
        (ancestryWindowEdge address depth) =
      ancestryInternalDigit address depth :=
  rfl

/-- The abstract edge-code series is exactly the canonical ancestry phase. -/
theorem windowAddressPhase_ancestryWindowAddress
    (address : CAPAncestryAddress) :
    windowAddressPhase
        (ancestryWindowAddress address) =
      ancestryInternalPhase address := by
  apply tsum_congr
  intro depth
  change
    etaConjReal ^ depth •
        edgeInternalTranslation
          (ancestryWindowEdge address depth) =
      ancestryPhaseTerm depth address
  rw [edgeInternalTranslation_ancestryWindowEdge,
    ancestryPhaseTerm]

/--
Every canonical outward ancestry phase belongs to the abstract attractor
component of its level-zero oriented child class.
-/
theorem ancestryInternalPhase_mem_capInternalWindows
    (address : CAPAncestryAddress) :
    ancestryInternalPhase address ∈
      capInternalWindows
        ((ancestryLetter address 0).step.child, 0) := by
  rw [←
    windowAddressPhase_ancestryWindowAddress
      address]
  have membership :=
    windowAddressPhase_mem_capInternalWindows
      (ancestryWindowAddress address)
  change
    windowAddressPhase
        (ancestryWindowAddress address) ∈
      capInternalWindows
        (edgeTarget
          (ancestryWindowEdge address 0))
      at membership
  rw [edgeTarget_ancestryWindowEdge] at membership
  exact membership

/-!
The converse address chosen above is noncanonical.  Component range equality
therefore asserts existence, not uniqueness, of an address.  Nothing in this
file promotes the abstract symbolic attractor to a geometric model-set
window or supplies any of the regularity and physical-hull identifications
excluded in the module header.
-/

end

end CAPInternalWindowCoding
end HatHull
end EEPRH
