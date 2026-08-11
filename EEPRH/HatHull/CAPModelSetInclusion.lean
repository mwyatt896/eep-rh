import EEPRH.HatHull.CAPInfinitePointPatch
import EEPRH.HatHull.CAPTotalInternalWindow

/-!
# The unconditional fixed-H support-to-model-set inclusion

The exact rank-four CAP coefficient carrier has two published projections:

* `capPhysicalProjection` to the physical plane; and
* `capInternalProjection` to the contracting internal plane.

This file defines the model set selected by the already constructed total
compact CAP window.  It then proves the strongest physical statement that
follows unconditionally from the authenticated source occurrence table:
every control-point coefficient in the increasing fixed-`H⁰` occurrence
support has internal projection in the total window, so its physical
projection belongs to that model set.

The proof is exact and does not use numerical sampling.  Its base address is
the source-authenticated fixed `H⁰` child at zero displacement.  Its
inductive step is the identity

`star(refine(c)) = edgeAffine(star(c))`.

Thus a finite descendant path is extended outward by the fixed zero
self-loop implicitly through window membership; no unproved physical-hull
normalization is needed.

Only the one-way support inclusion is asserted here.  The companion
`CAPModelSetLocalFiniteness` proves local finiteness.  Reverse inclusion,
model-set equality, relative or natural density, polygonal coverage,
recognizability, and identification with the physical Hat hull remain
separate.
-/

namespace EEPRH
namespace HatHull
namespace CAPModelSetInclusion

open Set
open MetaTile
open CAPReturnFourierModule
open CAPSourceDisplacementTable
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open CAPTotalInternalWindow
open CAPPointedPatchTower
open CAPInfinitePointPatch

noncomputable section

/-! ## The total-window model set -/

/--
Physical projections of rank-four CAP coefficients selected by the total
compact internal window.
-/
def capTotalWindowModelSet : Set CAPProjectionPlane :=
  capPhysicalProjection ''
    {coefficient : CAPCoeff |
      capInternalProjection coefficient ∈
        capTotalInternalWindow}

@[simp] theorem mem_capTotalWindowModelSet_iff
    (point : CAPProjectionPlane) :
    point ∈ capTotalWindowModelSet ↔
      ∃ coefficient : CAPCoeff,
        capInternalProjection coefficient ∈
            capTotalInternalWindow ∧
          capPhysicalProjection coefficient = point := by
  constructor
  · rintro ⟨coefficient, membership, rfl⟩
    exact ⟨coefficient, membership, rfl⟩
  · rintro ⟨coefficient, membership, rfl⟩
    exact ⟨coefficient, membership, rfl⟩

/-! ## The fixed zero address -/

/-- The exact zero-displacement `H⁰ → H⁰` source edge. -/
def fixedHZeroWindowEdge : CAPWindowEdge :=
  ⟨(H, 0), fixedHChildSlot⟩

@[simp] theorem edgeSource_fixedHZeroWindowEdge :
    edgeSource fixedHZeroWindowEdge = (H, 0) :=
  rfl

@[simp] theorem edgeTarget_fixedHZeroWindowEdge :
    edgeTarget fixedHZeroWindowEdge = (H, 0) := by
  apply Prod.ext
  · exact fixedHChildSlot_type
  · simp [fixedHZeroWindowEdge, edgeTarget,
      orientedChildClass,
      fixedHChildSlot_orientation,
      addOrientation]

@[simp] theorem edgeInternalTranslation_fixedHZeroWindowEdge :
    edgeInternalTranslation fixedHZeroWindowEdge = 0 := by
  simp [fixedHZeroWindowEdge, edgeInternalTranslation]

/-- The legal infinite backward address that remains on the fixed `H⁰` edge. -/
def fixedHZeroWindowAddress : CAPWindowBackwardAddress :=
  ⟨fun _ => fixedHZeroWindowEdge, by
    intro depth
    simp⟩

@[simp] theorem windowAddressTerm_fixedHZeroWindowAddress
    (depth : ℕ) :
    windowAddressTerm depth fixedHZeroWindowAddress = 0 := by
  simp [windowAddressTerm, fixedHZeroWindowAddress]

@[simp] theorem windowAddressPhase_fixedHZeroWindowAddress :
    windowAddressPhase fixedHZeroWindowAddress = 0 := by
  simp [windowAddressPhase]

/--
Prepend one finer occurrence edge to an already legal outward address.

The compatibility equation says that the new edge's source is the old
address's initial target.  This is exactly the reversal of one
coarse-to-fine descendant step.
-/
def prependWindowAddress
    (edge : CAPWindowEdge)
    (address : CAPWindowBackwardAddress)
    (compatibility :
      edgeSource edge =
        edgeTarget (address.1 0)) :
    CAPWindowBackwardAddress :=
  ⟨fun depth =>
      match depth with
      | 0 => edge
      | inner + 1 => address.1 inner,
    by
      intro depth
      cases depth with
      | zero =>
          exact compatibility
      | succ depth =>
          exact address.2 depth⟩

@[simp] theorem prependWindowAddress_zero
    (edge : CAPWindowEdge)
    (address : CAPWindowBackwardAddress)
    (compatibility :
      edgeSource edge =
        edgeTarget (address.1 0)) :
    (prependWindowAddress edge address compatibility).1 0 =
      edge :=
  rfl

@[simp] theorem windowAddressShift_prependWindowAddress
    (edge : CAPWindowEdge)
    (address : CAPWindowBackwardAddress)
    (compatibility :
      edgeSource edge =
        edgeTarget (address.1 0)) :
    windowAddressShift
        (prependWindowAddress edge address compatibility) =
      address := by
  apply Subtype.ext
  rfl

/--
Prepending an occurrence edge applies exactly that edge's affine star map
to the old address phase.
-/
theorem windowAddressPhase_prependWindowAddress
    (edge : CAPWindowEdge)
    (address : CAPWindowBackwardAddress)
    (compatibility :
      edgeSource edge =
        edgeTarget (address.1 0)) :
    windowAddressPhase
        (prependWindowAddress edge address compatibility) =
      edgeAffine edge
        (windowAddressPhase address) := by
  rw [windowAddressPhase_cocycle,
    windowAddressShift_prependWindowAddress]
  rfl

/--
The zero CAP coefficient is admitted by the `H⁰` component.  This is the
infinite fixed-loop extension of the empty finite descendant path.
-/
theorem zero_mem_capInternalWindows_H0 :
    (0 : CAPProjectionPlane) ∈
      capInternalWindows (H, 0) := by
  rw [← windowAddressPhase_fixedHZeroWindowAddress]
  have membership :=
    windowAddressPhase_mem_capInternalWindows
      fixedHZeroWindowAddress
  simpa [fixedHZeroWindowAddress] using membership

/-! ## Refinement preserves component membership -/

/-- The oriented window edge selected by refining one pointed occurrence. -/
def pointedRefinementEdge
    (parent : CAPPointedTile)
    (slot : ChildSlot parent.kind) :
    CAPWindowEdge :=
  ⟨(parent.kind, parent.orientation), slot⟩

@[simp] theorem edgeSource_pointedRefinementEdge
    (parent : CAPPointedTile)
    (slot : ChildSlot parent.kind) :
    edgeSource (pointedRefinementEdge parent slot) =
      (parent.kind, parent.orientation) :=
  rfl

@[simp] theorem edgeTarget_pointedRefinementEdge
    (parent : CAPPointedTile)
    (slot : ChildSlot parent.kind) :
    edgeTarget (pointedRefinementEdge parent slot) =
      ((parent.refine slot).kind,
        (parent.refine slot).orientation) :=
  rfl

/--
The internal projection of a refined control point is exactly the affine
star image belonging to its authenticated oriented source edge.
-/
theorem capInternalProjection_refine
    (parent : CAPPointedTile)
    (slot : ChildSlot parent.kind) :
    capInternalProjection
        (parent.refine slot).controlPoint =
      edgeAffine
        (pointedRefinementEdge parent slot)
        (capInternalProjection parent.controlPoint) := by
  rw [refine_controlPoint, map_add,
    capInternalProjection_inflate]
  rfl

/--
One authenticated pointed refinement carries source-component membership
to target-component membership.
-/
theorem capInternalProjection_refine_mem
    (parent : CAPPointedTile)
    (membership :
      capInternalProjection parent.controlPoint ∈
        capInternalWindows
          (parent.kind, parent.orientation))
    (slot : ChildSlot parent.kind) :
    capInternalProjection
        (parent.refine slot).controlPoint ∈
      capInternalWindows
        ((parent.refine slot).kind,
          (parent.refine slot).orientation) := by
  rw [capInternalProjection_refine]
  exact
    (mem_capInternalWindows_iff
      ((parent.refine slot).kind,
        (parent.refine slot).orientation)
      _).2
      ⟨⟨pointedRefinementEdge parent slot,
          edgeTarget_pointedRefinementEdge parent slot⟩,
        capInternalProjection parent.controlPoint,
        membership,
        rfl⟩

/-! ## Explicit fixed-tail codes of finite descendants -/

/--
An explicit legal backward window code for one pointed occurrence, with its
initial target class and phase authenticated against the occurrence record.
-/
structure PointedWindowCode
    (tile : CAPPointedTile) where
  address : CAPWindowBackwardAddress
  target_eq :
    edgeTarget (address.1 0) =
      (tile.kind, tile.orientation)
  phase_eq :
    windowAddressPhase address =
      capInternalProjection tile.controlPoint

/--
Prepending the exact refinement edge turns a code for a parent occurrence
into a code for its selected child.
-/
def PointedWindowCode.refine
    {parent : CAPPointedTile}
    (code : PointedWindowCode parent)
    (slot : ChildSlot parent.kind) :
    PointedWindowCode (parent.refine slot) := by
  let edge := pointedRefinementEdge parent slot
  have compatibility :
      edgeSource edge =
        edgeTarget (code.address.1 0) := by
    rw [edgeSource_pointedRefinementEdge]
    exact code.target_eq.symm
  let address :=
    prependWindowAddress
      edge code.address compatibility
  exact
    { address := address
      target_eq := by
        change
          edgeTarget edge =
            ((parent.refine slot).kind,
              (parent.refine slot).orientation)
        exact edgeTarget_pointedRefinementEdge parent slot
      phase_eq := by
        rw [windowAddressPhase_prependWindowAddress,
          code.phase_eq,
          capInternalProjection_refine] }

/-- The fixed zero self-loop is the explicit code for the reference `H⁰`. -/
def referenceHWindowCode :
    PointedWindowCode (referencePointedTile H) where
  address := fixedHZeroWindowAddress
  target_eq := by
    simp [fixedHZeroWindowAddress,
      referencePointedTile]
  phase_eq := by
    rw [windowAddressPhase_fixedHZeroWindowAddress]
    change
      (0 : CAPProjectionPlane) =
        capInternalProjection 0
    rw [map_zero]

/--
Follow a dependent child path while prepending every authenticated
refinement edge.  Beyond the finite reversed path, the address remains on
the fixed zero `H⁰` self-loop forever.
-/
def descendantWindowCode :
    {root : CAPPointedTile} →
      PointedWindowCode root →
        (depth : ℕ) →
          (path : CAPChildPath root.kind depth) →
            PointedWindowCode
              (descendantTile root depth path)
  | _, rootCode, 0, _ => rootCode
  | _, rootCode, depth + 1, path =>
      descendantWindowCode
        (rootCode.refine path.1)
        depth path.2

/--
Every finite fixed-H occurrence therefore has a concrete legal infinite
backward address, with exact target colour and exact internal phase.
-/
theorem exists_fixedTailWindowAddress_of_childPath
    (depth : ℕ)
    (path : CAPChildPath H depth) :
    ∃ address : CAPWindowBackwardAddress,
      edgeTarget (address.1 0) =
          ((pointedPatch
              (referencePointedTile H)
              depth path).kind,
            (pointedPatch
              (referencePointedTile H)
              depth path).orientation) ∧
        windowAddressPhase address =
          capInternalProjection
            (pointedPatch
              (referencePointedTile H)
              depth path).controlPoint := by
  let code :=
    descendantWindowCode
      referenceHWindowCode depth path
  exact
    ⟨code.address, code.target_eq, code.phase_eq⟩

/-! ## Every authenticated descendant is selected by the window -/

/--
Every finite descendant of an admitted pointed occurrence remains admitted
in the component indexed by its terminal type and absolute orientation.
-/
theorem descendant_internal_mem
    (root : CAPPointedTile)
    (rootMembership :
      capInternalProjection root.controlPoint ∈
        capInternalWindows
          (root.kind, root.orientation)) :
    ∀ (depth : ℕ)
      (path : CAPChildPath root.kind depth),
      capInternalProjection
          (descendantTile
            root
            depth path).controlPoint ∈
        capInternalWindows
          ((descendantTile
              root
              depth path).kind,
            (descendantTile
              root
              depth path).orientation) := by
  intro depth
  induction depth generalizing root with
  | zero =>
      intro path
      exact rootMembership
  | succ depth inductionHypothesis =>
      intro path
      rcases path with ⟨slot, tail⟩
      exact
        inductionHypothesis
          (root := root.refine slot)
          (capInternalProjection_refine_mem
            root rootMembership slot)
          tail

/--
Every finite descendant of the reference `H⁰` occurrence has its exact
internal coefficient in the component indexed by its terminal type and
absolute orientation.
-/
theorem referenceH_descendant_internal_mem
    (depth : ℕ)
    (path : CAPChildPath H depth) :
    capInternalProjection
        (descendantTile
          (referencePointedTile H)
          depth path).controlPoint ∈
      capInternalWindows
        ((descendantTile
            (referencePointedTile H)
            depth path).kind,
          (descendantTile
            (referencePointedTile H)
            depth path).orientation) := by
  apply
    descendant_internal_mem
      (referencePointedTile H)
  simpa only [referencePointedTile, map_zero] using
    zero_mem_capInternalWindows_H0

/--
Equivalent pointed-patch statement for each finite fixed-H occurrence.
-/
theorem pointedPatch_referenceH_internal_mem
    (depth : ℕ)
    (path : CAPChildPath H depth) :
    capInternalProjection
        (pointedPatch
          (referencePointedTile H)
          depth path).controlPoint ∈
      capInternalWindows
        ((pointedPatch
            (referencePointedTile H)
            depth path).kind,
          (pointedPatch
            (referencePointedTile H)
            depth path).orientation) :=
  referenceH_descendant_internal_mem depth path

/--
Every pointed tile in the increasing fixed-H support has internal projection
in its exact oriented component.
-/
theorem infiniteFixedHSupport_internal_mem_component
    {tile : CAPPointedTile}
    (membership : tile ∈ infiniteFixedHSupport) :
    capInternalProjection tile.controlPoint ∈
      capInternalWindows
        (tile.kind, tile.orientation) := by
  obtain ⟨depth, path, equality⟩ :=
    mem_infiniteFixedHSupport_has_path membership
  rw [← equality]
  exact pointedPatch_referenceH_internal_mem depth path

/-- Hence every fixed-H support coefficient lies in the total window. -/
theorem infiniteFixedHSupport_internal_mem_total
    {tile : CAPPointedTile}
    (membership : tile ∈ infiniteFixedHSupport) :
    capInternalProjection tile.controlPoint ∈
      capTotalInternalWindow := by
  apply
    capInternalWindows_subset_total
      (tile.kind, tile.orientation)
  exact
    infiniteFixedHSupport_internal_mem_component
      membership

/-! ## Physical support inclusion -/

/--
The physical projection of the exact control-point coefficient support.

This uses the published real Minkowski projection directly.  The common
physical quarter-turn used by `infiniteFixedHPhysicalSupport` is a separate
fixed coordinate convention.
-/
def infiniteFixedHProjectedSupport :
    Set CAPProjectionPlane :=
  {point |
    ∃ tile ∈ infiniteFixedHSupport,
      capPhysicalProjection tile.controlPoint = point}

@[simp] theorem mem_infiniteFixedHProjectedSupport_iff
    (point : CAPProjectionPlane) :
    point ∈ infiniteFixedHProjectedSupport ↔
      ∃ tile ∈ infiniteFixedHSupport,
        capPhysicalProjection tile.controlPoint = point :=
  Iff.rfl

/--
Unconditional one-way model-set inclusion for the authenticated infinite
fixed-H occurrence support.
-/
theorem infiniteFixedHProjectedSupport_subset_modelSet :
    infiniteFixedHProjectedSupport ⊆
      capTotalWindowModelSet := by
  intro point membership
  obtain ⟨tile, tileMembership, rfl⟩ := membership
  rw [mem_capTotalWindowModelSet_iff]
  exact
    ⟨tile.controlPoint,
      infiniteFixedHSupport_internal_mem_total
        tileMembership,
      rfl⟩

end

end CAPModelSetInclusion
end HatHull
end EEPRH
