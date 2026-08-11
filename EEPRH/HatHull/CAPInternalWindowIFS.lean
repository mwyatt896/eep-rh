import EEPRH.HatHull.CAPInternalHierarchyPhase
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The graph-directed CAP internal-window contraction

Baake--Gähler--Sadun's colored CAP control points have twenty-four states:
four metatile types in six orientations.  A source occurrence

`parent --(slot, d)--> child`

satisfies the physical control-point equation

`x_child = η x_parent + d`.

Under the published star embedding this becomes the contracting affine map

`y ↦ η₋ y + d⋆`,

where `0 < η₋ < 1`.  This file constructs the corresponding
graph-directed Hutchinson operator on twenty-four families of nonempty
compact subsets of the internal plane.  It proves:

* every oriented child colour has an incoming source occurrence;
* the operator preserves nonempty compactness;
* the operator is `η₋`-Lipschitz in the finite sup/Hausdorff metric;
* hence it has a unique fixed family of compact internal windows.

The construction uses the exact integral occurrence table and its star map.
It does **not** assert that these compact sets have nonempty interior,
boundary measure zero, disjoint interiors, or that they already identify
the geometric Hat hull with a regular model set.
-/

namespace EEPRH
namespace HatHull
namespace CAPInternalWindowIFS

open scoped BigOperators
open Set
open MetaTile
open CAPReturnFourierModule
open CAPControlPointSource
open CAPSourceDisplacementTable
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open AnalyticEEP.NativeHatFrequencyModule
open TopologicalSpace

noncomputable section

/-! ## The finite graph of oriented source occurrences -/

/-- The twenty-four oriented CAP window labels. -/
abbrev CAPWindowClass :=
  CAPOrientedMetaTile

/-- One edge of the oriented substitution graph. -/
abbrev CAPWindowEdge :=
  Σ parentClass : CAPWindowClass,
    ChildSlot parentClass.1

/-- Source colour of an oriented substitution edge. -/
def edgeSource
    (edge : CAPWindowEdge) : CAPWindowClass :=
  edge.1

/-- Target colour of an oriented substitution edge. -/
def edgeTarget
    (edge : CAPWindowEdge) : CAPWindowClass :=
  orientedChildClass edge.1 edge.2

/-- The exact integral star-translation carried by an oriented edge. -/
def edgeInternalTranslation
    (edge : CAPWindowEdge) : CAPProjectionPlane :=
  capInternalProjection
    (capXi ^ edge.1.2.1 *
      sourceChildDisplacementCoefficient
        edge.1.1 edge.2)

/-- Source slot zero of `T`, whose child is `H`. -/
def slotT0 : ChildSlot T :=
  ⟨0, by decide⟩

/-- Source slot three of `H`, whose child is `T`. -/
def slotH3 : ChildSlot H :=
  ⟨3, by decide⟩

/-- Source slot four of `H`, whose child is `P`. -/
def slotH4 : ChildSlot H :=
  ⟨4, by decide⟩

/-- Source slot zero of `P`, whose child is `F`. -/
def slotP0 : ChildSlot P :=
  ⟨0, by decide⟩

/-- A chosen incoming occurrence for every oriented target colour. -/
def incomingWitness :
    CAPWindowClass → CAPWindowEdge
  | (H, orientation) =>
      ⟨(T, orientation), slotT0⟩
  | (T, orientation) =>
      ⟨(H, addOrientation orientation 1),
        slotH3⟩
  | (P, orientation) =>
      ⟨(H, orientation), slotH4⟩
  | (F, orientation) =>
      ⟨(P, addOrientation orientation 1),
        slotP0⟩

/-- The chosen occurrence really ends at the requested target colour. -/
theorem edgeTarget_incomingWitness
    (target : CAPWindowClass) :
    edgeTarget (incomingWitness target) = target := by
  rcases target with ⟨kind, orientation⟩
  cases kind <;> fin_cases orientation <;> decide

/-- Incoming graph edges of one oriented target colour. -/
abbrev IncomingEdge
    (target : CAPWindowClass) :=
  {edge : CAPWindowEdge // edgeTarget edge = target}

instance incomingEdgeNonempty
    (target : CAPWindowClass) :
    Nonempty (IncomingEdge target) :=
  ⟨⟨incomingWitness target,
    edgeTarget_incomingWitness target⟩⟩

/-! ## Affine star maps and compact images -/

/--
The contracting affine star map attached to one oriented source occurrence.
-/
def edgeAffine
    (edge : CAPWindowEdge)
    (point : CAPProjectionPlane) :
    CAPProjectionPlane :=
  etaConjReal • point + edgeInternalTranslation edge

theorem continuous_edgeAffine
    (edge : CAPWindowEdge) :
    Continuous (edgeAffine edge) := by
  unfold edgeAffine
  fun_prop

/-- Every edge affine map is exactly `η₋`-Lipschitz. -/
theorem lipschitzWith_edgeAffine
    (edge : CAPWindowEdge) :
    LipschitzWith ⟨etaConjReal,
      etaConjReal_pos.le⟩ (edgeAffine edge) := by
  apply LipschitzWith.of_dist_le_mul
  intro left right
  simp only [edgeAffine, dist_add_right]
  rw [dist_smul₀]
  simp only [Real.norm_eq_abs,
    abs_of_pos etaConjReal_pos]
  change
    etaConjReal * dist left right ≤
      etaConjReal * dist left right
  exact le_rfl

/-- Nonempty compact internal sets used by the Hutchinson operator. -/
abbrev CAPInternalCompact :=
  NonemptyCompacts CAPProjectionPlane

/-- One affine image of one compact source window. -/
def edgeCompactImage
    (edge : CAPWindowEdge)
    (window : CAPInternalCompact) :
    CAPInternalCompact :=
  window.map (edgeAffine edge)
    (continuous_edgeAffine edge)

@[simp] theorem coe_edgeCompactImage
    (edge : CAPWindowEdge)
    (window : CAPInternalCompact) :
    (edgeCompactImage edge window :
      Set CAPProjectionPlane) =
      edgeAffine edge '' window := by
  exact NonemptyCompacts.coe_map _ _

/-! ## The graph-directed Hutchinson operator -/

/-- A family of one nonempty compact internal set per oriented CAP colour. -/
abbrev CAPWindowFamily :=
  CAPWindowClass → CAPInternalCompact

/--
One target component: the finite union of all contracted source windows
whose source occurrences end at `target`.
-/
def targetHutchinson
    (family : CAPWindowFamily)
    (target : CAPWindowClass) :
    CAPInternalCompact where
  carrier :=
    ⋃ edge : IncomingEdge target,
      (edgeCompactImage edge.1
        (family (edgeSource edge.1)) :
          Set CAPProjectionPlane)
  isCompact' := by
    apply isCompact_iUnion
    intro edge
    exact
      (edgeCompactImage edge.1
        (family (edgeSource edge.1))).isCompact
  nonempty' := by
    let edge : IncomingEdge target :=
      Classical.choice (incomingEdgeNonempty target)
    obtain ⟨point, hpoint⟩ :=
      (family (edgeSource edge.1)).nonempty
    refine ⟨edgeAffine edge.1 point, ?_⟩
    simp only [mem_iUnion]
    exact
      ⟨edge,
        by
          rw [coe_edgeCompactImage]
          exact ⟨point, hpoint, rfl⟩⟩

/-- The full twenty-four-state CAP internal Hutchinson operator. -/
def capWindowHutchinson
    (family : CAPWindowFamily) :
    CAPWindowFamily :=
  fun target => targetHutchinson family target

@[simp] theorem mem_targetHutchinson_iff
    (family : CAPWindowFamily)
    (target : CAPWindowClass)
    (point : CAPProjectionPlane) :
    point ∈
        (targetHutchinson family target :
          Set CAPProjectionPlane) ↔
      ∃ edge : IncomingEdge target,
        ∃ sourcePoint ∈
            family (edgeSource edge.1),
          point = edgeAffine edge.1 sourcePoint := by
  change
    point ∈
        (⋃ edge : IncomingEdge target,
          (edgeCompactImage edge.1
            (family (edgeSource edge.1)) :
              Set CAPProjectionPlane)) ↔ _
  constructor
  · intro hpoint
    rw [Set.mem_iUnion] at hpoint
    obtain ⟨edge, hedge⟩ := hpoint
    rw [coe_edgeCompactImage] at hedge
    obtain ⟨sourcePoint, hsource, heq⟩ := hedge
    exact
      ⟨edge, sourcePoint, hsource, heq.symm⟩
  · rintro ⟨edge, sourcePoint, hsource, heq⟩
    rw [Set.mem_iUnion]
    refine ⟨edge, ?_⟩
    rw [coe_edgeCompactImage]
    exact ⟨sourcePoint, hsource, heq.symm⟩

/-! ## Hausdorff contraction -/

private theorem exists_compact_point_dist_le
    (left right : CAPInternalCompact)
    (point : CAPProjectionPlane)
    (hpoint : point ∈ left) :
    ∃ other ∈ right,
      dist point other ≤ dist left right := by
  obtain ⟨other, hother,
      hdist⟩ :=
    right.isCompact.exists_infDist_eq_dist
      right.nonempty point
  refine ⟨other, hother, ?_⟩
  rw [← hdist]
  rw [Metric.NonemptyCompacts.dist_eq]
  exact
    Metric.infDist_le_hausdorffDist_of_mem
      hpoint
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        left.nonempty right.nonempty
        left.isCompact.isBounded
        right.isCompact.isBounded)

/-- One target union contracts by at most the global family distance. -/
theorem dist_targetHutchinson_le
    (left right : CAPWindowFamily)
    (target : CAPWindowClass) :
    dist (targetHutchinson left target)
        (targetHutchinson right target) ≤
      etaConjReal * dist left right := by
  rw [Metric.NonemptyCompacts.dist_eq]
  apply Metric.hausdorffDist_le_of_mem_dist
    (mul_nonneg etaConjReal_pos.le dist_nonneg)
  · intro point hpoint
    rw [mem_targetHutchinson_iff] at hpoint
    obtain ⟨edge, sourcePoint,
        hsource, rfl⟩ := hpoint
    obtain ⟨otherPoint, hother,
        hdistance⟩ :=
      exists_compact_point_dist_le
        (left (edgeSource edge.1))
        (right (edgeSource edge.1))
        sourcePoint hsource
    refine
      ⟨edgeAffine edge.1 otherPoint,
        (mem_targetHutchinson_iff
          right target _).2
          ⟨edge, otherPoint, hother, rfl⟩,
        ?_⟩
    calc
      dist (edgeAffine edge.1 sourcePoint)
          (edgeAffine edge.1 otherPoint) ≤
          etaConjReal *
            dist sourcePoint otherPoint := by
              exact
                (lipschitzWith_edgeAffine edge.1).dist_le_mul
                  sourcePoint otherPoint
      _ ≤ etaConjReal *
          dist
            (left (edgeSource edge.1))
            (right (edgeSource edge.1)) :=
            mul_le_mul_of_nonneg_left hdistance
              etaConjReal_pos.le
      _ ≤ etaConjReal * dist left right :=
            mul_le_mul_of_nonneg_left
              (dist_le_pi_dist _ _ (edgeSource edge.1))
              etaConjReal_pos.le
  · intro point hpoint
    rw [mem_targetHutchinson_iff] at hpoint
    obtain ⟨edge, sourcePoint,
        hsource, rfl⟩ := hpoint
    obtain ⟨otherPoint, hother,
        hdistance⟩ :=
      exists_compact_point_dist_le
        (right (edgeSource edge.1))
        (left (edgeSource edge.1))
        sourcePoint hsource
    refine
      ⟨edgeAffine edge.1 otherPoint,
        (mem_targetHutchinson_iff
          left target _).2
          ⟨edge, otherPoint, hother, rfl⟩,
        ?_⟩
    calc
      dist (edgeAffine edge.1 sourcePoint)
          (edgeAffine edge.1 otherPoint) ≤
          etaConjReal *
            dist sourcePoint otherPoint := by
              exact
                (lipschitzWith_edgeAffine edge.1).dist_le_mul
                  sourcePoint otherPoint
      _ ≤ etaConjReal *
          dist
            (right (edgeSource edge.1))
            (left (edgeSource edge.1)) :=
            mul_le_mul_of_nonneg_left hdistance
              etaConjReal_pos.le
      _ = etaConjReal *
          dist
            (left (edgeSource edge.1))
            (right (edgeSource edge.1)) := by
              rw [dist_comm]
      _ ≤ etaConjReal * dist left right :=
            mul_le_mul_of_nonneg_left
              (dist_le_pi_dist _ _ (edgeSource edge.1))
              etaConjReal_pos.le

/-- The full graph-directed operator is `η₋`-Lipschitz. -/
theorem lipschitzWith_capWindowHutchinson :
    LipschitzWith
      ⟨etaConjReal, etaConjReal_pos.le⟩
      capWindowHutchinson := by
  apply LipschitzWith.of_dist_le_mul
  intro left right
  apply
    (dist_pi_le_iff
      (mul_nonneg etaConjReal_pos.le
        dist_nonneg)).2
  intro target
  exact dist_targetHutchinson_le left right target

/-- The graph-directed CAP window operator is a strict contraction. -/
theorem contractingWith_capWindowHutchinson :
    ContractingWith
      ⟨etaConjReal, etaConjReal_pos.le⟩
      capWindowHutchinson :=
  ⟨by
      change etaConjReal < (1 : ℝ)
      exact etaConjReal_lt_one,
    lipschitzWith_capWindowHutchinson⟩

/-! ## The unique compact fixed-window family -/

/--
The canonical twenty-four-state compact internal-window family obtained by
Banach's fixed-point theorem.
-/
def capInternalWindows : CAPWindowFamily :=
  contractingWith_capWindowHutchinson.fixedPoint
    capWindowHutchinson

/-- The canonical compact window family satisfies the exact graph IFS. -/
theorem capInternalWindows_fixed :
    capWindowHutchinson capInternalWindows =
      capInternalWindows :=
  contractingWith_capWindowHutchinson.fixedPoint_isFixedPt

/-- The graph IFS has no other family of nonempty compact fixed sets. -/
theorem capInternalWindows_unique
    (family : CAPWindowFamily)
    (hfamily :
      capWindowHutchinson family = family) :
    family = capInternalWindows :=
  contractingWith_capWindowHutchinson.fixedPoint_unique
    hfamily

/-- Componentwise fixed-window equation in membership form. -/
theorem mem_capInternalWindows_iff
    (target : CAPWindowClass)
    (point : CAPProjectionPlane) :
    point ∈ capInternalWindows target ↔
      ∃ edge : IncomingEdge target,
        ∃ sourcePoint ∈
            capInternalWindows
              (edgeSource edge.1),
          point =
            edgeAffine edge.1 sourcePoint := by
  have hcomponent :
      targetHutchinson capInternalWindows target =
        capInternalWindows target :=
    congrFun capInternalWindows_fixed target
  calc
    point ∈ capInternalWindows target ↔
        point ∈
          targetHutchinson capInternalWindows target := by
            rw [hcomponent]
    _ ↔ _ :=
      mem_targetHutchinson_iff
        capInternalWindows target point

end
end CAPInternalWindowIFS
end HatHull
end EEPRH
