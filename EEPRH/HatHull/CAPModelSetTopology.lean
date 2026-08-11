import EEPRH.HatHull.CAPModelSetLocalFiniteness
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.DiscreteSubset

/-!
# Topology of the total-window CAP model set

The already proved closed-ball finiteness has three unconditional
topological consequences:

* the model set has no accumulation point in the physical plane;
* consequently it is both closed and discrete; and
* its exhaustion by integer-radius closed balls is countable.

These are consequences of local finiteness only.  They do not prove uniform
discreteness, relative density, the Delone property, reverse inclusion of the
fixed-`H⁰` source support, natural-density existence, polygonal coverage,
recognizability, or identification with a physical Hat hull.
-/

namespace EEPRH
namespace HatHull
namespace CAPModelSetTopology

open Set
open Filter
open Topology
open CAPCutAndProjectDensity
open CAPModelSetInclusion
open CAPModelSetLocalFiniteness

noncomputable section

/--
The intersection of the total-window model set with every compact physical
set is finite.
-/
theorem finite_capTotalWindowModelSet_inter_isCompact
    (compactSet : Set CAPProjectionPlane)
    (compactness : IsCompact compactSet) :
    (capTotalWindowModelSet ∩ compactSet).Finite := by
  obtain ⟨radius, subsetBall⟩ :=
    compactness.isBounded.subset_closedBall
      (0 : CAPProjectionPlane)
  exact
    (finite_capTotalWindowModelSet_inter_closedBall
      (0 : CAPProjectionPlane) radius).subset
      (inter_subset_inter_right
        capTotalWindowModelSet subsetBall)

/--
The total-window model set has no accumulation point anywhere in the
physical plane.
-/
theorem not_accPt_capTotalWindowModelSet
    (point : CAPProjectionPlane) :
    ¬ AccPt point (𝓟 capTotalWindowModelSet) := by
  intro accumulation
  have ballNeighborhood :
      Metric.ball point 1 ∈ 𝓝 point :=
    Metric.ball_mem_nhds point zero_lt_one
  have localAccumulation :
      AccPt point
        (𝓟
          (Metric.ball point 1 ∩
            capTotalWindowModelSet)) :=
    accumulation.nhds_inter ballNeighborhood
  have localInfinite :
      (Metric.ball point 1 ∩
        capTotalWindowModelSet).Infinite :=
    Set.Infinite.of_accPt localAccumulation
  have localFinite :
      (Metric.ball point 1 ∩
        capTotalWindowModelSet).Finite := by
    apply
      (finite_capTotalWindowModelSet_inter_closedBall
        point 1).subset
    intro nearby membership
    exact
      ⟨membership.2,
        Metric.ball_subset_closedBall membership.1⟩
  exact localInfinite localFinite

/-- The total-window model set is closed in the physical plane. -/
theorem isClosed_capTotalWindowModelSet :
    IsClosed capTotalWindowModelSet := by
  rw [isClosed_iff_accPt]
  intro point accumulation
  exact
    (not_accPt_capTotalWindowModelSet point
      accumulation).elim

/-- The total-window model set is a discrete subset of the physical plane. -/
theorem isDiscrete_capTotalWindowModelSet :
    IsDiscrete capTotalWindowModelSet := by
  rw [isDiscrete_iff_discreteTopology]
  exact
    discreteTopology_of_noAccPts
      (fun point _membership =>
        not_accPt_capTotalWindowModelSet point)

/--
The integer-radius closed-ball exhaustion of the total-window model set.
-/
def capTotalWindowModelSetExhaustion
    (radius : ℕ) :
    Set CAPProjectionPlane :=
  capTotalWindowModelSet ∩
    Metric.closedBall 0 radius

/-- Every set in the integer-radius exhaustion is finite. -/
theorem finite_capTotalWindowModelSetExhaustion
    (radius : ℕ) :
    (capTotalWindowModelSetExhaustion radius).Finite :=
  finite_capTotalWindowModelSet_inter_closedBall
    (0 : CAPProjectionPlane) radius

/-- The integer-radius closed-ball exhaustion covers the entire model set. -/
theorem iUnion_capTotalWindowModelSetExhaustion :
    (⋃ radius : ℕ,
      capTotalWindowModelSetExhaustion radius) =
        capTotalWindowModelSet := by
  apply Set.Subset.antisymm
  · rw [iUnion_subset_iff]
    intro radius
    exact inter_subset_left
  · intro point membership
    obtain ⟨radius, normBound⟩ :=
      exists_nat_gt ‖point‖
    rw [mem_iUnion]
    refine ⟨radius, membership, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact normBound.le

/-- The total-window model set is countable. -/
theorem countable_capTotalWindowModelSet :
    capTotalWindowModelSet.Countable := by
  rw [← iUnion_capTotalWindowModelSetExhaustion]
  exact
    Set.countable_iUnion
      (fun radius =>
        (finite_capTotalWindowModelSetExhaustion
          radius).countable)

end
end CAPModelSetTopology
end HatHull
end EEPRH
