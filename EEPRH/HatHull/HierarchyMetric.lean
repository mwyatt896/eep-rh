import EEPRH.HatHull.HierarchyTopology
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Instances.ZMod

/-!
# The intrinsic ultrametric of completed Hat hierarchy series

The completed hierarchy-series quotient has one binary coefficient at every
Hat inflation depth.  This file proves that its coherent inverse-limit
presentation is exactly the infinite coefficient stream, then transports the
standard first-disagreement ultrametric back to the quotient.

The metric is only a formal packaging of native finite-depth observations:
distance is determined by the first Hat hierarchy coefficient at which two
completed values differ.  No complex coordinate, Gamma function, zeta
function, or external analytic carrier appears here.
-/

namespace EEPRH
namespace HatHull

/-- Read the coefficient introduced at one particular hierarchy depth. -/
def hierarchyCoefficient
    (state : hierarchySeriesArithmetic.SemanticState)
    (index : ℕ) :
    ZMod 2 :=
  state.value (index + 1)
    ⟨index, Nat.lt_add_one index⟩

/-- Build a coherent inverse-limit hierarchy series from its coefficients. -/
def semanticOfCoefficients
    (coefficients : ℕ → ZMod 2) :
    hierarchySeriesArithmetic.SemanticState where
  value depth := fun index => coefficients index.1
  projective := by
    intro inner outer hio
    rfl

/-- Coefficient extraction after reconstruction is exact. -/
@[simp]
theorem hierarchyCoefficient_semanticOfCoefficients
    (coefficients : ℕ → ZMod 2) :
    hierarchyCoefficient
        (semanticOfCoefficients coefficients) =
      coefficients := by
  funext index
  rfl

/-- A coherent state is recovered exactly from all of its coefficients. -/
@[simp]
theorem semanticOfCoefficients_hierarchyCoefficient
    (state : hierarchySeriesArithmetic.SemanticState) :
    semanticOfCoefficients
        (hierarchyCoefficient state) =
      state := by
  apply ScaleIndexedEEPArithmetic.SemanticState.ext
  funext depth
  funext index
  unfold semanticOfCoefficients hierarchyCoefficient
  have hio : index.1 + 1 ≤ depth :=
    Nat.succ_le_iff.mpr index.2
  have hproject :=
    state.projective hio
  exact
    (congrFun hproject
      ⟨index.1, Nat.lt_add_one index.1⟩).symm

/-- Coherent hierarchy series are exactly infinite binary coefficient streams. -/
def semanticEquivCoefficientStream :
    hierarchySeriesArithmetic.SemanticState ≃
      (ℕ → ZMod 2) where
  toFun := hierarchyCoefficient
  invFun := semanticOfCoefficients
  left_inv := semanticOfCoefficients_hierarchyCoefficient
  right_inv := hierarchyCoefficient_semanticOfCoefficients

/-- The completed legal-branch quotient as its native hierarchy stream. -/
noncomputable def completeEEPEquivCoefficientStream :
    HatCompleteEEP ≃ (ℕ → ZMod 2) :=
  completeEEPEquivSemantic.trans
    semanticEquivCoefficientStream

/-- A coefficient seen at a deeper prefix agrees with its native stream value. -/
theorem hierarchyCoefficient_eq_value
    (state : hierarchySeriesArithmetic.SemanticState)
    {index depth : ℕ}
    (hindex : index < depth) :
    hierarchyCoefficient state index =
      state.value depth ⟨index, hindex⟩ := by
  have hio : index + 1 ≤ depth :=
    Nat.succ_le_iff.mpr hindex
  have hproject := state.projective hio
  exact
    (congrFun hproject
      ⟨index, Nat.lt_add_one index⟩).symm

/--
Finite-depth Hat agreement is exactly agreement of all stream coefficients
strictly below that depth.
-/
theorem HatCompleteEEP.sameAtDepth_iff_coefficients
    {depth : ℕ}
    {left right : HatCompleteEEP} :
    left.SameAtDepth depth right ↔
      ∀ index, index < depth →
        completeEEPEquivCoefficientStream left index =
          completeEEPEquivCoefficientStream right index := by
  constructor
  · intro h index hindex
    change
      hierarchyCoefficient left.semantic index =
        hierarchyCoefficient right.semantic index
    rw [hierarchyCoefficient_eq_value left.semantic hindex]
    rw [hierarchyCoefficient_eq_value right.semantic hindex]
    exact congrFun h ⟨index, hindex⟩
  · intro h
    unfold SameAtDepth
    funext index
    rw [← hierarchyCoefficient_eq_value left.semantic index.2]
    rw [← hierarchyCoefficient_eq_value right.semantic index.2]
    exact h index.1 index.2

noncomputable instance coefficientStreamMetricSpace :
    MetricSpace (ℕ → ZMod 2) :=
  PiNat.metricSpace

noncomputable instance coefficientStreamCompleteSpace :
    CompleteSpace (ℕ → ZMod 2) :=
  PiNat.completeSpace

/-- Native first-disagreement metric on completed hierarchy values. -/
noncomputable instance hatCompleteEEPMetricSpace :
    MetricSpace HatCompleteEEP :=
  MetricSpace.induced
    completeEEPEquivCoefficientStream
    completeEEPEquivCoefficientStream.injective
    coefficientStreamMetricSpace

/-- The hierarchy coefficient chart is an isometry by construction. -/
theorem coefficientStream_isometry :
    Isometry
      (completeEEPEquivCoefficientStream :
        HatCompleteEEP → (ℕ → ZMod 2)) :=
  MetricSpace.isometry_induced
    completeEEPEquivCoefficientStream
    completeEEPEquivCoefficientStream.injective

/-- The first-disagreement metric is genuinely nonarchimedean. -/
noncomputable instance hatCompleteEEPIsUltrametricDist :
    IsUltrametricDist HatCompleteEEP where
  dist_triangle_max left middle right := by
    exact
      PiNat.dist_triangle_nonarch
        (completeEEPEquivCoefficientStream left)
        (completeEEPEquivCoefficientStream middle)
        (completeEEPEquivCoefficientStream right)

/-- Completed Hat hierarchy series are complete for the intrinsic metric. -/
noncomputable instance hatCompleteEEPCompleteSpace :
    CompleteSpace HatCompleteEEP := by
  exact
    (completeSpace_congr
      coefficientStream_isometry.isUniformEmbedding).mpr
      inferInstance

/-- Finite hierarchy polynomials, represented by finitely supported streams. -/
abbrev FiniteHierarchySeries :=
  ℕ →₀ ZMod 2

/-- Embed one finite hierarchy polynomial into the completed EEP carrier. -/
noncomputable def finiteHierarchySeriesEmbed
    (series : FiniteHierarchySeries) :
    HatCompleteEEP :=
  completeEEPEquivCoefficientStream.symm series

@[simp]
theorem coefficientStream_finiteHierarchySeriesEmbed
    (series : FiniteHierarchySeries) :
    completeEEPEquivCoefficientStream
        (finiteHierarchySeriesEmbed series) =
      series :=
  completeEEPEquivCoefficientStream.apply_symm_apply series

/-- Truncate a completed hierarchy value to the first `cutoff` coefficients. -/
noncomputable def truncateHierarchySeries
    (value : HatCompleteEEP)
    (cutoff : ℕ) :
    FiniteHierarchySeries :=
  Finsupp.onFinset
    (Finset.range cutoff)
    (fun index =>
      if index < cutoff then
        completeEEPEquivCoefficientStream value index
      else
        0)
    (by
      intro index hnonzero
      by_contra hmem
      have hnotlt : ¬ index < cutoff := by
        simpa using hmem
      simp [hnotlt] at hnonzero)

@[simp]
theorem truncateHierarchySeries_apply_of_lt
    (value : HatCompleteEEP)
    (cutoff index : ℕ)
    (hindex : index < cutoff) :
    truncateHierarchySeries value cutoff index =
      completeEEPEquivCoefficientStream value index := by
  simp [truncateHierarchySeries, hindex]

/--
Finite hierarchy polynomials are dense in the completed hierarchy-series
carrier.  Thus the completed quotient is the metric completion of its native
finite-prefix arithmetic.
-/
theorem finiteHierarchySeriesEmbed_denseRange :
    DenseRange finiteHierarchySeriesEmbed := by
  rw [Metric.denseRange_iff]
  intro value radius hradius
  obtain ⟨cutoff, hcutoff⟩ :
      ∃ cutoff : ℕ,
        (1 / 2 : ℝ) ^ cutoff < radius :=
    exists_pow_lt_of_lt_one hradius (by norm_num)
  refine ⟨truncateHierarchySeries value cutoff, ?_⟩
  apply lt_of_le_of_lt
    (show
      dist value
          (finiteHierarchySeriesEmbed
            (truncateHierarchySeries value cutoff)) ≤
        (1 / 2 : ℝ) ^ cutoff
      from ?_)
    hcutoff
  change
    dist
        (completeEEPEquivCoefficientStream value)
        (completeEEPEquivCoefficientStream
          (finiteHierarchySeriesEmbed
            (truncateHierarchySeries value cutoff))) ≤
      (1 / 2 : ℝ) ^ cutoff
  rw [coefficientStream_finiteHierarchySeriesEmbed]
  rw [← PiNat.mem_cylinder_iff_dist_le]
  intro index hindex
  exact
    (truncateHierarchySeries_apply_of_lt
      value cutoff index hindex).symm

end HatHull
end EEPRH
