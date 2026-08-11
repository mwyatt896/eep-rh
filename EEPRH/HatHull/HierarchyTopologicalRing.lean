import EEPRH.HatHull.HierarchySeriesRing

/-!
# Topological ring laws of the completed Hat hierarchy series

This file identifies the intrinsic finite-observation convergence developed
for Hat hierarchy states with the standard metric convergence induced by the
first-disagreement ultrametric.  The previously proved cutoff laws for
addition and Fold then give standard continuity of the ring operations.
-/

namespace EEPRH
namespace HatHull
namespace HatCompleteEEP

/--
Intrinsic convergence by eventual finite-depth agreement is exactly metric
convergence in the native first-disagreement ultrametric.
-/
theorem hierarchyConvergesTo_iff_tendsto
    {sequence : ℕ → HatCompleteEEP}
    {limit : HatCompleteEEP} :
    HierarchyConvergesTo sequence limit ↔
      Filter.Tendsto sequence Filter.atTop
        (nhds limit) := by
  constructor
  · intro hconverges
    rw [Metric.tendsto_atTop]
    intro radius hradius
    obtain ⟨depth, hdepth⟩ :
        ∃ depth : ℕ,
          (1 / 2 : ℝ) ^ depth < radius :=
      exists_pow_lt_of_lt_one hradius (by norm_num)
    obtain ⟨cutoff, hcutoff⟩ :=
      hconverges depth
    refine ⟨cutoff, ?_⟩
    intro index hindex
    apply lt_of_le_of_lt
      (show dist (sequence index) limit ≤
        (1 / 2 : ℝ) ^ depth from ?_)
      hdepth
    change
      dist
          (completeEEPEquivCoefficientStream
            (sequence index))
          (completeEEPEquivCoefficientStream limit) ≤
        (1 / 2 : ℝ) ^ depth
    rw [← PiNat.mem_cylinder_iff_dist_le]
    rw [PiNat.mem_cylinder_iff]
    exact
      sameAtDepth_iff_coefficients.mp
        (hcutoff index hindex)
  · intro htendsto
    rw [Metric.tendsto_atTop] at htendsto
    intro depth
    obtain ⟨cutoff, hcutoff⟩ :=
      htendsto ((1 / 2 : ℝ) ^ depth)
        (by positivity)
    refine ⟨cutoff, ?_⟩
    intro index hindex
    rw [sameAtDepth_iff_coefficients]
    intro coefficient hcoefficient
    have hdist :
        dist
            (completeEEPEquivCoefficientStream
              (sequence index))
            (completeEEPEquivCoefficientStream limit) <
          (1 / 2 : ℝ) ^ depth := by
      exact hcutoff index hindex
    exact
      PiNat.apply_eq_of_dist_lt hdist
        (Nat.le_of_lt hcoefficient)

/-- Native hierarchy-series addition is continuous. -/
theorem continuous_add :
    Continuous
      (fun pair : HatCompleteEEP × HatCompleteEEP =>
        pair.1 + pair.2) := by
  rw [continuous_iff_seqContinuous]
  intro sequence limit hsequence
  have hleft :
      HierarchyConvergesTo
        (fun index => (sequence index).1)
        limit.1 :=
    hierarchyConvergesTo_iff_tendsto.mpr
      hsequence.fst_nhds
  have hright :
      HierarchyConvergesTo
        (fun index => (sequence index).2)
        limit.2 :=
    hierarchyConvergesTo_iff_tendsto.mpr
      hsequence.snd_nhds
  simpa [Function.comp_def] using
    hierarchyConvergesTo_iff_tendsto.mp
      (hierarchyConvergesTo_add hleft hright)

/-- Native hierarchy-series multiplication/Fold is continuous. -/
theorem continuous_mul :
    Continuous
      (fun pair : HatCompleteEEP × HatCompleteEEP =>
        pair.1 * pair.2) := by
  rw [continuous_iff_seqContinuous]
  intro sequence limit hsequence
  have hleft :
      HierarchyConvergesTo
        (fun index => (sequence index).1)
        limit.1 :=
    hierarchyConvergesTo_iff_tendsto.mpr
      hsequence.fst_nhds
  have hright :
      HierarchyConvergesTo
        (fun index => (sequence index).2)
        limit.2 :=
    hierarchyConvergesTo_iff_tendsto.mpr
      hsequence.snd_nhds
  simpa [Function.comp_def] using
    hierarchyConvergesTo_iff_tendsto.mp
      (hierarchyConvergesTo_mul hleft hright)

noncomputable instance hatCompleteEEPContinuousAdd :
    ContinuousAdd HatCompleteEEP where
  continuous_add := continuous_add

noncomputable instance hatCompleteEEPContinuousMul :
    ContinuousMul HatCompleteEEP where
  continuous_mul := continuous_mul

end HatCompleteEEP
end HatHull
end EEPRH
