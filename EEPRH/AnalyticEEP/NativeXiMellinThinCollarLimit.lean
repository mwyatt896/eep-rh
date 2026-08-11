import EEPRH.AnalyticEEP.NativeXiMellinWeightedReadout
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Thin-collar exhaustion of the weighted Mellin reservoir

The weighted paired Mellin state lives on the finite scale measure
`a⁻² da`, restricted to `a > 1`.  This file exhausts that state by the
explicit tails

`a > ηₙ`, where `ηₙ = 1 + 1 / (n + 1)`.

Since `ηₙ ↓ 1`, the tail states converge in the genuine weighted `L²`
Hilbert norm to the full paired Mellin state.  The proof is assumption-free:
it uses only finite-measure `Lᵖ` convergence, uniform integrability inherited
from the full state, and pointwise convergence on the supported scale ray.

The final abstract lemma records the exact consequence needed by any proposed
scale transfer: if a fixed positive multiplier contracts every thin tail
against the full state, then it cannot exceed one whenever the full state is
nonzero.  No Xi-zero selection or Riemann-hypothesis premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinThinCollarLimit

open scoped Classical Topology QuadraticAlgebra ENNReal
open MeasureTheory Set Filter
open NativeXiMellinWeightedReadout
open NativePhaseHolomorphy

noncomputable section

/-! ## Explicit thin collars -/

/-- The `n`-th scale threshold, decreasing to the self-dual scale `1`. -/
def thinCollarEta (n : ℕ) : ℝ :=
  1 + 1 / (n + 1 : ℝ)

/-- The explicit thresholds converge to the self-dual scale. -/
theorem tendsto_thinCollarEta :
    Tendsto thinCollarEta atTop (𝓝 1) := by
  unfold thinCollarEta
  convert
    tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1))
          atTop (𝓝 0)) using 1 <;>
    norm_num

/-- The `n`-th weighted Mellin tail density on `a > ηₙ`. -/
def weightedMellinThinTailDensity
    (σ τ : ℝ) (n : ℕ) :
    ℝ → EuclideanPhase :=
  (Ioi (thinCollarEta n)).indicator
    (weightedPairedMellinDensity σ τ)

/-- Every thin tail remains in the same finite weighted `L²` reservoir. -/
theorem weightedMellinThinTailDensity_memLp_two
    (σ τ : ℝ) (n : ℕ) :
    MemLp
      (weightedMellinThinTailDensity σ τ n)
      2
      weightedLargeTimeMeasure := by
  exact
    (weightedPairedMellinDensity_memLp_two σ τ).indicator
      measurableSet_Ioi

/-- The `n`-th thin tail as an actual weighted Hilbert state. -/
def weightedMellinThinTailState
    (σ τ : ℝ) (n : ℕ) :
    Lp EuclideanPhase 2 weightedLargeTimeMeasure :=
  (weightedMellinThinTailDensity_memLp_two σ τ n).toLp
    (weightedMellinThinTailDensity σ τ n)

/-! ## Hilbert-norm exhaustion -/

/--
The moving family of tails is uniformly integrable in `L²`, because every
tail is a pointwise restriction of the one fixed full `L²` state.
-/
theorem weightedMellinThinTailDensity_unifIntegrable
    (σ τ : ℝ) :
    UnifIntegrable
      (weightedMellinThinTailDensity σ τ)
      2
      weightedLargeTimeMeasure := by
  intro ε hε
  obtain ⟨δ, hδpos, hfull⟩ :=
    (weightedPairedMellinDensity_memLp_two σ τ).eLpNorm_indicator_le
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      hε
  refine ⟨δ, hδpos, fun n s hs hμs => ?_⟩
  calc
    eLpNorm
        (s.indicator
          (weightedMellinThinTailDensity σ τ n))
        2 weightedLargeTimeMeasure =
      eLpNorm
        ((Ioi (thinCollarEta n)).indicator
          (s.indicator
            (weightedPairedMellinDensity σ τ)))
        2 weightedLargeTimeMeasure := by
          congr 1
          funext scale
          simp only [weightedMellinThinTailDensity,
            indicator_indicator, inter_comm]
    _ ≤
      eLpNorm
        (s.indicator
          (weightedPairedMellinDensity σ τ))
        2 weightedLargeTimeMeasure :=
      eLpNorm_indicator_le _
    _ ≤ ENNReal.ofReal ε :=
      hfull s hs hμs

/-- The moving tail densities converge almost everywhere to the full density. -/
theorem weightedMellinThinTailDensity_tendsto_ae
    (σ τ : ℝ) :
    ∀ᵐ scale ∂weightedLargeTimeMeasure,
      Tendsto
        (fun n =>
          weightedMellinThinTailDensity
            σ τ n scale)
        atTop
        (𝓝 (weightedPairedMellinDensity σ τ scale)) := by
  have hbase :
      ∀ᵐ scale ∂largeTimeBaseMeasure,
        scale ∈ Ioi (1 : ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  have hsupported :
      ∀ᵐ scale ∂weightedLargeTimeMeasure,
        scale ∈ Ioi (1 : ℝ) :=
    hbase.filter_mono
      (withDensity_absolutelyContinuous
        largeTimeBaseMeasure
        (fun scale =>
          ENNReal.ofReal
            (inverseSquareScaleWeight scale))).ae_le
  filter_upwards [hsupported] with scale hscale
  have heta :
      ∀ᶠ n in atTop,
        thinCollarEta n < scale :=
    tendsto_thinCollarEta.eventually
      (Iio_mem_nhds hscale)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [heta] with n hn
  unfold weightedMellinThinTailDensity
  symm
  exact
    indicator_of_mem hn
      (weightedPairedMellinDensity σ τ)

/--
The explicit thin-tail states exhaust the full weighted paired Mellin state
in the actual `L²` norm.
-/
theorem weightedMellinThinTailState_tendsto
    (σ τ : ℝ) :
    Tendsto
      (weightedMellinThinTailState σ τ)
      atTop
      (𝓝 (weightedPairedMellinL2State σ τ)) := by
  have hseminorm :
      Tendsto
        (fun n =>
          eLpNorm
            (weightedMellinThinTailDensity σ τ n -
              weightedPairedMellinDensity σ τ)
            2 weightedLargeTimeMeasure)
        atTop
        (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun n =>
        (weightedMellinThinTailDensity_memLp_two
          σ τ n).aestronglyMeasurable)
      (weightedPairedMellinDensity_memLp_two σ τ)
      (weightedMellinThinTailDensity_unifIntegrable σ τ)
      (weightedMellinThinTailDensity_tendsto_ae σ τ)
  exact
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (weightedMellinThinTailDensity σ τ)
      (weightedMellinThinTailDensity_memLp_two σ τ)
      (weightedPairedMellinDensity σ τ)
      (weightedPairedMellinDensity_memLp_two σ τ)).2
      hseminorm

/-- Consequently, the norms of the thin tails converge to the full norm. -/
theorem norm_weightedMellinThinTailState_tendsto
    (σ τ : ℝ) :
    Tendsto
      (fun n =>
        ‖weightedMellinThinTailState σ τ n‖)
      atTop
      (𝓝 ‖weightedPairedMellinL2State σ τ‖) :=
  (weightedMellinThinTailState_tendsto σ τ).norm

/-! ## The thin-tail contraction consequence -/

/--
If a positive scalar contracts every member of a norm-convergent exhaustion
of a nonzero state, then that scalar is at most one.
-/
theorem multiplier_le_one_of_tail_norm_limit
    {H : Type*}
    [NormedAddCommGroup H]
    (full : H)
    (tail : ℕ → H)
    (μ : ℝ)
    (hfull : full ≠ 0)
    (_hμ : 0 < μ)
    (htail :
      Tendsto (fun n => ‖tail n‖)
        atTop (𝓝 ‖full‖))
    (hcontract :
      ∀ n, μ * ‖tail n‖ ≤ ‖full‖) :
    μ ≤ 1 := by
  have hlimit :
      Tendsto
        (fun n => μ * ‖tail n‖)
        atTop
        (𝓝 (μ * ‖full‖)) :=
    tendsto_const_nhds.mul htail
  have hfinal :
      μ * ‖full‖ ≤ ‖full‖ :=
    le_of_tendsto hlimit
      (Eventually.of_forall hcontract)
  have hnorm : 0 < ‖full‖ :=
    norm_pos_iff.mpr hfull
  nlinarith

/--
Concrete specialization to the weighted paired Mellin thin-tail exhaustion.
-/
theorem multiplier_le_one_of_weightedMellinThinTail_contracts
    {σ τ μ : ℝ}
    (hstate :
      weightedPairedMellinL2State σ τ ≠ 0)
    (hμ : 0 < μ)
    (hcontract :
      ∀ n,
        μ * ‖weightedMellinThinTailState σ τ n‖ ≤
          ‖weightedPairedMellinL2State σ τ‖) :
    μ ≤ 1 :=
  multiplier_le_one_of_tail_norm_limit
    (weightedPairedMellinL2State σ τ)
    (weightedMellinThinTailState σ τ)
    μ hstate hμ
    (norm_weightedMellinThinTailState_tendsto σ τ)
    hcontract

end

end NativeXiMellinThinCollarLimit
end AnalyticEEP
end HatHull
end EEPRH
