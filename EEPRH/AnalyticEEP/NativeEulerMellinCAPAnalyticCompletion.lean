import EEPRH.AnalyticEEP.NativeXiMellinScaleCollar
import EEPRH.AnalyticEEP.NativeXiMellinWeightedReadout
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Analytic completion of the Euler--Mellin current by Hat inflation collars

The raw finite Euler products converge only on `re s > 1`; in particular,
their zero at `s = 0` prevents pointwise convergence to the entire completed
response on the whole plane.  This file performs the cutoff in the already
constructed theta--Mellin Hilbert carrier instead.

The `n`-th cutoff is the genuine Hat scale `etaReal^(n+1)`.  The weighted
paired Mellin state is split into two orthogonal ports:

* the finite bulk collar `(1, etaReal^(n+1)]`;
* the boundary tail `(etaReal^(n+1), infinity)`.

At every finite stage the two ports reconstruct the complete state and obey
an exact Pythagorean ledger.  As the Hat hierarchy inflates, the bulk states
converge in the native weighted `L²` norm to the complete Mellin state, the
boundary port converges to zero, and the existing bounded readout converges
to the native paired Mellin integral.  Thus analytic completion is performed
inside one positive Hilbert carrier, not by a scalar multiplicative
normalizer of the raw Euler products.

No zero-location, passivity, critical-line, or Riemann-hypothesis premise is
used.  This theorem completes the cutoff/limit bridge; it does not assert the
separate parameter-weighted lossless colligation needed for RH.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerMellinCAPAnalyticCompletion

open scoped Classical Topology QuadraticAlgebra ENNReal
open MeasureTheory Set Filter
open NativeCriticalStripDependency
open NativeInfinitePoissonRenormalization
open NativeSpectralEulerHalfPlane
open NativeSplitMellinContinuation
open NativePhaseHolomorphy
open NativeXiHolomorphy
open NativeXiMellinWeightedReadout

noncomputable section

/-! ## Genuine Hat inflation cutoffs -/

/-- The outer scale after `n+1` legal Hat inflations. -/
def hatInflationCutoff (n : ℕ) : ℝ :=
  etaReal ^ (n + 1)

/-- Every finite Hat cutoff lies strictly beyond the self-dual scale. -/
theorem one_lt_hatInflationCutoff (n : ℕ) :
    1 < hatInflationCutoff n := by
  unfold hatInflationCutoff
  exact one_lt_pow₀ one_lt_etaReal (Nat.succ_ne_zero n)

/-- The legal Hat cutoffs exhaust the positive scale ray. -/
theorem tendsto_hatInflationCutoff :
    Tendsto hatInflationCutoff atTop atTop := by
  unfold hatInflationCutoff
  exact
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_etaReal).comp
      (tendsto_add_atTop_nat 1)

/-- Scales retained by the `n`-th finite Hat patch. -/
def finiteHatMellinCollar (n : ℕ) : Set ℝ :=
  Ioc 1 (hatInflationCutoff n)

/-- The explicit boundary port outside the `n`-th finite Hat patch. -/
def finiteHatMellinTail (n : ℕ) : Set ℝ :=
  Ioi (hatInflationCutoff n)

theorem measurableSet_finiteHatMellinCollar (n : ℕ) :
    MeasurableSet (finiteHatMellinCollar n) :=
  measurableSet_Ioc

theorem measurableSet_finiteHatMellinTail (n : ℕ) :
    MeasurableSet (finiteHatMellinTail n) :=
  measurableSet_Ioi

theorem disjoint_finiteHatMellinCollar_tail (n : ℕ) :
    Disjoint (finiteHatMellinCollar n) (finiteHatMellinTail n) := by
  rw [Set.disjoint_left]
  intro scale hcollar htail
  exact (not_lt_of_ge hcollar.2) htail

theorem finiteHatMellinCollar_union_tail (n : ℕ) :
    finiteHatMellinCollar n ∪ finiteHatMellinTail n = Ioi 1 := by
  ext scale
  simp only [finiteHatMellinCollar, finiteHatMellinTail,
    mem_union, mem_Ioc, mem_Ioi]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact lt_trans (one_lt_hatInflationCutoff n) h
  · intro h
    by_cases hscale : scale ≤ hatInflationCutoff n
    · exact Or.inl ⟨h, hscale⟩
    · exact Or.inr (lt_of_not_ge hscale)

/-! ## The two finite CAP ports in one weighted Hilbert carrier -/

/-- Weighted Mellin density visible in the finite bulk collar. -/
def finiteHatMellinCollarDensity
    (σ τ : ℝ) (n : ℕ) : ℝ → EuclideanPhase :=
  (finiteHatMellinCollar n).indicator
    (weightedPairedMellinDensity σ τ)

/-- Weighted Mellin density retained in the outer boundary port. -/
def finiteHatMellinTailDensity
    (σ τ : ℝ) (n : ℕ) : ℝ → EuclideanPhase :=
  (finiteHatMellinTail n).indicator
    (weightedPairedMellinDensity σ τ)

theorem finiteHatMellinCollarDensity_memLp_two
    (σ τ : ℝ) (n : ℕ) :
    MemLp (finiteHatMellinCollarDensity σ τ n) 2
      weightedLargeTimeMeasure :=
  (weightedPairedMellinDensity_memLp_two σ τ).indicator
    (measurableSet_finiteHatMellinCollar n)

theorem finiteHatMellinTailDensity_memLp_two
    (σ τ : ℝ) (n : ℕ) :
    MemLp (finiteHatMellinTailDensity σ τ n) 2
      weightedLargeTimeMeasure :=
  (weightedPairedMellinDensity_memLp_two σ τ).indicator
    (measurableSet_finiteHatMellinTail n)

/-- Finite bulk port as a state in the native weighted Hilbert carrier. -/
def finiteHatMellinCollarState
    (σ τ : ℝ) (n : ℕ) :
    Lp EuclideanPhase 2 weightedLargeTimeMeasure :=
  (finiteHatMellinCollarDensity_memLp_two σ τ n).toLp
    (finiteHatMellinCollarDensity σ τ n)

/-- Explicit outer boundary port in the same carrier. -/
def finiteHatMellinTailState
    (σ τ : ℝ) (n : ℕ) :
    Lp EuclideanPhase 2 weightedLargeTimeMeasure :=
  (finiteHatMellinTailDensity_memLp_two σ τ n).toLp
    (finiteHatMellinTailDensity σ τ n)

/-- The two ports as one CAP companion state. -/
def finiteHatMellinCAPPorts
    (σ τ : ℝ) (n : ℕ) :
    Fin 2 → Lp EuclideanPhase 2 weightedLargeTimeMeasure :=
  ![finiteHatMellinCollarState σ τ n,
    finiteHatMellinTailState σ τ n]

/-- Every finite cutoff exactly reconstructs the completed Mellin state. -/
theorem finiteHatMellinCollar_add_tail
    (σ τ : ℝ) (n : ℕ) :
    finiteHatMellinCollarState σ τ n +
        finiteHatMellinTailState σ τ n =
      weightedPairedMellinL2State σ τ := by
  apply Lp.ext
  filter_upwards
    [(finiteHatMellinCollarDensity_memLp_two σ τ n).coeFn_toLp,
      (finiteHatMellinTailDensity_memLp_two σ τ n).coeFn_toLp,
      (weightedPairedMellinDensity_memLp_two σ τ).coeFn_toLp,
      Lp.coeFn_add
        (finiteHatMellinCollarState σ τ n)
        (finiteHatMellinTailState σ τ n),
      (withDensity_absolutelyContinuous
        largeTimeBaseMeasure
        (fun scale =>
          ENNReal.ofReal (inverseSquareScaleWeight scale))).ae_le
        (ae_restrict_mem measurableSet_Ioi)]
    with scale hcollar htail hfull hadd hscale
  rw [hadd]
  have hcollar' :
      (finiteHatMellinCollarState σ τ n :
        ℝ → EuclideanPhase) scale =
        finiteHatMellinCollarDensity σ τ n scale := by
    simpa [finiteHatMellinCollarState] using hcollar
  have htail' :
      (finiteHatMellinTailState σ τ n :
        ℝ → EuclideanPhase) scale =
        finiteHatMellinTailDensity σ τ n scale := by
    simpa [finiteHatMellinTailState] using htail
  have hfull' :
      (weightedPairedMellinL2State σ τ :
        ℝ → EuclideanPhase) scale =
        weightedPairedMellinDensity σ τ scale := by
    simpa [weightedPairedMellinL2State] using hfull
  change
    (finiteHatMellinCollarState σ τ n :
      ℝ → EuclideanPhase) scale +
        (finiteHatMellinTailState σ τ n :
          ℝ → EuclideanPhase) scale =
      (weightedPairedMellinL2State σ τ :
        ℝ → EuclideanPhase) scale
  rw [hcollar', htail', hfull']
  unfold finiteHatMellinCollarDensity
    finiteHatMellinTailDensity
  by_cases hle : scale ≤ hatInflationCutoff n
  · rw [Set.indicator_of_mem, Set.indicator_of_notMem]
    · exact add_zero _
    · exact not_lt_of_ge hle
    · exact ⟨hscale, hle⟩
  · rw [Set.indicator_of_notMem, Set.indicator_of_mem]
    · exact zero_add _
    · exact lt_of_not_ge hle
    · intro hmem
      exact hle hmem.2

/-- Bulk and boundary ports are orthogonal because their scale supports are
disjoint. -/
theorem finiteHatMellinCollar_orthogonal_tail
    (σ τ : ℝ) (n : ℕ) :
    inner ℝ
        (finiteHatMellinCollarState σ τ n)
        (finiteHatMellinTailState σ τ n) = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards
    [(finiteHatMellinCollarDensity_memLp_two σ τ n).coeFn_toLp,
      (finiteHatMellinTailDensity_memLp_two σ τ n).coeFn_toLp]
    with scale hcollar htail
  have hcollar' :
      (finiteHatMellinCollarState σ τ n :
        ℝ → EuclideanPhase) scale =
        finiteHatMellinCollarDensity σ τ n scale := by
    simpa [finiteHatMellinCollarState] using hcollar
  have htail' :
      (finiteHatMellinTailState σ τ n :
        ℝ → EuclideanPhase) scale =
        finiteHatMellinTailDensity σ τ n scale := by
    simpa [finiteHatMellinTailState] using htail
  rw [hcollar', htail']
  unfold finiteHatMellinCollarDensity finiteHatMellinTailDensity
  by_cases hmem : scale ∈ finiteHatMellinCollar n
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem]
    · simp
    · exact Set.disjoint_left.mp
        (disjoint_finiteHatMellinCollar_tail n) hmem
  · rw [Set.indicator_of_notMem hmem]
    simp

/-- Exact finite energy ledger including the outer boundary port. -/
theorem norm_weightedPairedMellinL2State_sq_eq_collar_add_tail
    (σ τ : ℝ) (n : ℕ) :
    ‖weightedPairedMellinL2State σ τ‖ ^ 2 =
      ‖finiteHatMellinCollarState σ τ n‖ ^ 2 +
        ‖finiteHatMellinTailState σ τ n‖ ^ 2 := by
  rw [← finiteHatMellinCollar_add_tail σ τ n]
  simpa only [pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (finiteHatMellinCollarState σ τ n)
      (finiteHatMellinTailState σ τ n)
      (finiteHatMellinCollar_orthogonal_tail σ τ n)

/-! ## Cutoff-to-completion convergence -/

/-- The finite collar densities are uniformly integrable because every one
is a restriction of the single complete weighted Mellin state. -/
theorem finiteHatMellinCollarDensity_unifIntegrable
    (σ τ : ℝ) :
    UnifIntegrable (finiteHatMellinCollarDensity σ τ) 2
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
        (s.indicator (finiteHatMellinCollarDensity σ τ n))
        2 weightedLargeTimeMeasure =
      eLpNorm
        ((finiteHatMellinCollar n).indicator
          (s.indicator (weightedPairedMellinDensity σ τ)))
        2 weightedLargeTimeMeasure := by
          congr 1
          funext scale
          simp only [finiteHatMellinCollarDensity,
            indicator_indicator, inter_comm]
    _ ≤
      eLpNorm
        (s.indicator (weightedPairedMellinDensity σ τ))
        2 weightedLargeTimeMeasure :=
      eLpNorm_indicator_le _
    _ ≤ ENNReal.ofReal ε := hfull s hs hμs

/-- Every supported scale eventually lies inside a finite Hat collar. -/
theorem finiteHatMellinCollarDensity_tendsto_ae
    (σ τ : ℝ) :
    ∀ᵐ scale ∂weightedLargeTimeMeasure,
      Tendsto
        (fun n => finiteHatMellinCollarDensity σ τ n scale)
        atTop
        (𝓝 (weightedPairedMellinDensity σ τ scale)) := by
  have hbase :
      ∀ᵐ scale ∂largeTimeBaseMeasure, scale ∈ Ioi (1 : ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  have hsupported :
      ∀ᵐ scale ∂weightedLargeTimeMeasure, scale ∈ Ioi (1 : ℝ) :=
    (withDensity_absolutelyContinuous
        largeTimeBaseMeasure
        (fun scale =>
          ENNReal.ofReal (inverseSquareScaleWeight scale))).ae_le hbase
  filter_upwards [hsupported] with scale hscale
  have hcutoff :
      ∀ᶠ n in atTop, scale ≤ hatInflationCutoff n :=
    tendsto_hatInflationCutoff.eventually (eventually_ge_atTop scale)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hcutoff] with n hn
  unfold finiteHatMellinCollarDensity
  symm
  have hmem : scale ∈ finiteHatMellinCollar n :=
    ⟨hscale, hn⟩
  rw [Set.indicator_of_mem hmem]

/-- The finite Hat collars converge in the actual weighted `L²` norm to the
completed Euler--Mellin state. -/
theorem finiteHatMellinCollarState_tendsto
    (σ τ : ℝ) :
    Tendsto (finiteHatMellinCollarState σ τ) atTop
      (𝓝 (weightedPairedMellinL2State σ τ)) := by
  have hseminorm :
      Tendsto
        (fun n =>
          eLpNorm
            (finiteHatMellinCollarDensity σ τ n -
              weightedPairedMellinDensity σ τ)
            2 weightedLargeTimeMeasure)
        atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun n =>
        (finiteHatMellinCollarDensity_memLp_two σ τ n).aestronglyMeasurable)
      (weightedPairedMellinDensity_memLp_two σ τ)
      (finiteHatMellinCollarDensity_unifIntegrable σ τ)
      (finiteHatMellinCollarDensity_tendsto_ae σ τ)
  exact
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (finiteHatMellinCollarDensity σ τ)
      (finiteHatMellinCollarDensity_memLp_two σ τ)
      (weightedPairedMellinDensity σ τ)
      (weightedPairedMellinDensity_memLp_two σ τ)).2
      hseminorm

/-- The explicit outer boundary port vanishes in Hilbert norm. -/
theorem finiteHatMellinTailState_tendsto_zero
    (σ τ : ℝ) :
    Tendsto (finiteHatMellinTailState σ τ) atTop (𝓝 0) := by
  have htail :
      finiteHatMellinTailState σ τ =
        fun n =>
          weightedPairedMellinL2State σ τ -
            finiteHatMellinCollarState σ τ n := by
    funext n
    apply eq_sub_of_add_eq
    simpa [add_comm] using finiteHatMellinCollar_add_tail σ τ n
  rw [htail]
  have hconstant :
      Tendsto
        (fun _n : ℕ => weightedPairedMellinL2State σ τ)
        atTop (𝓝 (weightedPairedMellinL2State σ τ)) :=
    tendsto_const_nhds
  simpa using
    hconstant.sub (finiteHatMellinCollarState_tendsto σ τ)

/-- The bounded readouts of finite Hat collars converge to the complete
Euclidean paired Mellin integral. -/
theorem weightedMellinReadout_finiteHatMellinCollarState_tendsto
    (σ τ : ℝ) :
    Tendsto
      (fun n =>
        weightedMellinReadout
          (finiteHatMellinCollarState σ τ n))
      atTop
      (𝓝 (euclideanPairedMellinIntegral (euclideanMk σ τ))) := by
  have hmap :=
    (weightedMellinReadout.continuous.tendsto
      (weightedPairedMellinL2State σ τ)).comp
        (finiteHatMellinCollarState_tendsto σ τ)
  change
    Tendsto
      (weightedMellinReadout ∘ finiteHatMellinCollarState σ τ)
      atTop
      (𝓝 (euclideanPairedMellinIntegral (euclideanMk σ τ)))
  simpa [weightedMellinReadout_weightedState] using hmap

/-- The finite pole-free Xi readout obtained from the same finite Hat collar.
The neutral, pole, and Archimedean factors are retained explicitly; only the
paired Mellin state is cut off. -/
def finiteHatEuclideanXiReadout
    (σ τ : ℝ) (n : ℕ) : EuclideanPhase :=
  euclideanHalf +
    euclideanQuarter *
      (euclideanMk σ τ * (euclideanMk σ τ - 1)) *
      weightedMellinReadout
        (finiteHatMellinCollarState σ τ n)

/-- Finite Hat Xi readouts converge to the intrinsic Euclidean EEP Xi. -/
theorem finiteHatEuclideanXiReadout_tendsto
    (σ τ : ℝ) :
    Tendsto (finiteHatEuclideanXiReadout σ τ) atTop
      (𝓝 (euclideanXiEEP (euclideanMk σ τ))) := by
  have hreadout :=
    weightedMellinReadout_finiteHatMellinCollarState_tendsto σ τ
  have hscaled :
      Tendsto
        (fun n =>
          (euclideanQuarter *
            (euclideanMk σ τ * (euclideanMk σ τ - 1))) *
            weightedMellinReadout
              (finiteHatMellinCollarState σ τ n))
        atTop
        (𝓝
          ((euclideanQuarter *
            (euclideanMk σ τ * (euclideanMk σ τ - 1))) *
            euclideanPairedMellinIntegral (euclideanMk σ τ))) :=
    tendsto_const_nhds.mul hreadout
  change
    Tendsto
      (fun n =>
        euclideanHalf +
          euclideanQuarter *
            (euclideanMk σ τ * (euclideanMk σ τ - 1)) *
            weightedMellinReadout
              (finiteHatMellinCollarState σ τ n))
      atTop
      (𝓝 (euclideanXiEEP (euclideanMk σ τ)))
  simpa [euclideanXiEEP] using tendsto_const_nhds.add hscaled

/-- The same finite readout transported to the native two-coordinate EEP
phase carrier. -/
def finiteHatNativeXiReadout
    (σ τ : ℝ) (n : ℕ) : PhaseScalar :=
  euclideanToPhase (finiteHatEuclideanXiReadout σ τ n)

/-- The transported finite Hat readouts converge to `nativeXiEEP`. -/
theorem finiteHatNativeXiReadout_tendsto
    (σ τ : ℝ) :
    Tendsto (finiteHatNativeXiReadout σ τ) atTop
      (𝓝 (NativeCompletedXiEEP.nativeXiEEP σ τ)) := by
  have hmap :=
    (euclideanToPhaseCLM.continuous.tendsto
      (euclideanXiEEP (euclideanMk σ τ))).comp
        (finiteHatEuclideanXiReadout_tendsto σ τ)
  change
    Tendsto
      (fun n =>
        euclideanToPhase
          (finiteHatEuclideanXiReadout σ τ n))
      atTop
      (𝓝 (NativeCompletedXiEEP.nativeXiEEP σ τ))
  convert hmap using 1
  · funext n
    rfl
  · exact congrArg 𝓝 (euclideanToPhase_xiEEP σ τ).symm

/-! ## Reflection and the global completion theorem -/

/-- Every finite collar is fixed by critical reflection. -/
theorem finiteHatMellinCollarState_reflection
    (σ τ : ℝ) (n : ℕ) :
    finiteHatMellinCollarState (reflectedSigma σ) (-τ) n =
      finiteHatMellinCollarState σ τ n := by
  unfold finiteHatMellinCollarState
  apply MemLp.toLp_congr
  filter_upwards with scale
  unfold finiteHatMellinCollarDensity
  by_cases hmem : scale ∈ finiteHatMellinCollar n
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    exact weightedPairedMellinDensity_reflection σ τ scale
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]

/-- Every finite boundary port is fixed by critical reflection. -/
theorem finiteHatMellinTailState_reflection
    (σ τ : ℝ) (n : ℕ) :
    finiteHatMellinTailState (reflectedSigma σ) (-τ) n =
      finiteHatMellinTailState σ τ n := by
  unfold finiteHatMellinTailState
  apply MemLp.toLp_congr
  filter_upwards with scale
  unfold finiteHatMellinTailDensity
  by_cases hmem : scale ∈ finiteHatMellinTail n
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    exact weightedPairedMellinDensity_reflection σ τ scale
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]

/--
The operator-compatible analytic completion in one statement.

Finite Hat collars and their boundary ports form an exact orthogonal ledger;
the collar exhausts the completed weighted Mellin state, the boundary port
vanishes, the bounded readout converges to the full paired Mellin integral,
and every finite approximant already obeys critical reflection.
-/
theorem nativeEulerMellinCAPAnalyticCompletion
    (σ τ : ℝ) :
    (∀ n : ℕ,
      finiteHatMellinCollarState σ τ n +
          finiteHatMellinTailState σ τ n =
        weightedPairedMellinL2State σ τ) ∧
    (∀ n : ℕ,
      ‖weightedPairedMellinL2State σ τ‖ ^ 2 =
        ‖finiteHatMellinCollarState σ τ n‖ ^ 2 +
          ‖finiteHatMellinTailState σ τ n‖ ^ 2) ∧
    Tendsto (finiteHatMellinCollarState σ τ) atTop
      (𝓝 (weightedPairedMellinL2State σ τ)) ∧
    Tendsto (finiteHatMellinTailState σ τ) atTop (𝓝 0) ∧
    Tendsto
      (fun n =>
        weightedMellinReadout
          (finiteHatMellinCollarState σ τ n))
      atTop
      (𝓝 (euclideanPairedMellinIntegral (euclideanMk σ τ))) ∧
    Tendsto (finiteHatNativeXiReadout σ τ) atTop
      (𝓝 (NativeCompletedXiEEP.nativeXiEEP σ τ)) ∧
    (∀ n : ℕ,
      finiteHatMellinCAPPorts (reflectedSigma σ) (-τ) n =
        finiteHatMellinCAPPorts σ τ n) := by
  refine ⟨finiteHatMellinCollar_add_tail σ τ,
    norm_weightedPairedMellinL2State_sq_eq_collar_add_tail σ τ,
    finiteHatMellinCollarState_tendsto σ τ,
    finiteHatMellinTailState_tendsto_zero σ τ,
    weightedMellinReadout_finiteHatMellinCollarState_tendsto σ τ,
    finiteHatNativeXiReadout_tendsto σ τ,
    ?_⟩
  intro n
  funext channel
  fin_cases channel
  · exact finiteHatMellinCollarState_reflection σ τ n
  · exact finiteHatMellinTailState_reflection σ τ n

end

end NativeEulerMellinCAPAnalyticCompletion
end AnalyticEEP
end HatHull
end EEPRH
