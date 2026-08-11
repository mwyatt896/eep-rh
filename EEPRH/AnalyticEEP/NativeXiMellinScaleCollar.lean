import EEPRH.AnalyticEEP.NativeXiMellinL2Reservoir
import EEPRH.AnalyticEEP.NativeCriticalStripDependency

/-!
# One-scale collar/tail decomposition of the native Mellin reservoir

Fix one legal inflation scale `η > 1`.  The large-time paired Mellin state
splits into two disjoint scale channels:

* the finite Hat collar `(1, η]`;
* the strict inflation tail `(η, ∞)`.

Both channels are obtained by measurable indicator restriction inside the
same native Euclidean-phase `L²` space.  They reconstruct the original
state, are exactly orthogonal, satisfy a Pythagorean energy identity, and the
tail channel is contractive.  These are measure-theoretic Hilbert facts and
use no zero-location, selection, or Riemann-hypothesis premise.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinScaleCollar

open scoped Classical Topology QuadraticAlgebra
open MeasureTheory Set
open NativeRenormalizedEulerThetaBridge
open NativeSplitMellinContinuation
open NativePhaseHolomorphy
open NativeXiHolomorphy
open NativeXiMellinL2Reservoir
open NativeCriticalStripDependency

noncomputable section

/-! ## The two one-scale regions -/

/-- The finite scale collar between the self-dual scale and one inflation. -/
def mellinScaleCollar (η : ℝ) : Set ℝ :=
  Ioc 1 η

/-- The strict tail beyond one inflation. -/
def mellinScaleTail (η : ℝ) : Set ℝ :=
  Ioi η

theorem measurableSet_mellinScaleCollar (η : ℝ) :
    MeasurableSet (mellinScaleCollar η) :=
  measurableSet_Ioc

theorem measurableSet_mellinScaleTail (η : ℝ) :
    MeasurableSet (mellinScaleTail η) :=
  measurableSet_Ioi

theorem disjoint_mellinScaleCollar_tail (η : ℝ) :
    Disjoint (mellinScaleCollar η) (mellinScaleTail η) := by
  rw [Set.disjoint_left]
  intro scale hcollar htail
  exact (not_lt_of_ge hcollar.2) htail

theorem mellinScaleCollar_union_tail
    {η : ℝ}
    (hη : 1 < η) :
    mellinScaleCollar η ∪ mellinScaleTail η =
      Ioi 1 := by
  ext scale
  simp only [mellinScaleCollar, mellinScaleTail,
    mem_union, mem_Ioc, mem_Ioi]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact lt_trans hη h
  · intro h
    by_cases hscale : scale ≤ η
    · exact Or.inl ⟨h, hscale⟩
    · exact Or.inr (lt_of_not_ge hscale)

/-! ## Indicator densities and `L²` states -/

/-- Paired Mellin density retained only on the finite one-scale collar. -/
def pairedMellinCollarDensity
    (η σ τ : ℝ) :
    ℝ → EuclideanPhase :=
  (mellinScaleCollar η).indicator
    (euclideanPairedLargeTimeDensity
      (euclideanMk σ τ))

/-- Paired Mellin density retained only beyond the inflation scale. -/
def pairedMellinTailDensity
    (η σ τ : ℝ) :
    ℝ → EuclideanPhase :=
  (mellinScaleTail η).indicator
    (euclideanPairedLargeTimeDensity
      (euclideanMk σ τ))

theorem pairedMellinCollarDensity_memLp_two
    (η σ τ : ℝ) :
    MemLp
      (pairedMellinCollarDensity η σ τ)
      2
      (volume.restrict (Ioi 1)) := by
  exact
    (euclideanPairedLargeTimeDensity_memLp_two σ τ).indicator
      (measurableSet_mellinScaleCollar η)

theorem pairedMellinTailDensity_memLp_two
    (η σ τ : ℝ) :
    MemLp
      (pairedMellinTailDensity η σ τ)
      2
      (volume.restrict (Ioi 1)) := by
  exact
    (euclideanPairedLargeTimeDensity_memLp_two σ τ).indicator
      (measurableSet_mellinScaleTail η)

/-- The finite-collar channel as an actual native `L²` state. -/
def pairedMellinCollarState
    (η σ τ : ℝ) :
    Lp EuclideanPhase 2
      ((volume : Measure ℝ).restrict (Ioi 1)) :=
  (pairedMellinCollarDensity_memLp_two η σ τ).toLp
    (pairedMellinCollarDensity η σ τ)

/-- The strict-tail channel as an actual native `L²` state. -/
def pairedMellinTailState
    (η σ τ : ℝ) :
    Lp EuclideanPhase 2
      ((volume : Measure ℝ).restrict (Ioi 1)) :=
  (pairedMellinTailDensity_memLp_two η σ τ).toLp
    (pairedMellinTailDensity η σ τ)

theorem pairedMellinCollarState_ae
    (η σ τ : ℝ) :
    pairedMellinCollarState η σ τ =ᵐ[
        (volume : Measure ℝ).restrict (Ioi 1)]
      pairedMellinCollarDensity η σ τ :=
  (pairedMellinCollarDensity_memLp_two η σ τ).coeFn_toLp

theorem pairedMellinTailState_ae
    (η σ τ : ℝ) :
    pairedMellinTailState η σ τ =ᵐ[
        (volume : Measure ℝ).restrict (Ioi 1)]
      pairedMellinTailDensity η σ τ :=
  (pairedMellinTailDensity_memLp_two η σ τ).coeFn_toLp

/-! ## Reconstruction and orthogonality -/

/-- The collar and tail reconstruct the full paired Mellin state exactly. -/
theorem pairedMellinCollar_add_tail
    {η : ℝ}
    (_hη : 1 < η)
    (σ τ : ℝ) :
    pairedMellinCollarState η σ τ +
        pairedMellinTailState η σ τ =
      pairedMellinL2State σ τ := by
  apply Lp.ext
  filter_upwards
    [pairedMellinCollarState_ae η σ τ,
      pairedMellinTailState_ae η σ τ,
      (euclideanPairedLargeTimeDensity_memLp_two σ τ).coeFn_toLp,
      Lp.coeFn_add
        (pairedMellinCollarState η σ τ)
        (pairedMellinTailState η σ τ),
      ae_restrict_mem measurableSet_Ioi]
    with scale hcollar htail hfull hadd hscale
  rw [hadd]
  change
    pairedMellinCollarState η σ τ scale +
        pairedMellinTailState η σ τ scale =
      pairedMellinL2State σ τ scale
  rw [hcollar, htail]
  unfold pairedMellinCollarDensity pairedMellinTailDensity
    pairedMellinL2State
  rw [hfull]
  by_cases hle : scale ≤ η
  · rw [Set.indicator_of_mem, Set.indicator_of_notMem]
    · exact add_zero _
    · exact not_lt_of_ge hle
    · exact ⟨hscale, hle⟩
  · rw [Set.indicator_of_notMem, Set.indicator_of_mem]
    · exact zero_add _
    · exact lt_of_not_ge hle
    · intro hmem
      exact hle hmem.2

/-- The collar and tail channels are exactly orthogonal in the native `L²`
inner product. -/
theorem pairedMellinCollar_orthogonal_tail
    (η σ τ : ℝ) :
    inner ℝ
        (pairedMellinCollarState η σ τ)
        (pairedMellinTailState η σ τ) =
      0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards
    [pairedMellinCollarState_ae η σ τ,
      pairedMellinTailState_ae η σ τ]
    with scale hcollar htail
  rw [hcollar, htail]
  unfold pairedMellinCollarDensity pairedMellinTailDensity
  by_cases hcollarMem : scale ∈ mellinScaleCollar η
  · rw [Set.indicator_of_mem hcollarMem,
      Set.indicator_of_notMem]
    · simp
    · exact
        Set.disjoint_left.mp
          (disjoint_mellinScaleCollar_tail η)
          hcollarMem
  · rw [Set.indicator_of_notMem hcollarMem]
    simp

/-! ## Exact energy ledger and contractivity -/

/-- Exact squared-norm Pythagorean decomposition at one inflation scale. -/
theorem norm_pairedMellinL2State_sq_eq_collar_add_tail
    {η : ℝ}
    (hη : 1 < η)
    (σ τ : ℝ) :
    ‖pairedMellinL2State σ τ‖ ^ 2 =
      ‖pairedMellinCollarState η σ τ‖ ^ 2 +
        ‖pairedMellinTailState η σ τ‖ ^ 2 := by
  rw [← pairedMellinCollar_add_tail hη σ τ]
  simpa only [pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (pairedMellinCollarState η σ τ)
      (pairedMellinTailState η σ τ)
      (pairedMellinCollar_orthogonal_tail η σ τ)

/-- Projection to the post-inflation tail cannot increase the Hilbert norm. -/
theorem norm_pairedMellinTailState_le
    {η : ℝ}
    (hη : 1 < η)
    (σ τ : ℝ) :
    ‖pairedMellinTailState η σ τ‖ ≤
      ‖pairedMellinL2State σ τ‖ := by
  have hsquares :
      ‖pairedMellinTailState η σ τ‖ ^ 2 ≤
        ‖pairedMellinL2State σ τ‖ ^ 2 := by
    rw [norm_pairedMellinL2State_sq_eq_collar_add_tail hη σ τ]
    exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg (pairedMellinTailState η σ τ),
    norm_nonneg (pairedMellinL2State σ τ)]

/-- The tail norm is contractive exactly when the discarded collar carries
the nonnegative complementary energy in the Pythagorean ledger. -/
theorem tail_contractivity_energy_criterion
    {η : ℝ}
    (hη : 1 < η)
    (σ τ : ℝ) :
    ‖pairedMellinTailState η σ τ‖ ≤
        ‖pairedMellinL2State σ τ‖ ↔
      0 ≤ ‖pairedMellinCollarState η σ τ‖ ^ 2 := by
  constructor
  · intro _
    exact sq_nonneg _
  · intro _
    exact norm_pairedMellinTailState_le hη σ τ

/-! ## Parameter-weighted tail transfer -/

/--
The post-inflation tail weighted by the native critical-strip hierarchy
multiplier.  This is a concrete one-scale transfer on the already
constructed Mellin state; it does not assert that Xi zeros select it.
-/
def parameterWeightedMellinTailState
    (point : SpectralPoint)
    (η σ τ : ℝ) :
    Lp EuclideanPhase 2
      ((volume : Measure ℝ).restrict (Ioi 1)) :=
  hierarchyMultiplier point •
    pairedMellinTailState η σ τ

/-- Exact norm law for the parameter-weighted tail channel. -/
theorem norm_parameterWeightedMellinTailState
    (point : SpectralPoint)
    (η σ τ : ℝ) :
    ‖parameterWeightedMellinTailState
        point η σ τ‖ =
      hierarchyMultiplier point *
        ‖pairedMellinTailState η σ τ‖ := by
  rw [parameterWeightedMellinTailState, norm_smul,
    Real.norm_eq_abs,
    abs_of_pos (hierarchyMultiplier_pos point)]

/-- Exact quadratic energy law for the parameter-weighted tail channel. -/
theorem norm_parameterWeightedMellinTailState_sq
    (point : SpectralPoint)
    (η σ τ : ℝ) :
    ‖parameterWeightedMellinTailState
        point η σ τ‖ ^ 2 =
      hierarchyMultiplier point ^ 2 *
        ‖pairedMellinTailState η σ τ‖ ^ 2 := by
  rw [norm_parameterWeightedMellinTailState]
  ring

/--
Exact one-scale energy criterion.  The weighted tail fits inside the original
reservoir precisely when its weighted energy fits inside the sum of the
discarded collar energy and the unweighted tail energy.
-/
theorem parameterWeighted_tail_contractivity_iff_energy
    {η : ℝ}
    (hη : 1 < η)
    (point : SpectralPoint)
    (σ τ : ℝ) :
    ‖parameterWeightedMellinTailState
        point η σ τ‖ ≤
        ‖pairedMellinL2State σ τ‖ ↔
      hierarchyMultiplier point ^ 2 *
          ‖pairedMellinTailState η σ τ‖ ^ 2 ≤
        ‖pairedMellinCollarState η σ τ‖ ^ 2 +
          ‖pairedMellinTailState η σ τ‖ ^ 2 := by
  rw [←
    norm_pairedMellinL2State_sq_eq_collar_add_tail
      hη σ τ,
    ← norm_parameterWeightedMellinTailState_sq]
  constructor
  · intro h
    nlinarith [
      norm_nonneg
        (parameterWeightedMellinTailState
          point η σ τ),
      norm_nonneg (pairedMellinL2State σ τ)]
  · intro h
    nlinarith [
      norm_nonneg
        (parameterWeightedMellinTailState
          point η σ τ),
      norm_nonneg (pairedMellinL2State σ τ)]

end

end NativeXiMellinScaleCollar
end AnalyticEEP
end HatHull
end EEPRH
