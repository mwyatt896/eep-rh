import EEPRH.AnalyticEEP.NativeEEPGradedConditionalFold2Cell
import EEPRH.AnalyticEEP.NativeHilbertFoldObstruction

/-!
# The exact completion boundary for density-normalized conditional Fold

The finite source-addressed 2-cell is an exact algebraic construction.  This
file asks the next, analytically distinct question: does its pointwise Fold
extend as a uniformly bounded multiplication on the probability `L²`
completion of the full Hat hierarchy?

The answer for unrestricted `L²` is no.  A unit-energy density spike on the
stationary `H` branch has support mass `p^n`, where `0 < p < 1`.  Squaring the
spike keeps the finite Fold law exact but changes its energy from `1` to
`p⁻ⁿ`, which is unbounded.  This is the standard `L² · L² ⊆ L¹`, rather than
`L²`, boundary, here proved on the authenticated Hat substitution itself.

Nothing in this argument invalidates the finite 2-cell or its covariance
memory.  It proves that the arbitrary-depth carrier must either:

* retain a bounded-function/Sobolev algebra domain;
* treat Fold as a closable unbounded relation; or
* use a different Banach-algebra completion.

No Xi zero, critical-line statement, RH assertion, or desired defect occurs
in the proof.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPConditionalFoldCompletionBoundary

open MetaTile
open NativeEulerCAPOccurrencePorts
open NativeHilbertFoldObstruction

noncomputable section

/-- Probability of the authenticated stationary `H` child used below. -/
def stationaryBranchProbability : ℝ :=
  slotProbability H hSlotZero

/-- Probability mass of the corresponding depth-`n` cylinder. -/
def stationaryAtomMass (n : ℕ) : ℝ :=
  stationaryBranchProbability ^ n

/-- Squared amplitude of the probability-normalized spike. -/
def stationarySpikeSqAmplitude (n : ℕ) : ℝ :=
  (stationaryAtomMass n)⁻¹

/-- Probability `L²` energy of the normalized spike. -/
def stationarySpikeEnergy (n : ℕ) : ℝ :=
  stationaryAtomMass n * stationarySpikeSqAmplitude n

/-- Probability `L²` energy after pointwise self-Fold. -/
def stationarySelfFoldEnergy (n : ℕ) : ℝ :=
  stationaryAtomMass n * (stationarySpikeSqAmplitude n) ^ 2

theorem stationaryBranchProbability_pos :
    0 < stationaryBranchProbability := by
  exact slotProbability_pos H hSlotZero

theorem stationaryBranchProbability_lt_one :
    stationaryBranchProbability < 1 := by
  exact hSlotZero_probability_lt_one

theorem stationaryAtomMass_pos (n : ℕ) :
    0 < stationaryAtomMass n := by
  exact pow_pos stationaryBranchProbability_pos n

theorem stationaryAtomMass_ne_zero (n : ℕ) :
    stationaryAtomMass n ≠ 0 :=
  ne_of_gt (stationaryAtomMass_pos n)

/-- Each spike is normalized to unit probability `L²` energy. -/
@[simp]
theorem stationarySpikeEnergy_eq_one (n : ℕ) :
    stationarySpikeEnergy n = 1 := by
  unfold stationarySpikeEnergy stationarySpikeSqAmplitude
  exact mul_inv_cancel₀ (stationaryAtomMass_ne_zero n)

/-- Self-Fold of that unit-energy spike has inverse-cylinder-mass energy. -/
theorem stationarySelfFoldEnergy_eq_inverse_mass (n : ℕ) :
    stationarySelfFoldEnergy n = (stationaryAtomMass n)⁻¹ := by
  unfold stationarySelfFoldEnergy stationarySpikeSqAmplitude
  calc
    stationaryAtomMass n * (stationaryAtomMass n)⁻¹ ^ 2 =
        (stationaryAtomMass n * (stationaryAtomMass n)⁻¹) *
          (stationaryAtomMass n)⁻¹ := by ring
    _ = (stationaryAtomMass n)⁻¹ := by
      rw [mul_inv_cancel₀ (stationaryAtomMass_ne_zero n), one_mul]

/-- Closed form for the self-Fold energy along the stationary branch. -/
theorem stationarySelfFoldEnergy_eq_reciprocal_pow (n : ℕ) :
    stationarySelfFoldEnergy n =
      stationaryBranchProbability⁻¹ ^ n := by
  rw [stationarySelfFoldEnergy_eq_inverse_mass]
  simp [stationaryAtomMass]

/-- The energy amplification base is strictly larger than one. -/
theorem one_lt_stationaryBranchProbability_inv :
    1 < stationaryBranchProbability⁻¹ := by
  exact
    (one_lt_inv₀ stationaryBranchProbability_pos).2
      stationaryBranchProbability_lt_one

/-- The self-Fold energy is unbounded through authenticated refinement. -/
theorem stationarySelfFoldEnergy_unbounded (bound : ℝ) :
    ∃ n : ℕ, bound < stationarySelfFoldEnergy n := by
  obtain ⟨n, hn⟩ :=
    pow_unbounded_of_one_lt bound
      one_lt_stationaryBranchProbability_inv
  exact ⟨n, by simpa [stationarySelfFoldEnergy_eq_reciprocal_pow] using hn⟩

/-- A uniform energy bound for all stationary normalized spikes. -/
def HasUniformStationarySelfFoldEnergyBound : Prop :=
  ∃ bound : ℝ, ∀ n : ℕ, stationarySelfFoldEnergy n ≤ bound

/-- There is no uniform `L²` energy bound for pointwise Fold on the full
probability hierarchy. -/
theorem no_uniformStationarySelfFoldEnergyBound :
    ¬ HasUniformStationarySelfFoldEnergyBound := by
  rintro ⟨bound, hbound⟩
  obtain ⟨n, hn⟩ := stationarySelfFoldEnergy_unbounded bound
  exact (not_lt_of_ge (hbound n)) hn

/-- Packaged analytic boundary established by the stationary Hat branch. -/
structure ConditionalFoldCompletionBoundary : Prop where
  finiteTwoCellFlat :
    ∀ cutoff : ℕ, ∀ s : ℂ, ∀ parent : MetaTile,
      NativeEEPGradedConditionalFold2Cell.foldPACurvature
          cutoff s parent = 0 ∧
        NativeEEPGradedConditionalFold2Cell.foldOCCurvature
          cutoff s parent = 0
  noUnrestrictedL2Bound :
    ¬ HasUniformStationarySelfFoldEnergyBound

/-- The finite algebraic 2-cell succeeds while unrestricted probability
`L²` completion fails to make its pointwise Fold uniformly bounded. -/
theorem nativeConditionalFoldCompletionBoundary :
    ConditionalFoldCompletionBoundary := by
  refine ⟨?_, no_uniformStationarySelfFoldEnergyBound⟩
  intro cutoff s parent
  exact
    NativeEEPGradedConditionalFold2Cell.nativeGradedConditionalFold2Cell_flat
      cutoff s parent

end

end NativeEEPConditionalFoldCompletionBoundary
end AnalyticEEP
end HatHull
end EEPRH
