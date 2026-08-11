import EEPRH.AnalyticEEP.NativeHatFrequencyTheta
import EEPRH.AnalyticEEP.NativeEulerCAPTileFirstLedger

/-!
# Theta-normalized global CAP energy

Raw Hat/CAP inflation is hyperbolic in every fixed positive metric: the
expanding reciprocal coordinate is multiplied by `etaReal`, while the
contracting coordinate is multiplied by `etaConjReal`.  The correct
lossless object is consequently a *moving* Hilbert metric.  Its two weights
transform contragrediently:

`(w₊, w₋) ↦ (w₊ etaConjReal², w₋ etaReal²)`.

This module combines that moving CAP metric with the already-proved global
Hat-frequency theta reindexing law.  It proves, without a zero, critical-line,
or RH premise:

1. positivity and nondegeneracy of the weighted CAP energy;
2. exact one-step balance of expansion and contraction;
3. invariance of the completed Hat-frequency theta factor;
4. a globally normalized theta/CAP energy invariant at every hierarchy depth;
5. the corresponding finite-window telescoping identity.

The construction is the maximal unconditional scale normalization supplied by
the primitive Hat-frequency and CAP substitution rules.  The final section
keeps the distinct centered-Euler intertwining boundary explicit: identifying
the parameter-weighted Mellin transfer with this fixed geometric normalized
flow is not part of the primitive reindexing theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeThetaNormalizedGlobalCAPEnergy

open scoped BigOperators RealInnerProductSpace
open NativeEulerCAPClosingRoute
open NativeEulerCAPTileFirstLedger
open NativeHatFrequencyModule
open NativeHatFrequencyTheta

noncomputable section

/-! ## Positive CAP energy at one moving metric fibre -/

/-- Positive energy of the reciprocal CAP channels with independent weights. -/
def weightedReciprocalCAPEnergy
    (expandingWeight contractingWeight : ℝ)
    (current : CAPReciprocalCurrent) : ℝ :=
  expandingWeight * ‖expandingCAPComponent current‖ ^ 2 +
    contractingWeight * ‖contractingCAPComponent current‖ ^ 2

/-- Nonnegative weights give nonnegative CAP energy. -/
theorem weightedReciprocalCAPEnergy_nonnegative
    {expandingWeight contractingWeight : ℝ}
    (hexpanding : 0 ≤ expandingWeight)
    (hcontracting : 0 ≤ contractingWeight)
    (current : CAPReciprocalCurrent) :
    0 ≤ weightedReciprocalCAPEnergy
      expandingWeight contractingWeight current := by
  unfold weightedReciprocalCAPEnergy
  positivity

/-- Strictly positive weights make the reciprocal CAP energy nondegenerate. -/
theorem weightedReciprocalCAPEnergy_eq_zero_iff
    {expandingWeight contractingWeight : ℝ}
    (hexpanding : 0 < expandingWeight)
    (hcontracting : 0 < contractingWeight)
    (current : CAPReciprocalCurrent) :
    weightedReciprocalCAPEnergy
        expandingWeight contractingWeight current = 0 ↔
      current = 0 := by
  constructor
  · intro henergy
    have hexpNormSq :
        ‖expandingCAPComponent current‖ ^ 2 = 0 := by
      have hcontractingTerm :
          0 ≤ contractingWeight *
            ‖contractingCAPComponent current‖ ^ 2 := by
        positivity
      have hexpandingTerm :
          0 ≤ expandingWeight *
            ‖expandingCAPComponent current‖ ^ 2 := by
        positivity
      unfold weightedReciprocalCAPEnergy at henergy
      nlinarith
    have hconNormSq :
        ‖contractingCAPComponent current‖ ^ 2 = 0 := by
      have hcontractingTerm :
          0 ≤ contractingWeight *
            ‖contractingCAPComponent current‖ ^ 2 := by
        positivity
      have hexpandingTerm :
          0 ≤ expandingWeight *
            ‖expandingCAPComponent current‖ ^ 2 := by
        positivity
      unfold weightedReciprocalCAPEnergy at henergy
      nlinarith
    have hexpZero : expandingCAPComponent current = 0 := by
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg (expandingCAPComponent current)]
    have hconZero : contractingCAPComponent current = 0 := by
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg (contractingCAPComponent current)]
    funext channel
    fin_cases channel
    · exact hexpZero
    · exact hconZero
  · rintro rfl
    simp [weightedReciprocalCAPEnergy,
      expandingCAPComponent, contractingCAPComponent]

/-! ## Contragredient weight transport -/

/-- Weight update inverse to one CAP inflation step. -/
def inverseInflatedCAPWeights
    (weights : ℝ × ℝ) : ℝ × ℝ :=
  (weights.1 * etaConjReal ^ 2,
    weights.2 * etaReal ^ 2)

theorem inverseInflatedCAPWeights_pos
    {weights : ℝ × ℝ}
    (hexpanding : 0 < weights.1)
    (hcontracting : 0 < weights.2) :
    0 < (inverseInflatedCAPWeights weights).1 ∧
      0 < (inverseInflatedCAPWeights weights).2 := by
  constructor
  · exact mul_pos hexpanding (sq_pos_of_pos etaConjReal_pos)
  · exact mul_pos hcontracting (sq_pos_of_pos etaReal_pos)

/-- Reciprocity squared in the order used by the moving metric. -/
theorem etaConj_sq_mul_eta_sq :
    etaConjReal ^ 2 * etaReal ^ 2 = 1 := by
  calc
    etaConjReal ^ 2 * etaReal ^ 2 =
        (etaConjReal * etaReal) ^ 2 := by ring
    _ = 1 := by
      rw [mul_comm, etaReal_mul_etaConjReal]
      norm_num

/-- The reverse squared reciprocity identity. -/
theorem eta_sq_mul_etaConj_sq :
    etaReal ^ 2 * etaConjReal ^ 2 = 1 := by
  rw [mul_comm]
  exact etaConj_sq_mul_eta_sq

/--
One CAP inflation step is an isometry between the two adjacent moving metric
fibres.  Expansion of the current is exactly cancelled by contraction of its
metric weight, and conversely.
-/
theorem weightedEnergy_inverseWeights_substitution
    (weights : ℝ × ℝ)
    (current : CAPReciprocalCurrent) :
    weightedReciprocalCAPEnergy
        (inverseInflatedCAPWeights weights).1
        (inverseInflatedCAPWeights weights).2
        (reciprocalCAPSubstitution current) =
      weightedReciprocalCAPEnergy
        weights.1 weights.2 current := by
  simp only [weightedReciprocalCAPEnergy,
    inverseInflatedCAPWeights,
    expandingCAPComponent_substitution,
    contractingCAPComponent_substitution,
    norm_smul, Real.norm_eq_abs,
    abs_of_pos etaReal_pos,
    abs_of_pos etaConjReal_pos]
  rw [show
      weights.1 * etaConjReal ^ 2 *
          (etaReal * ‖expandingCAPComponent current‖) ^ 2 =
        weights.1 * ‖expandingCAPComponent current‖ ^ 2 by
    rw [mul_pow]
    calc
      weights.1 * etaConjReal ^ 2 *
          (etaReal ^ 2 *
            ‖expandingCAPComponent current‖ ^ 2) =
        weights.1 *
          (etaConjReal ^ 2 * etaReal ^ 2) *
            ‖expandingCAPComponent current‖ ^ 2 := by ring
      _ = weights.1 *
          ‖expandingCAPComponent current‖ ^ 2 := by
        rw [etaConj_sq_mul_eta_sq]
        ring]
  rw [show
      weights.2 * etaReal ^ 2 *
          (etaConjReal * ‖contractingCAPComponent current‖) ^ 2 =
        weights.2 * ‖contractingCAPComponent current‖ ^ 2 by
    rw [mul_pow]
    calc
      weights.2 * etaReal ^ 2 *
          (etaConjReal ^ 2 *
            ‖contractingCAPComponent current‖ ^ 2) =
        weights.2 *
          (etaReal ^ 2 * etaConjReal ^ 2) *
            ‖contractingCAPComponent current‖ ^ 2 := by ring
      _ = weights.2 *
          ‖contractingCAPComponent current‖ ^ 2 := by
        rw [eta_sq_mul_etaConj_sq]
        ring]

/-! ## The global Hat-frequency theta factor -/

/-- The completed native Hat-frequency theta is strictly positive. -/
theorem hatFrequencyTheta_pos
    {time expandingWeight contractingWeight : ℝ}
    (htime : 0 < time)
    (hexpanding : 0 < expandingWeight)
    (hcontracting : 0 < contractingWeight) :
    0 < hatFrequencyTheta
      time expandingWeight contractingWeight := by
  unfold hatFrequencyTheta
  exact
    (summable_hatFrequencyGaussian
      htime hexpanding hcontracting).tsum_pos
      (fun frequency =>
        hatFrequencyGaussian_nonneg
          time expandingWeight contractingWeight frequency)
      (0, 0)
      (hatFrequencyGaussian_pos
        time expandingWeight contractingWeight (0, 0))

/--
The completed theta sum is unchanged by the inverse CAP metric update.  This
is the global reindexing counterpart of the local moving-metric identity.
-/
theorem hatFrequencyTheta_inverseInflatedWeights
    (time : ℝ)
    (weights : ℝ × ℝ) :
    hatFrequencyTheta time
        (inverseInflatedCAPWeights weights).1
        (inverseInflatedCAPWeights weights).2 =
      hatFrequencyTheta time weights.1 weights.2 := by
  have hinflate :=
    hatFrequencyTheta_inflate
      time
      (inverseInflatedCAPWeights weights).1
      (inverseInflatedCAPWeights weights).2
  rw [show
      (inverseInflatedCAPWeights weights).1 * etaReal ^ 2 =
        weights.1 by
    simp only [inverseInflatedCAPWeights]
    calc
      weights.1 * etaConjReal ^ 2 * etaReal ^ 2 =
          weights.1 *
            (etaConjReal ^ 2 * etaReal ^ 2) := by ring
      _ = weights.1 := by rw [etaConj_sq_mul_eta_sq, mul_one]] at hinflate
  rw [show
      (inverseInflatedCAPWeights weights).2 * etaConjReal ^ 2 =
        weights.2 by
    simp only [inverseInflatedCAPWeights]
    calc
      weights.2 * etaReal ^ 2 * etaConjReal ^ 2 =
          weights.2 *
            (etaReal ^ 2 * etaConjReal ^ 2) := by ring
      _ = weights.2 := by rw [eta_sq_mul_etaConj_sq, mul_one]] at hinflate
  exact hinflate

/--
The globally closed theta/CAP energy: the completed frequency sum multiplies
the positive energy of the two reciprocal CAP channels.
-/
def thetaNormalizedGlobalCAPEnergy
    (time : ℝ)
    (weights : ℝ × ℝ)
    (current : CAPReciprocalCurrent) : ℝ :=
  hatFrequencyTheta time weights.1 weights.2 *
    weightedReciprocalCAPEnergy weights.1 weights.2 current

/-- The global theta/CAP energy is nonnegative. -/
theorem thetaNormalizedGlobalCAPEnergy_nonnegative
    {time : ℝ}
    {weights : ℝ × ℝ}
    (hexpanding : 0 ≤ weights.1)
    (hcontracting : 0 ≤ weights.2)
    (current : CAPReciprocalCurrent) :
    0 ≤ thetaNormalizedGlobalCAPEnergy time weights current := by
  unfold thetaNormalizedGlobalCAPEnergy
  apply mul_nonneg
  · exact tsum_nonneg fun frequency =>
      hatFrequencyGaussian_nonneg
        time weights.1 weights.2 frequency
  · exact weightedReciprocalCAPEnergy_nonnegative
      hexpanding hcontracting current

/-- With positive theta parameters, the global energy is nondegenerate. -/
theorem thetaNormalizedGlobalCAPEnergy_eq_zero_iff
    {time : ℝ}
    {weights : ℝ × ℝ}
    (htime : 0 < time)
    (hexpanding : 0 < weights.1)
    (hcontracting : 0 < weights.2)
    (current : CAPReciprocalCurrent) :
    thetaNormalizedGlobalCAPEnergy time weights current = 0 ↔
      current = 0 := by
  unfold thetaNormalizedGlobalCAPEnergy
  rw [mul_eq_zero]
  have htheta :
      hatFrequencyTheta time weights.1 weights.2 ≠ 0 :=
    ne_of_gt
      (hatFrequencyTheta_pos
        htime hexpanding hcontracting)
  simp only [htheta, false_or]
  exact weightedReciprocalCAPEnergy_eq_zero_iff
    hexpanding hcontracting current

/-! ## The positive theta/CAP inner product -/

/-- Polarization of the globally theta-normalized CAP energy. -/
def thetaNormalizedGlobalCAPInner
    (time : ℝ)
    (weights : ℝ × ℝ)
    (left right : CAPReciprocalCurrent) : ℝ :=
  hatFrequencyTheta time weights.1 weights.2 *
    (weights.1 *
        inner ℝ
          (expandingCAPComponent left)
          (expandingCAPComponent right) +
      weights.2 *
        inner ℝ
          (contractingCAPComponent left)
          (contractingCAPComponent right))

/-- The diagonal of the theta/CAP pairing is the global energy. -/
theorem thetaNormalizedGlobalCAPInner_self
    (time : ℝ)
    (weights : ℝ × ℝ)
    (current : CAPReciprocalCurrent) :
    thetaNormalizedGlobalCAPInner time weights current current =
      thetaNormalizedGlobalCAPEnergy time weights current := by
  unfold thetaNormalizedGlobalCAPInner
    thetaNormalizedGlobalCAPEnergy weightedReciprocalCAPEnergy
  rw [real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- The theta/CAP pairing is symmetric. -/
theorem thetaNormalizedGlobalCAPInner_comm
    (time : ℝ)
    (weights : ℝ × ℝ)
    (left right : CAPReciprocalCurrent) :
    thetaNormalizedGlobalCAPInner time weights left right =
      thetaNormalizedGlobalCAPInner time weights right left := by
  unfold thetaNormalizedGlobalCAPInner
  rw [real_inner_comm
      (expandingCAPComponent left)
      (expandingCAPComponent right),
    real_inner_comm
      (contractingCAPComponent left)
      (contractingCAPComponent right)]

/-- The theta/CAP pairing is additive in its first argument. -/
theorem thetaNormalizedGlobalCAPInner_add_left
    (time : ℝ)
    (weights : ℝ × ℝ)
    (left middle right : CAPReciprocalCurrent) :
    thetaNormalizedGlobalCAPInner time weights (left + middle) right =
      thetaNormalizedGlobalCAPInner time weights left right +
        thetaNormalizedGlobalCAPInner time weights middle right := by
  unfold thetaNormalizedGlobalCAPInner
    expandingCAPComponent contractingCAPComponent
  simp only [Pi.add_apply, inner_add_left]
  ring

/-- The theta/CAP pairing is real-linear in its first argument. -/
theorem thetaNormalizedGlobalCAPInner_smul_left
    (time : ℝ)
    (weights : ℝ × ℝ)
    (scalar : ℝ)
    (left right : CAPReciprocalCurrent) :
    thetaNormalizedGlobalCAPInner time weights (scalar • left) right =
      scalar * thetaNormalizedGlobalCAPInner time weights left right := by
  unfold thetaNormalizedGlobalCAPInner
    expandingCAPComponent contractingCAPComponent
  simp only [Pi.smul_apply, real_inner_smul_left]
  ring

/-- Positive definiteness of the theta/CAP pairing. -/
theorem thetaNormalizedGlobalCAPInner_self_nonnegative
    {time : ℝ}
    {weights : ℝ × ℝ}
    (hexpanding : 0 ≤ weights.1)
    (hcontracting : 0 ≤ weights.2)
    (current : CAPReciprocalCurrent) :
    0 ≤ thetaNormalizedGlobalCAPInner
      time weights current current := by
  rw [thetaNormalizedGlobalCAPInner_self]
  exact thetaNormalizedGlobalCAPEnergy_nonnegative
    hexpanding hcontracting current

/-- Strictly positive fibres make the theta/CAP pairing nondegenerate. -/
theorem thetaNormalizedGlobalCAPInner_self_eq_zero_iff
    {time : ℝ}
    {weights : ℝ × ℝ}
    (htime : 0 < time)
    (hexpanding : 0 < weights.1)
    (hcontracting : 0 < weights.2)
    (current : CAPReciprocalCurrent) :
    thetaNormalizedGlobalCAPInner time weights current current = 0 ↔
      current = 0 := by
  rw [thetaNormalizedGlobalCAPInner_self]
  exact thetaNormalizedGlobalCAPEnergy_eq_zero_iff
    htime hexpanding hcontracting current

/--
Exact global one-step balance.  Neither raw inflation nor the fixed metric is
unitary; their contragredient combination is lossless after the full theta
sum is included.
-/
theorem thetaNormalizedGlobalCAPEnergy_step
    (time : ℝ)
    (weights : ℝ × ℝ)
    (current : CAPReciprocalCurrent) :
    thetaNormalizedGlobalCAPEnergy
        time
        (inverseInflatedCAPWeights weights)
        (reciprocalCAPSubstitution current) =
      thetaNormalizedGlobalCAPEnergy
        time weights current := by
  unfold thetaNormalizedGlobalCAPEnergy
  rw [hatFrequencyTheta_inverseInflatedWeights,
    weightedEnergy_inverseWeights_substitution]

/-! ## All hierarchy depths and finite telescoping -/

/-- CAP current after `depth` legal reciprocal substitutions. -/
def reciprocalCAPTrajectory
    (current : CAPReciprocalCurrent) :
    ℕ → CAPReciprocalCurrent
  | 0 => current
  | depth + 1 =>
      reciprocalCAPSubstitution
        (reciprocalCAPTrajectory current depth)

/-- Moving positive weights at every hierarchy depth. -/
def inverseWeightTrajectory
    (weights : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => weights
  | depth + 1 =>
      inverseInflatedCAPWeights
        (inverseWeightTrajectory weights depth)

/-- Strict positivity of the moving metric is preserved at every depth. -/
theorem inverseWeightTrajectory_pos
    {weights : ℝ × ℝ}
    (hexpanding : 0 < weights.1)
    (hcontracting : 0 < weights.2) :
    ∀ depth : ℕ,
      0 < (inverseWeightTrajectory weights depth).1 ∧
        0 < (inverseWeightTrajectory weights depth).2 := by
  intro depth
  induction depth with
  | zero => exact ⟨hexpanding, hcontracting⟩
  | succ depth ih =>
      simpa [inverseWeightTrajectory] using
        inverseInflatedCAPWeights_pos ih.1 ih.2

/-- The globally normalized energy is identical at every finite depth. -/
theorem thetaNormalizedGlobalCAPEnergy_trajectory
    (time : ℝ)
    (weights : ℝ × ℝ)
    (current : CAPReciprocalCurrent) :
    ∀ depth : ℕ,
      thetaNormalizedGlobalCAPEnergy
          time
          (inverseWeightTrajectory weights depth)
          (reciprocalCAPTrajectory current depth) =
        thetaNormalizedGlobalCAPEnergy
          time weights current := by
  intro depth
  induction depth with
  | zero => rfl
  | succ depth ih =>
      rw [inverseWeightTrajectory,
        reciprocalCAPTrajectory,
        thetaNormalizedGlobalCAPEnergy_step,
        ih]

/-! ## The globally closed inverse-limit hierarchy -/

/--
A completed theta-normalized CAP current is a full hierarchy, not merely one
finite patch.  Both the CAP current and its metric fibre are forced at every
successor by the primitive substitution and contragredient weight rules.
-/
structure CompletedThetaNormalizedCAPCurrent where
  time : ℝ
  weights : ℕ → ℝ × ℝ
  current : ℕ → CAPReciprocalCurrent
  time_pos : 0 < time
  initial_expanding_weight_pos : 0 < (weights 0).1
  initial_contracting_weight_pos : 0 < (weights 0).2
  weights_coherent :
    ∀ depth,
      weights (depth + 1) =
        inverseInflatedCAPWeights (weights depth)
  current_coherent :
    ∀ depth,
      current (depth + 1) =
        reciprocalCAPSubstitution (current depth)

/-- Every positive finite seed has a canonical globally closed completion. -/
def CompletedThetaNormalizedCAPCurrent.ofSeed
    (time : ℝ)
    (weights : ℝ × ℝ)
    (current : CAPReciprocalCurrent)
    (htime : 0 < time)
    (hexpanding : 0 < weights.1)
    (hcontracting : 0 < weights.2) :
    CompletedThetaNormalizedCAPCurrent where
  time := time
  weights := inverseWeightTrajectory weights
  current := reciprocalCAPTrajectory current
  time_pos := htime
  initial_expanding_weight_pos := hexpanding
  initial_contracting_weight_pos := hcontracting
  weights_coherent := fun _ => rfl
  current_coherent := fun _ => rfl

/-- Every coherent completed weight hierarchy is the canonical seed trajectory. -/
theorem CompletedThetaNormalizedCAPCurrent.weights_eq_trajectory
    (completion : CompletedThetaNormalizedCAPCurrent) :
    ∀ depth,
      completion.weights depth =
        inverseWeightTrajectory (completion.weights 0) depth := by
  intro depth
  induction depth with
  | zero => rfl
  | succ depth ih =>
      rw [completion.weights_coherent, ih]
      rfl

/-- Every coherent completed CAP hierarchy is the canonical seed trajectory. -/
theorem CompletedThetaNormalizedCAPCurrent.current_eq_trajectory
    (completion : CompletedThetaNormalizedCAPCurrent) :
    ∀ depth,
      completion.current depth =
        reciprocalCAPTrajectory (completion.current 0) depth := by
  intro depth
  induction depth with
  | zero => rfl
  | succ depth ih =>
      rw [completion.current_coherent, ih]
      rfl

/-- Every metric fibre in a completed hierarchy is strictly positive. -/
theorem CompletedThetaNormalizedCAPCurrent.weights_pos
    (completion : CompletedThetaNormalizedCAPCurrent)
    (depth : ℕ) :
    0 < (completion.weights depth).1 ∧
      0 < (completion.weights depth).2 := by
  rw [completion.weights_eq_trajectory]
  exact inverseWeightTrajectory_pos
    completion.initial_expanding_weight_pos
    completion.initial_contracting_weight_pos depth

/-- Energy of a completed current, read at any chosen finite collar. -/
def CompletedThetaNormalizedCAPCurrent.energyAt
    (completion : CompletedThetaNormalizedCAPCurrent)
    (depth : ℕ) : ℝ :=
  thetaNormalizedGlobalCAPEnergy
    completion.time
    (completion.weights depth)
    (completion.current depth)

/-- The completed global energy is the common value at the root collar. -/
def CompletedThetaNormalizedCAPCurrent.globalEnergy
    (completion : CompletedThetaNormalizedCAPCurrent) : ℝ :=
  completion.energyAt 0

/--
Completion is globally lossless: every finite collar reads the same energy.
This is the inverse-limit form of the one-step primitive CAP identity.
-/
theorem CompletedThetaNormalizedCAPCurrent.energyAt_eq_globalEnergy
    (completion : CompletedThetaNormalizedCAPCurrent)
    (depth : ℕ) :
    completion.energyAt depth = completion.globalEnergy := by
  rw [CompletedThetaNormalizedCAPCurrent.energyAt,
    CompletedThetaNormalizedCAPCurrent.globalEnergy,
    CompletedThetaNormalizedCAPCurrent.energyAt,
    completion.weights_eq_trajectory,
    completion.current_eq_trajectory]
  exact thetaNormalizedGlobalCAPEnergy_trajectory
    completion.time (completion.weights 0)
      (completion.current 0) depth

/-- The global energy of a completed current is nonnegative. -/
theorem CompletedThetaNormalizedCAPCurrent.globalEnergy_nonnegative
    (completion : CompletedThetaNormalizedCAPCurrent) :
    0 ≤ completion.globalEnergy := by
  unfold CompletedThetaNormalizedCAPCurrent.globalEnergy
    CompletedThetaNormalizedCAPCurrent.energyAt
  exact thetaNormalizedGlobalCAPEnergy_nonnegative
    (le_of_lt completion.initial_expanding_weight_pos)
    (le_of_lt completion.initial_contracting_weight_pos)
    (completion.current 0)

/-- At every collar, zero normalized energy means the CAP current is zero. -/
theorem CompletedThetaNormalizedCAPCurrent.energyAt_eq_zero_iff
    (completion : CompletedThetaNormalizedCAPCurrent)
    (depth : ℕ) :
    completion.energyAt depth = 0 ↔
      completion.current depth = 0 := by
  unfold CompletedThetaNormalizedCAPCurrent.energyAt
  exact thetaNormalizedGlobalCAPEnergy_eq_zero_iff
    completion.time_pos
    (completion.weights_pos depth).1
    (completion.weights_pos depth).2
    (completion.current depth)

/-- The completed energy is nondegenerate already at the root collar. -/
theorem CompletedThetaNormalizedCAPCurrent.globalEnergy_eq_zero_iff
    (completion : CompletedThetaNormalizedCAPCurrent) :
    completion.globalEnergy = 0 ↔
      completion.current 0 = 0 := by
  change completion.energyAt 0 = 0 ↔ completion.current 0 = 0
  exact completion.energyAt_eq_zero_iff 0

/-- Energy flux of one cell in an arbitrary globally completed hierarchy. -/
def CompletedThetaNormalizedCAPCurrent.cellFlux
    (completion : CompletedThetaNormalizedCAPCurrent)
    (depth : ℕ) : ℝ :=
  completion.energyAt (depth + 1) - completion.energyAt depth

/-- Every completed hierarchy cell has zero net normalized flux. -/
@[simp]
theorem CompletedThetaNormalizedCAPCurrent.cellFlux_eq_zero
    (completion : CompletedThetaNormalizedCAPCurrent)
    (depth : ℕ) :
    completion.cellFlux depth = 0 := by
  unfold CompletedThetaNormalizedCAPCurrent.cellFlux
  rw [completion.energyAt_eq_globalEnergy,
    completion.energyAt_eq_globalEnergy]
  ring

/-- Global finite-cell telescoping on every prefix of the completion. -/
theorem CompletedThetaNormalizedCAPCurrent.finitePrefix_telescopes
    (completion : CompletedThetaNormalizedCAPCurrent)
    (cutoff : ℕ) :
    ∑ depth ∈ Finset.range cutoff,
      completion.cellFlux depth = 0 := by
  simp

/-- One finite-cell energy flux across adjacent hierarchy collars. -/
def thetaCAPFiniteCellFlux
    (time : ℝ)
    (weights : ℝ × ℝ)
    (current : CAPReciprocalCurrent)
    (depth : ℕ) : ℝ :=
  thetaNormalizedGlobalCAPEnergy
      time
      (inverseWeightTrajectory weights (depth + 1))
      (reciprocalCAPTrajectory current (depth + 1)) -
    thetaNormalizedGlobalCAPEnergy
      time
      (inverseWeightTrajectory weights depth)
      (reciprocalCAPTrajectory current depth)

/-- Every primitive hierarchy cell has zero normalized energy defect. -/
@[simp]
theorem thetaCAPFiniteCellFlux_eq_zero
    (time : ℝ)
    (weights : ℝ × ℝ)
    (current : CAPReciprocalCurrent)
    (depth : ℕ) :
    thetaCAPFiniteCellFlux time weights current depth = 0 := by
  unfold thetaCAPFiniteCellFlux
  rw [thetaNormalizedGlobalCAPEnergy_trajectory,
    thetaNormalizedGlobalCAPEnergy_trajectory]
  ring

/--
Finite-window global telescoping.  All internal collars cancel and, because
the normalized state is globally closed, the two outer energies agree.
-/
theorem thetaCAPFiniteWindow_telescopes
    (time : ℝ)
    (weights : ℝ × ℝ)
    (current : CAPReciprocalCurrent)
    (cutoff : ℕ) :
    ∑ depth ∈ Finset.range cutoff,
        thetaCAPFiniteCellFlux time weights current depth = 0 := by
  simp

/-! ## Exact boundary of the centered Euler identification -/

/--
The primitive geometric normalization is independent of the Euler parameter.
On the selected Mellin mode, identifying it with the parameter-weighted
forward transfer is therefore an additional intertwining statement.
-/
def ThetaNormalizedCAPMellinIntertwining : Prop :=
  ∀ sigma tau : ℝ,
    NativeCompletedXiEEP.nativeXiEEP sigma tau = 0 →
      NativeXiMellinSelectionBoundary.spectralForwardHierarchyTransfer
          (sigma, tau)
          (contractingCAPComponent
            (intrinsicCAPSpectralCurrentAt sigma tau 0)) =
        contractingCAPComponent
          (intrinsicCAPSpectralCurrentAt sigma tau 1)

/-- Such an intertwining theorem rules out a strict-right-half zero. -/
theorem no_right_zero_of_thetaNormalizedCAPMellinIntertwining
    (hintertwines : ThetaNormalizedCAPMellinIntertwining)
    {sigma tau : ℝ}
    (hzero : NativeCompletedXiEEP.nativeXiEEP sigma tau = 0) :
    ¬ (1 / 2 : ℝ) < sigma := by
  intro hsigma
  exact
    weightedMellin_ne_rawCAP_at_right_zero
      hzero hsigma
      (hintertwines sigma tau hzero)

end

end NativeThetaNormalizedGlobalCAPEnergy
end AnalyticEEP
end HatHull
end EEPRH
