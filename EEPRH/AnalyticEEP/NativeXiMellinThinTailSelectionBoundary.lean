import EEPRH.AnalyticEEP.NativeXiMellinThinCollarLimit
import EEPRH.AnalyticEEP.NativeXiMellinSelectionBoundary

/-!
# Thin-tail admission is exactly the native Xi selection law

`NativeXiMellinThinCollarLimit` proves unconditionally that the explicit
weighted tails `a > 1 + 1/(n+1)` exhaust the full weighted Mellin state in
the genuine `L²` norm.  This file packages the proposed arithmetic
admission statement:

at every native Xi zero, the parameter-sensitive hierarchy multiplier
contracts every one of those tails against the full state.

The admission statement is useful because the limiting argument immediately
forces the multiplier to be at most one.  Exact Xi reflection supplies the
opposite inequality.  Conversely, centered zero location makes the
multiplier one and ordinary indicator restriction proves every tail
inequality.

Consequently thin-tail admission is equivalent both to the existing
Mellin-mode selection predicate and to the native critical-line law.  The
module therefore identifies the precise remaining theorem; it does not
assume or prove that arithmetic Xi-zero states satisfy admission.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinThinTailSelectionBoundary

open scoped Classical Topology QuadraticAlgebra ENNReal
open MeasureTheory Set Filter
open NativeCompletedXiEEP
open NativeSplitMellinContinuation
open NativeXiMellinEnergy
open NativeXiMellinWeightedReadout
open NativeXiMellinThinCollarLimit
open NativeXiMellinSelectionBoundary
open NativeCriticalStripDependency

noncomputable section

/-- Indicator restriction to a thin tail cannot increase the weighted norm. -/
theorem norm_weightedMellinThinTailState_le
    (σ τ : ℝ)
    (n : ℕ) :
    ‖weightedMellinThinTailState σ τ n‖ ≤
      ‖weightedPairedMellinL2State σ τ‖ := by
  rw [weightedMellinThinTailState,
    weightedPairedMellinL2State,
    Lp.norm_toLp, Lp.norm_toLp]
  apply ENNReal.toReal_mono
    (weightedPairedMellinDensity_memLp_two σ τ).2.ne
  unfold weightedMellinThinTailDensity
  exact eLpNorm_indicator_le _

/-- At a native Xi zero the full weighted Mellin state is nonzero. -/
theorem weightedPairedMellinL2State_ne_zero_of_nativeXiEEP_eq_zero
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    weightedPairedMellinL2State σ τ ≠ 0 :=
  weightedPairedMellinL2State_ne_zero_of_integral_ne_zero
    (pairedMellinIntegral_ne_zero_of_nativeXiEEP_eq_zero hXi)

/--
Every native Xi zero is admitted by every explicit thin-tail contraction.
-/
def NativeXiMellinThinTailAdmission : Prop :=
  ∀ σ τ : ℝ,
    nativeXiEEP σ τ = 0 →
      ∀ n : ℕ,
        hierarchyMultiplier (σ, τ) *
            ‖weightedMellinThinTailState σ τ n‖ ≤
          ‖weightedPairedMellinL2State σ τ‖

/-- Thin-tail admission forces the forward multiplier bound at each zero. -/
theorem hierarchyMultiplier_le_one_of_thinTailAdmission
    (hadmission : NativeXiMellinThinTailAdmission)
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    hierarchyMultiplier (σ, τ) ≤ 1 :=
  multiplier_le_one_of_weightedMellinThinTail_contracts
    (weightedPairedMellinL2State_ne_zero_of_nativeXiEEP_eq_zero hXi)
    (hierarchyMultiplier_pos (σ, τ))
    (hadmission σ τ hXi)

/--
Universal thin-tail admission and exact critical reflection force every
native Xi zero to be centered.
-/
theorem criticalLine_of_nativeXiMellinThinTailAdmission
    (hadmission : NativeXiMellinThinTailAdmission) :
    ∀ σ τ : ℝ,
      nativeXiEEP σ τ = 0 →
        σ = (1 / 2 : ℝ) := by
  intro σ τ hXi
  have hupper :
      σ ≤ (1 / 2 : ℝ) :=
    (hierarchyMultiplier_le_one_iff (σ, τ)).mp
      (hierarchyMultiplier_le_one_of_thinTailAdmission
        hadmission hXi)
  have hXiReflected :
      nativeXiEEP (reflectedSigma σ) (-τ) = 0 := by
    rw [nativeXiEEP_reflection]
    exact hXi
  have hreflected :
      reflectedSigma σ ≤ (1 / 2 : ℝ) :=
    (hierarchyMultiplier_le_one_iff
      (reflectedSigma σ, -τ)).mp
      (hierarchyMultiplier_le_one_of_thinTailAdmission
        hadmission hXiReflected)
  unfold reflectedSigma at hreflected
  linarith

/-- Centered zero location supplies every thin-tail inequality. -/
theorem nativeXiMellinThinTailAdmission_of_criticalLine
    (hcritical :
      ∀ σ τ : ℝ,
        nativeXiEEP σ τ = 0 →
          σ = (1 / 2 : ℝ)) :
    NativeXiMellinThinTailAdmission := by
  intro σ τ hXi n
  have hmultiplier :
      hierarchyMultiplier (σ, τ) = 1 := by
    unfold hierarchyMultiplier
    rw [hcritical σ τ hXi]
    norm_num
  rw [hmultiplier, one_mul]
  exact norm_weightedMellinThinTailState_le σ τ n

/-- Thin-tail admission has exactly the native critical-line content. -/
theorem nativeXiMellinThinTailAdmission_iff_criticalLine :
    NativeXiMellinThinTailAdmission ↔
      (∀ σ τ : ℝ,
        nativeXiEEP σ τ = 0 →
          σ = (1 / 2 : ℝ)) :=
  ⟨criticalLine_of_nativeXiMellinThinTailAdmission,
    nativeXiMellinThinTailAdmission_of_criticalLine⟩

/-- Thin-tail admission is equivalent to concrete Mellin-mode selection. -/
theorem nativeXiMellinThinTailAdmission_iff_modeSelection :
    NativeXiMellinThinTailAdmission ↔
      NativeXiMellinModeSelection := by
  rw [nativeXiMellinThinTailAdmission_iff_criticalLine,
    nativeXiMellinModeSelection_iff_criticalLine]

end

end NativeXiMellinThinTailSelectionBoundary
end AnalyticEEP
end HatHull
end EEPRH
