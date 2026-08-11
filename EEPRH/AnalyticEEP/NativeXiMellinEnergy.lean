import EEPRH.AnalyticEEP.NativeXiHatOperator

/-!
# Native theta--Mellin reservoir energy for Xi

The completed native Xi value is built from a paired large-time theta--Mellin
integral.  This file retains the norm before integration and defines the
intrinsic reservoir budget

`E(σ,τ) = ∫_{1}^{∞} ‖pairedLargeTimeDensity σ τ a‖ da`.

The resulting energy is finite, nonnegative, and critically reflective.  It
bounds both the paired Mellin integral and the corresponding bounded Hat
transfer.  Combining that bound with the defining native Xi identity proves
the non-circular small-gain statement

`nativeXiEEP σ τ = 0 → 2 ≤ ‖s(s-1)‖ E(σ,τ)`.

Consequently, a budget strictly below `2` certifies native Xi nonvanishing.
No estimate asserting that the budget is below `2` is assumed or proved
here, and no zero-location or RH conclusion is drawn.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinEnergy

open scoped Classical Topology RealInnerProductSpace
open MeasureTheory Set
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeSplitMellinContinuation
open NativeCompletedXiEEP
open NativeXiHatOperator
open NativePhaseRationalReservoir

noncomputable section

/-- Integral of the native paired theta--Mellin density norm. -/
def pairedMellinEnergy
    (σ τ : ℝ) :
    ℝ :=
  ∫ scale : ℝ in Ioi 1,
    ‖pairedLargeTimeDensity σ τ scale‖

/-- The scalar norm density defining the reservoir energy is integrable. -/
theorem pairedMellinEnergy_integrable
    (σ τ : ℝ) :
    IntegrableOn
      (fun scale : ℝ =>
        ‖pairedLargeTimeDensity σ τ scale‖)
      (Ioi 1) := by
  exact (pairedLargeTimeDensity_integrableOn σ τ).norm

/-- The theta--Mellin reservoir energy is nonnegative. -/
theorem pairedMellinEnergy_nonneg
    (σ τ : ℝ) :
    0 ≤ pairedMellinEnergy σ τ := by
  unfold pairedMellinEnergy
  exact integral_nonneg fun _ => norm_nonneg _

/-- Exact critical reflection of the reservoir energy. -/
theorem pairedMellinEnergy_reflection
    (σ τ : ℝ) :
    pairedMellinEnergy (reflectedSigma σ) (-τ) =
      pairedMellinEnergy σ τ := by
  unfold pairedMellinEnergy
  apply setIntegral_congr_fun measurableSet_Ioi
  intro scale _
  change
    ‖pairedLargeTimeDensity
        (reflectedSigma σ) (-τ) scale‖ =
      ‖pairedLargeTimeDensity σ τ scale‖
  rw [pairedLargeTimeDensity_reflection]

/-- Bochner integration is controlled by the intrinsic reservoir energy. -/
theorem norm_pairedMellinIntegral_le_energy
    (σ τ : ℝ) :
    ‖pairedMellinIntegral σ τ‖ ≤
      pairedMellinEnergy σ τ := by
  unfold pairedMellinIntegral pairedMellinEnergy
  exact
    MeasureTheory.norm_integral_le_integral_norm
      (pairedLargeTimeDensity σ τ)

/-- Bounded Hat action supplied by the native paired Mellin integral. -/
def pairedMellinHatTransfer
    (σ τ : ℝ) :
    SpectralHatHilbert →L[ℝ] SpectralHatHilbert :=
  spectralHatMultiplicationOperator
    (pairedMellinIntegral σ τ)

/-- Critical reflection is exact at the Mellin Hat-transfer level. -/
theorem pairedMellinHatTransfer_reflection
    (σ τ : ℝ) :
    pairedMellinHatTransfer (reflectedSigma σ) (-τ) =
      pairedMellinHatTransfer σ τ := by
  unfold pairedMellinHatTransfer
  rw [pairedMellinIntegral_reflection]

/-- The paired Mellin Hat transfer commutes with legal scale translation. -/
theorem pairedMellinHatTransfer_commutes_scale
    (σ τ : ℝ) :
    coupledHatScaleShiftOperator.comp
        (pairedMellinHatTransfer σ τ) =
      (pairedMellinHatTransfer σ τ).comp
        coupledHatScaleShiftOperator := by
  exact spectralHatMultiplication_comp_scale
    (pairedMellinIntegral σ τ)

/-- Operator norm of the paired Mellin transfer is bounded by reservoir energy. -/
theorem norm_pairedMellinHatTransfer_le_energy
    (σ τ : ℝ) :
    ‖pairedMellinHatTransfer σ τ‖ ≤
      pairedMellinEnergy σ τ := by
  calc
    ‖pairedMellinHatTransfer σ τ‖ ≤
        |phaseRe (pairedMellinIntegral σ τ)| +
          |phaseIm (pairedMellinIntegral σ τ)| := by
      exact
        norm_spectralHatMultiplicationOperator_le
          (pairedMellinIntegral σ τ)
    _ = ‖pairedMellinIntegral σ τ‖ := by
      rw [phaseNorm_eq]
    _ ≤ pairedMellinEnergy σ τ :=
      norm_pairedMellinIntegral_le_energy σ τ

/--
The fixed legal Hat test state faithfully detects whether a native phase
multiplication coefficient is zero.
-/
theorem spectralHatMultiplication_testState_eq_zero_iff
    (value : PhaseScalar) :
    spectralHatMultiplicationOperator value
        xiOperatorTestState = 0 ↔
      value = 0 := by
  constructor
  · intro happly
    have hreal := congrArg spectralHatRe happly
    have himag := congrArg spectralHatIm happly
    have htestReal :
        spectralHatRe xiOperatorTestState ≠ 0 := by
      intro hzero
      apply xiOperatorTestState_ne_zero
      apply spectralHat_ext
      · exact hzero
      · simp [xiOperatorTestState]
    have hre : phaseRe value = 0 := by
      change
        phaseRe value • spectralHatRe xiOperatorTestState -
            phaseIm value • spectralHatIm xiOperatorTestState =
          0 at hreal
      have htestImag :
          spectralHatIm xiOperatorTestState = 0 := by
        simp [xiOperatorTestState]
      rw [htestImag, smul_zero, sub_zero] at hreal
      exact
        (smul_eq_zero.mp hreal).resolve_right
          htestReal
    have him : phaseIm value = 0 := by
      change
        phaseIm value • spectralHatRe xiOperatorTestState +
            phaseRe value • spectralHatIm xiOperatorTestState =
          0 at himag
      have htestImag :
          spectralHatIm xiOperatorTestState = 0 := by
        simp [xiOperatorTestState]
      rw [htestImag, smul_zero, add_zero] at himag
      exact
        (smul_eq_zero.mp himag).resolve_right
          htestReal
    rw [eq_phaseMk_coordinates value, hre, him]
    exact phaseMk_zero
  · intro hvalue
    rw [hvalue, spectralHatMultiplicationOperator_zero]
    simp

/-- Hilbert-valued native paired Mellin mode on the fixed legal Hat state. -/
def pairedMellinHatMode
    (σ τ : ℝ) :
    SpectralHatHilbert :=
  pairedMellinHatTransfer σ τ xiOperatorTestState

/-- The native paired Mellin mode is faithful to its phase coefficient. -/
theorem pairedMellinHatMode_eq_zero_iff
    (σ τ : ℝ) :
    pairedMellinHatMode σ τ = 0 ↔
      pairedMellinIntegral σ τ = 0 := by
  exact
    spectralHatMultiplication_testState_eq_zero_iff
      (pairedMellinIntegral σ τ)

/-- The concrete paired Mellin Hat mode is fixed by critical reflection. -/
theorem pairedMellinHatMode_reflection
    (σ τ : ℝ) :
    pairedMellinHatMode (reflectedSigma σ) (-τ) =
      pairedMellinHatMode σ τ := by
  unfold pairedMellinHatMode
  rw [pairedMellinHatTransfer_reflection]

@[simp]
theorem norm_nativeHalf :
    ‖nativeHalf‖ = (1 / 2 : ℝ) := by
  rw [nativeHalf, realToPhaseHom_apply, phaseNorm_eq]
  simp

@[simp]
theorem norm_nativeQuarter :
    ‖nativeQuarter‖ = (1 / 4 : ℝ) := by
  rw [nativeQuarter, realToPhaseHom_apply, phaseNorm_eq]
  simp

/-- Parameter-sensitive norm budget in the completed native Xi identity. -/
def nativeXiMellinEnergyBudget
    (σ τ : ℝ) :
    ℝ :=
  ‖nativeS σ τ * nativeSSubOne σ τ‖ *
    pairedMellinEnergy σ τ

/-- The completed native Xi reservoir budget is nonnegative. -/
theorem nativeXiMellinEnergyBudget_nonneg
    (σ τ : ℝ) :
    0 ≤ nativeXiMellinEnergyBudget σ τ := by
  exact mul_nonneg (norm_nonneg _)
    (pairedMellinEnergy_nonneg σ τ)

/-- Exact critical reflection of the completed native Xi reservoir budget. -/
theorem nativeXiMellinEnergyBudget_reflection
    (σ τ : ℝ) :
    nativeXiMellinEnergyBudget
        (reflectedSigma σ) (-τ) =
      nativeXiMellinEnergyBudget σ τ := by
  unfold nativeXiMellinEnergyBudget
  rw [pairedMellinEnergy_reflection]
  rw [show reflectedSigma σ = 1 - σ by rfl]
  rw [nativePoleProduct_reflect]

/--
Every native Xi zero must cross the exact theta--Mellin reservoir threshold.
-/
theorem nativeXi_zero_forces_energy_threshold
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    2 ≤ nativeXiMellinEnergyBudget σ τ := by
  have hbalance :
      nativeQuarter *
          (nativeS σ τ * nativeSSubOne σ τ) *
          pairedMellinIntegral σ τ =
        -nativeHalf := by
    exact eq_neg_of_add_eq_zero_right hXi
  have hnorm :
      (1 / 2 : ℝ) =
        ‖nativeQuarter *
          (nativeS σ τ * nativeSSubOne σ τ) *
          pairedMellinIntegral σ τ‖ := by
    rw [hbalance, norm_neg, norm_nativeHalf]
  have hproduct :
      ‖nativeQuarter *
          (nativeS σ τ * nativeSSubOne σ τ) *
          pairedMellinIntegral σ τ‖ ≤
        (1 / 4 : ℝ) *
          ‖nativeS σ τ * nativeSSubOne σ τ‖ *
          pairedMellinEnergy σ τ := by
    calc
      ‖nativeQuarter *
            (nativeS σ τ * nativeSSubOne σ τ) *
            pairedMellinIntegral σ τ‖
          ≤
        ‖nativeQuarter *
            (nativeS σ τ * nativeSSubOne σ τ)‖ *
          ‖pairedMellinIntegral σ τ‖ :=
            norm_mul_le _ _
      _ ≤
        (‖nativeQuarter‖ *
            ‖nativeS σ τ * nativeSSubOne σ τ‖) *
          ‖pairedMellinIntegral σ τ‖ := by
            gcongr
            exact norm_mul_le _ _
      _ ≤
        ((1 / 4 : ℝ) *
            ‖nativeS σ τ * nativeSSubOne σ τ‖) *
          pairedMellinEnergy σ τ := by
            rw [norm_nativeQuarter]
            gcongr
            exact norm_pairedMellinIntegral_le_energy σ τ
  unfold nativeXiMellinEnergyBudget
  nlinarith

/--
At every native Xi zero the paired Mellin coefficient is nonzero.

The constant neutral reservoir in the Xi identity prevents the integral term
from vanishing simultaneously.
-/
theorem pairedMellinIntegral_ne_zero_of_nativeXiEEP_eq_zero
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    pairedMellinIntegral σ τ ≠ 0 := by
  intro hIntegral
  have hbalance :
      nativeQuarter *
          (nativeS σ τ * nativeSSubOne σ τ) *
          pairedMellinIntegral σ τ =
        -nativeHalf :=
    eq_neg_of_add_eq_zero_right hXi
  have hhalfZero : nativeHalf = 0 := by
    simpa [hIntegral] using hbalance.symm
  have hnorm := congrArg norm hhalfZero
  rw [norm_nativeHalf, norm_zero] at hnorm
  norm_num at hnorm

/--
Every native Xi zero therefore carries a concrete nonzero Hilbert-valued
paired Mellin mode.  The remaining missing step is not existence of a mode;
it is an independent orthogonal reservoir/intertwining law selecting that
mode into the contractive hierarchy transfer.
-/
theorem pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    pairedMellinHatMode σ τ ≠ 0 := by
  rw [ne_eq, pairedMellinHatMode_eq_zero_iff]
  exact
    pairedMellinIntegral_ne_zero_of_nativeXiEEP_eq_zero
      hXi

/-- A strict sub-threshold reservoir budget certifies native Xi nonvanishing. -/
theorem nativeXi_ne_zero_of_energy_budget_lt_two
    {σ τ : ℝ}
    (hbudget : nativeXiMellinEnergyBudget σ τ < 2) :
    nativeXiEEP σ τ ≠ 0 := by
  intro hXi
  exact
    (not_lt_of_ge
      (nativeXi_zero_forces_energy_threshold hXi))
      hbudget

end

end NativeXiMellinEnergy
end AnalyticEEP
end HatHull
end EEPRH
