import EEPRH.AnalyticEEP.NativeXiMellinWeightedReadout
import EEPRH.AnalyticEEP.NativeXiMellinEnergy

/-!
# Bounded synthesis of the paired Mellin Hat mode

The finite weighted `L²` reservoir has an exact bounded readout into the
Euclidean phase carrier.  This file completes the corresponding bounded
synthesis into the native spectral Hat carrier:

* a native phase value acts on the fixed legal Hat test state;
* this action is a continuous real-linear map;
* composing it with the Euclidean-to-native coordinate map and the weighted
  Mellin readout gives one bounded map from the weighted `L²` reservoir to
  `SpectralHatHilbert`;
* on the distinguished weighted paired Mellin state, the composite is
  exactly `pairedMellinHatMode`.

Thus the Hilbert reservoir, its bounded scalar readout, and the previously
constructed Hat mode are joined by an unconditional continuous-linear
intertwiner.  No zero-location, selection, passivity, or
Riemann-hypothesis premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinBoundedSynthesis

open scoped Classical Topology RealInnerProductSpace
open MeasureTheory
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiHatOperator
open NativePhaseHolomorphy
open NativeSplitMellinContinuation
open NativeCompletedXiEEP
open NativeXiMellinEnergy
open NativeXiMellinWeightedReadout

noncomputable section

/-! ## Phase-to-Hat synthesis on the fixed legal state -/

@[simp]
theorem phaseRe_real_smul
    (scalar : ℝ)
    (value : PhaseScalar) :
    phaseRe (scalar • value) =
      scalar * phaseRe value :=
  rfl

@[simp]
theorem phaseIm_real_smul
    (scalar : ℝ)
    (value : PhaseScalar) :
    phaseIm (scalar • value) =
      scalar * phaseIm value :=
  rfl

/--
Real-linear synthesis sending a native phase coefficient to its bounded
multiplication action on the fixed legal Hat test state.
-/
def phaseToSpectralHatTestLinear :
    PhaseScalar →ₗ[ℝ] SpectralHatHilbert where
  toFun := fun value =>
    spectralHatMultiplicationOperator value
      xiOperatorTestState
  map_add' := by
    intro left right
    apply spectralHat_ext <;>
      simp [spectralHatMultiplicationOperator,
        spectralHatMultiplicationLinear,
        spectralHatAction]
    <;> module
  map_smul' := by
    intro scalar value
    apply spectralHat_ext <;>
      simp [spectralHatMultiplicationOperator,
        spectralHatMultiplicationLinear,
        spectralHatAction]
    <;> module

/--
The phase-to-Hat test-state synthesis is bounded.  The explicit bound is the
norm of the fixed legal test state.
-/
def phaseToSpectralHatTestCLM :
    PhaseScalar →L[ℝ] SpectralHatHilbert :=
  phaseToSpectralHatTestLinear.mkContinuous
    ‖xiOperatorTestState‖
    (fun value => by
      have h :=
        norm_spectralHatAction_le value
          xiOperatorTestState
      rw [← phaseNorm_eq] at h
      simpa [phaseToSpectralHatTestLinear,
        spectralHatMultiplicationOperator_apply,
        mul_comm] using h)

@[simp]
theorem phaseToSpectralHatTestCLM_apply
    (value : PhaseScalar) :
    phaseToSpectralHatTestCLM value =
      spectralHatMultiplicationOperator value
        xiOperatorTestState :=
  rfl

/-- Explicit operator-norm bound for phase-to-Hat synthesis. -/
theorem norm_phaseToSpectralHatTestCLM_apply_le
    (value : PhaseScalar) :
    ‖phaseToSpectralHatTestCLM value‖ ≤
      ‖xiOperatorTestState‖ * ‖value‖ :=
  by
    have h :=
      norm_spectralHatAction_le value
        xiOperatorTestState
    rw [← phaseNorm_eq] at h
    simpa [phaseToSpectralHatTestCLM,
      phaseToSpectralHatTestLinear,
      spectralHatMultiplicationOperator_apply,
      mul_comm] using h

/-! ## One bounded map from the weighted reservoir to the Hat carrier -/

/--
Bounded Mellin-to-Hat synthesis: read the finite weighted `L²` reservoir,
transport the Euclidean coefficient into native phase coordinates, and act
on the fixed legal Hat test state.
-/
def weightedMellinHatSynthesis :
    Lp EuclideanPhase 2 weightedLargeTimeMeasure →L[ℝ]
      SpectralHatHilbert :=
  phaseToSpectralHatTestCLM.comp
    (euclideanToPhaseCLM.comp weightedMellinReadout)

@[simp]
theorem weightedMellinHatSynthesis_apply
    (state :
      Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    weightedMellinHatSynthesis state =
      spectralHatMultiplicationOperator
        (euclideanToPhase
          (weightedMellinReadout state))
        xiOperatorTestState :=
  rfl

/--
Exact reconstruction: the bounded weighted-reservoir synthesis produces the
previously defined paired Mellin Hat mode, with no approximation or
additional premise.
-/
theorem weightedMellinHatSynthesis_weightedState
    (σ τ : ℝ) :
    weightedMellinHatSynthesis
        (weightedPairedMellinL2State σ τ) =
      pairedMellinHatMode σ τ := by
  rw [weightedMellinHatSynthesis_apply,
    euclideanToPhase_weightedMellinReadout_weightedState]
  rfl

/-- Critical reflection fixes the synthesized paired Mellin Hat mode. -/
theorem weightedMellinHatSynthesis_reflection
    (σ τ : ℝ) :
    weightedMellinHatSynthesis
        (weightedPairedMellinL2State
          (reflectedSigma σ) (-τ)) =
      weightedMellinHatSynthesis
        (weightedPairedMellinL2State σ τ) := by
  rw [weightedPairedMellinL2State_reflection]

/--
Whenever the native paired Mellin coefficient is nonzero, its bounded
reservoir-to-Hat synthesis is nonzero.
-/
theorem weightedMellinHatSynthesis_weightedState_ne_zero
    {σ τ : ℝ}
    (hintegral : pairedMellinIntegral σ τ ≠ 0) :
    weightedMellinHatSynthesis
        (weightedPairedMellinL2State σ τ) ≠ 0 := by
  rw [weightedMellinHatSynthesis_weightedState]
  exact
    (pairedMellinHatMode_eq_zero_iff σ τ).not.mpr
      hintegral

end

end NativeXiMellinBoundedSynthesis
end AnalyticEEP
end HatHull
end EEPRH
