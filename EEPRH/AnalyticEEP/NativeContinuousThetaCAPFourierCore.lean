import EEPRH.AnalyticEEP.NativeContinuousThetaCAPSelfAdjointBoundary
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Fourier normal form of the continuous theta/CAP core

The native continuous operator is the logarithmic momentum `-i d/dt` plus
the bounded, occurrence-derived CAP companion.  This file proves on the
actual vector-valued Schwartz core that Fourier transform converts the first
term into multiplication by the real symbol `2 * π * ξ`, while the constant
CAP companion commutes with Fourier transform.

Consequently the full core is unitarily represented by the fibrewise symbol

`(2 * π * ξ) I + S_CAP`.

No zero, admission law, critical-line statement, or spectral hypothesis is
used.  This is the concrete starting point for the remaining graph-core
(essential self-adjointness) theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaCAPFourierCore

open MeasureTheory FourierTransform
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCAPUnboundedPencil
open NativeContinuousThetaCAPSelfAdjointBoundary

noncomputable section

/-- The real Fourier multiplier corresponding to logarithmic momentum
`-i d/dt`. -/
def continuousThetaCAPMomentumSymbol (frequency : ℝ) : ℂ :=
  (2 * Real.pi * frequency : ℝ)

/-- The momentum symbol has temperate growth, so multiplication by it
preserves the vector-valued Schwartz core. -/
theorem continuousThetaCAPMomentumSymbol_hasTemperateGrowth :
    Function.HasTemperateGrowth continuousThetaCAPMomentumSymbol := by
  change Function.HasTemperateGrowth
    (fun frequency : ℝ => ((2 * Real.pi * frequency : ℝ) : ℂ))
  fun_prop

/-- Fourier transform commutes with a constant continuous fibre map. -/
theorem fourier_postcompCLM
    {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (map : F →L[ℂ] G)
    (state : SchwartzMap ℝ F) :
    𝓕 (state.postcompCLM map) = (𝓕 state).postcompCLM map := by
  apply SchwartzMap.ext
  intro frequency
  change 𝓕 (fun scale => map (state scale)) frequency =
    map (𝓕 (fun scale => state scale) frequency)
  rw [Real.fourier_eq, Real.fourier_eq]
  rw [← map.integral_comp_comm]
  · congr 1
    funext scale
    exact (map.map_smul_of_tower _ _).symm
  · exact (Real.fourierIntegral_convergent_iff frequency).2
      state.integrable

/-- Exact Fourier transform of logarithmic momentum on the native
coefficient Schwartz core. -/
theorem fourier_continuousThetaCAPSchwartzMomentum
    (state : ContinuousThetaCAPSchwartzCore) :
    𝓕 (((-Complex.I) • SchwartzMap.derivCLM ℂ _) state) =
      SchwartzMap.smulLeftCLM ContinuousThetaCAPCoefficientFiber
        continuousThetaCAPMomentumSymbol (𝓕 state) := by
  change 𝓕 ((-Complex.I) • SchwartzMap.derivCLM ℂ _ state) = _
  rw [FourierSMul.fourier_smul]
  apply SchwartzMap.ext
  intro frequency
  change (-Complex.I) • 𝓕 (deriv state) frequency = _
  rw [Real.fourier_deriv state.integrable state.differentiable
    (SchwartzMap.derivCLM ℂ _ state).integrable]
  rw [SchwartzMap.smulLeftCLM_apply
    continuousThetaCAPMomentumSymbol_hasTemperateGrowth]
  change (-Complex.I) •
      ((2 * Real.pi * Complex.I * (frequency : ℂ)) • 𝓕 state frequency) =
    continuousThetaCAPMomentumSymbol frequency • 𝓕 state frequency
  rw [smul_smul]
  congr 1
  calc
    -Complex.I *
        (2 * (Real.pi : ℂ) * Complex.I * (frequency : ℂ)) =
        -(Complex.I * Complex.I) *
          (2 * (Real.pi : ℂ) * (frequency : ℂ)) := by ring
    _ = continuousThetaCAPMomentumSymbol frequency := by
      simp [continuousThetaCAPMomentumSymbol, Complex.I_mul_I]

/-- The CAP companion preserves Schwartz profiles pointwise. -/
def continuousThetaCAPSchwartzCompanion
    (state : ContinuousThetaCAPSchwartzCore) :
    ContinuousThetaCAPSchwartzCore :=
  state.postcompCLM continuousThetaCAPCompanionFiberCLM

/-- The occurrence-derived CAP companion commutes with Fourier transform. -/
theorem fourier_continuousThetaCAPSchwartzCompanion
    (state : ContinuousThetaCAPSchwartzCore) :
    𝓕 (continuousThetaCAPSchwartzCompanion state) =
      continuousThetaCAPSchwartzCompanion (𝓕 state) := by
  exact fourier_postcompCLM continuousThetaCAPCompanionFiberCLM state

/-- The constant positive chiral embedding commutes with Schwartz Fourier
transform. -/
theorem fourier_continuousThetaCAPEmbeddedSchwartz
    (state : ContinuousThetaCAPSchwartzCore) :
    𝓕 (continuousThetaCAPEmbeddedSchwartz state) =
      continuousThetaCAPEmbeddedSchwartz (𝓕 state) := by
  exact fourier_postcompCLM continuousThetaCAPPositiveFiberCLM state

/-- Fourier-side Schwartz symbol of the complete differential-plus-CAP
operator. -/
def continuousThetaCAPFourierSymbol
    (state : ContinuousThetaCAPSchwartzCore) :
    ContinuousThetaCAPSchwartzCore :=
  SchwartzMap.smulLeftCLM ContinuousThetaCAPCoefficientFiber
      continuousThetaCAPMomentumSymbol (𝓕 state) +
    continuousThetaCAPSchwartzCompanion (𝓕 state)

/-- The completed CAP companion applied to a Schwartz profile is represented
by the pointwise Schwartz companion. -/
theorem continuousThetaCAPCompanion_coreInclusion_eq_toLp
    (state : ContinuousThetaCAPSchwartzCore) :
    continuousThetaCAPCompanion
        (continuousThetaCAPCoreInclusion state) =
      (continuousThetaCAPSchwartzCompanion state).toLp 2 volume := by
  apply Lp.ext (μ := volume)
  filter_upwards [
      ContinuousLinearMap.coeFn_compLpL
        continuousThetaCAPCompanionFiberCLM
        (continuousThetaCAPCoreInclusion state),
      state.coeFn_toLp 2 volume,
      (continuousThetaCAPSchwartzCompanion state).coeFn_toLp 2 volume]
      with scale hcompanion hstate hschwartz
  change (continuousThetaCAPCompanionFiberCLM.compLpL 2 volume
      (continuousThetaCAPCoreInclusion state)) scale =
    (continuousThetaCAPSchwartzCompanion state).toLp 2 volume scale
  rw [hcompanion]
  change continuousThetaCAPCompanionFiberCLM
      (state.toLp 2 volume scale) =
    (continuousThetaCAPSchwartzCompanion state).toLp 2 volume scale
  rw [hstate, hschwartz]
  rfl

/-- The completed coefficient generator has the advertised fibrewise
Fourier symbol. -/
theorem fourier_continuousThetaCAPCoefficientCoreGenerator
    (state : ContinuousThetaCAPSchwartzCore) :
    𝓕 (continuousThetaCAPCoefficientCoreGenerator state) =
      (continuousThetaCAPFourierSymbol state).toLp 2 volume := by
  change 𝓕
      (continuousThetaCAPSchwartzMomentum state +
        continuousThetaCAPCompanion
          (continuousThetaCAPCoreInclusion state)) = _
  rw [FourierAdd.fourier_add]
  change 𝓕 ((((-Complex.I) • SchwartzMap.derivCLM ℂ _) state).toLp 2 volume) +
      𝓕 (continuousThetaCAPCompanion
        (continuousThetaCAPCoreInclusion state)) = _
  rw [SchwartzMap.toLp_fourier_eq,
    continuousThetaCAPCompanion_coreInclusion_eq_toLp,
    SchwartzMap.toLp_fourier_eq,
    fourier_continuousThetaCAPSchwartzMomentum,
    fourier_continuousThetaCAPSchwartzCompanion]
  rfl

/-- Plancherel realizes the coefficient Fourier transform as a unitary map
on the completed logarithmic-scale carrier. -/
def continuousThetaCAPCoefficientFourier :
    ContinuousThetaCAPCoefficientHilbert ≃ₗᵢ[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  MeasureTheory.Lp.fourierTransformₗᵢ ℝ
    ContinuousThetaCAPCoefficientFiber

/-! ## Fourier invariance of the positive CAP image -/

/-- Fourier transform commutes with the completed positive CAP embedding.
The proof is by density from the exact Schwartz identity, so no pointwise
representative of a general `L²` class is selected. -/
theorem fourier_continuousThetaCAPPositiveEmbedding
    (state : ContinuousThetaCAPCoefficientHilbert) :
    𝓕 (continuousThetaCAPPositiveEmbedding state) =
      continuousThetaCAPPositiveEmbedding (𝓕 state) := by
  let property := fun state : ContinuousThetaCAPCoefficientHilbert =>
    𝓕 (continuousThetaCAPPositiveEmbedding state) =
      continuousThetaCAPPositiveEmbedding (𝓕 state)
  apply DenseRange.induction_on
    (p := property)
    denseRange_continuousThetaCAPCoreInclusion state
  · apply isClosed_eq
    · fun_prop
    · fun_prop
  · intro coreState
    change 𝓕 (continuousThetaCAPPositiveCoreInclusion coreState) =
      continuousThetaCAPPositiveEmbedding
        (𝓕 (continuousThetaCAPCoreInclusion coreState))
    rw [continuousThetaCAPPositiveCoreInclusion_eq_toLp,
      SchwartzMap.toLp_fourier_eq,
      show 𝓕 (continuousThetaCAPCoreInclusion coreState) =
          (𝓕 coreState).toLp 2 volume by
        exact SchwartzMap.toLp_fourier_eq coreState]
    rw [fourier_continuousThetaCAPEmbeddedSchwartz]
    change (continuousThetaCAPEmbeddedSchwartz (𝓕 coreState)).toLp
        2 volume = continuousThetaCAPPositiveCoreInclusion (𝓕 coreState)
    exact (continuousThetaCAPPositiveCoreInclusion_eq_toLp
      (𝓕 coreState)).symm

/-- Inverse Fourier transform also commutes with the completed positive CAP
embedding. -/
theorem fourierInv_continuousThetaCAPPositiveEmbedding
    (state : ContinuousThetaCAPCoefficientHilbert) :
    𝓕⁻ (continuousThetaCAPPositiveEmbedding state) =
      continuousThetaCAPPositiveEmbedding (𝓕⁻ state) := by
  apply (MeasureTheory.Lp.fourierTransformₗᵢ ℝ
    ContinuousThetaCAPPositiveFiber).injective
  change 𝓕 (𝓕⁻ (continuousThetaCAPPositiveEmbedding state)) =
    𝓕 (continuousThetaCAPPositiveEmbedding (𝓕⁻ state))
  rw [fourier_fourierInv_eq, fourier_continuousThetaCAPPositiveEmbedding,
    fourier_fourierInv_eq]

/-- Fourier transform restricted to the closed positive CAP image.  This is
the unitary coordinate change in which the native operator has its
fibrewise Hermitian symbol. -/
def continuousThetaCAPEmbeddedFourier :
    ContinuousThetaCAPEmbeddedPositiveHilbert ≃ₗᵢ[ℂ]
      ContinuousThetaCAPEmbeddedPositiveHilbert where
  toFun := fun state =>
    ⟨𝓕 (state : ContinuousThetaCAPPositiveHilbert), by
      obtain ⟨preimage, hpreimage⟩ := state.property
      refine ⟨𝓕 preimage, ?_⟩
      change continuousThetaCAPPositiveEmbedding (𝓕 preimage) =
        𝓕 (state : ContinuousThetaCAPPositiveHilbert)
      calc
        continuousThetaCAPPositiveEmbedding (𝓕 preimage) =
            𝓕 (continuousThetaCAPPositiveEmbedding preimage) :=
          (fourier_continuousThetaCAPPositiveEmbedding preimage).symm
        _ = 𝓕 (state : ContinuousThetaCAPPositiveHilbert) := by
          exact congrArg
            (fun value : ContinuousThetaCAPPositiveHilbert => 𝓕 value)
            hpreimage⟩
  invFun := fun state =>
    ⟨𝓕⁻ (state : ContinuousThetaCAPPositiveHilbert), by
      obtain ⟨preimage, hpreimage⟩ := state.property
      refine ⟨𝓕⁻ preimage, ?_⟩
      change continuousThetaCAPPositiveEmbedding (𝓕⁻ preimage) =
        𝓕⁻ (state : ContinuousThetaCAPPositiveHilbert)
      calc
        continuousThetaCAPPositiveEmbedding (𝓕⁻ preimage) =
            𝓕⁻ (continuousThetaCAPPositiveEmbedding preimage) :=
          (fourierInv_continuousThetaCAPPositiveEmbedding preimage).symm
        _ = 𝓕⁻ (state : ContinuousThetaCAPPositiveHilbert) := by
          exact congrArg
            (fun value : ContinuousThetaCAPPositiveHilbert => 𝓕⁻ value)
            hpreimage⟩
  map_add' := by
    intro left right
    apply Subtype.ext
    exact FourierAdd.fourier_add _ _
  map_smul' := by
    intro scalar state
    apply Subtype.ext
    change 𝓕 (scalar • (state : ContinuousThetaCAPPositiveHilbert)) =
      scalar • 𝓕 (state : ContinuousThetaCAPPositiveHilbert)
    exact FourierSMul.fourier_smul scalar
      (state : ContinuousThetaCAPPositiveHilbert)
  left_inv := by
    intro state
    apply Subtype.ext
    change 𝓕⁻ (𝓕 (state : ContinuousThetaCAPPositiveHilbert)) = state
    exact fourierInv_fourier_eq
      (state : ContinuousThetaCAPPositiveHilbert)
  right_inv := by
    intro state
    apply Subtype.ext
    change 𝓕 (𝓕⁻ (state : ContinuousThetaCAPPositiveHilbert)) = state
    exact fourier_fourierInv_eq
      (state : ContinuousThetaCAPPositiveHilbert)
  norm_map' := by
    intro state
    change ‖𝓕 (state : ContinuousThetaCAPPositiveHilbert)‖ = ‖state‖
    exact MeasureTheory.Lp.norm_fourier_eq
      (state : ContinuousThetaCAPPositiveHilbert)

/-- On the native embedded Schwartz core, the positive Fourier unitary is
exactly the embedded Fourier-transformed Schwartz profile. -/
theorem continuousThetaCAPEmbeddedFourier_coreInclusion
    (state : ContinuousThetaCAPSchwartzCore) :
    continuousThetaCAPEmbeddedFourier
        (continuousThetaCAPEmbeddedCoreInclusion state) =
      continuousThetaCAPEmbeddedCoreInclusion (𝓕 state) := by
  apply Subtype.ext
  change 𝓕 (continuousThetaCAPPositiveEmbedding
      (continuousThetaCAPCoreInclusion state)) =
    continuousThetaCAPPositiveEmbedding
      (continuousThetaCAPCoreInclusion (𝓕 state))
  rw [fourier_continuousThetaCAPPositiveEmbedding]
  congr 1
  exact SchwartzMap.toLp_fourier_eq state

/-- Full positive Fourier normal form of the native unbounded core.  The
left side is the Fourier transform of the differential-plus-CAP generator;
the right side is the positive embedding of its fibrewise Hermitian symbol.
-/
theorem continuousThetaCAPEmbeddedFourier_coreGenerator
    (state : ContinuousThetaCAPSchwartzCore) :
    continuousThetaCAPEmbeddedFourier
        (continuousThetaCAPEmbeddedCoreGenerator state) =
      continuousThetaCAPEmbeddedCoreInclusion
        (continuousThetaCAPFourierSymbol state) := by
  apply Subtype.ext
  change 𝓕 (continuousThetaCAPPositiveEmbedding
      (continuousThetaCAPCoefficientCoreGenerator state)) =
    continuousThetaCAPPositiveEmbedding
      (continuousThetaCAPCoreInclusion
        (continuousThetaCAPFourierSymbol state))
  rw [fourier_continuousThetaCAPPositiveEmbedding,
    fourier_continuousThetaCAPCoefficientCoreGenerator]
  rfl

end

end NativeContinuousThetaCAPFourierCore
end AnalyticEEP
end HatHull
end EEPRH
