import EEPRH.AnalyticEEP.NativeInfiniteFourierDualCarrier
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The native infinite Fourier transform on absolutely summable inputs

The algebraic transform in `NativeInfiniteFourierDualCarrier` is defined on
finitely supported marked-scale inputs.  This module extends its real
Hat-energy sector to an honest `ℓ¹` carrier.

The source is

`ℓ¹(ℤ, Hat.RealEnergySector)`.

The phase value is a pair of native Hat-energy coefficients.  Its two entries
are the cosine and sine channels of the intrinsic phase plane.  The target is
a bounded continuous function from real phase to that two-channel value.

For every absolutely summable input we prove:

* absolute convergence of the defining series at every phase;
* continuity by uniform convergence of the series;
* real linearity;
* the sharp uniform bound `‖Fourier source‖ ≤ ‖source‖`; and
* agreement with the finite-support transform on embedded native-energy
  deltas and, consequently, on all finite native-energy inputs.

No inverse transform, Plancherel identity, `ℓ²` unitarity, or extension to
merely square-summable inputs is claimed.  No complex carrier, Gamma, zeta,
Xi, RH statement, extra postulate, or desired functional equation is imported.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeInfiniteFourierL1Extension

open scoped Classical lp ENNReal
open NativeSpectralParameterPlane
open NativeInfiniteFourierDualCarrier

noncomputable section

/-! ## Source, phase values, and individual summands -/

/-- Absolutely summable native Hat-energy coefficients on integral scales. -/
abbrev InfiniteFourierL1Source :=
  ℓ¹(ℤ, Hat.RealEnergySector)

/--
Two native Hat-energy channels representing the real and phase components of
one Fourier value.
-/
abbrev NativePhaseValue :=
  Hat.RealEnergySector × Hat.RealEnergySector

/-- One scale contribution to the native Fourier series. -/
def l1FourierTerm
    (source : InfiniteFourierL1Source)
    (scale : ℤ)
    (phase : ℝ) :
    NativePhaseValue :=
  (Real.cos (phase * (scale : ℝ)) • source scale,
   Real.sin (phase * (scale : ℝ)) • source scale)

/-- The coefficient norms of an `ℓ¹` source are summable. -/
theorem summable_l1Source_norm
    (source : InfiniteFourierL1Source) :
    Summable
      (fun scale : ℤ => ‖source scale‖) := by
  have hsource :=
    source.property.summable (by norm_num)
  simpa using hsource

/-- The `ℓ¹` norm is the sum of the native coefficient norms. -/
theorem tsum_l1Source_norm
    (source : InfiniteFourierL1Source) :
    (∑' scale : ℤ, ‖source scale‖) =
      ‖source‖ := by
  rw [lp.norm_eq_tsum_rpow
    (p := 1) (by norm_num)]
  simp

/--
Each phase summand is bounded by the norm of its underlying scale
coefficient.
-/
theorem norm_l1FourierTerm_le
    (source : InfiniteFourierL1Source)
    (scale : ℤ)
    (phase : ℝ) :
    ‖l1FourierTerm source scale phase‖ ≤
      ‖source scale‖ := by
  rw [l1FourierTerm, Prod.norm_mk,
    norm_smul, norm_smul,
    Real.norm_eq_abs]
  apply max_le
  · exact
      mul_le_of_le_one_left
        (norm_nonneg _)
        (Real.abs_cos_le_one _)
  · exact
      mul_le_of_le_one_left
        (norm_nonneg _)
        (Real.abs_sin_le_one _)

/-- The norm-majorant series of phase summands is summable. -/
theorem summable_norm_l1FourierTerm
    (source : InfiniteFourierL1Source)
    (phase : ℝ) :
    Summable
      (fun scale : ℤ =>
        ‖l1FourierTerm source scale phase‖) :=
  (summable_l1Source_norm source).of_nonneg_of_le
    (fun _ => norm_nonneg _)
    (fun scale =>
      norm_l1FourierTerm_le
        source scale phase)

/-- The two-channel Fourier series converges absolutely at every phase. -/
theorem summable_l1FourierTerm
    (source : InfiniteFourierL1Source)
    (phase : ℝ) :
    Summable
      (fun scale : ℤ =>
        l1FourierTerm source scale phase) :=
  Summable.of_norm
    (summable_norm_l1FourierTerm
      source phase)

/-! ## The bounded continuous transform -/

/-- Pointwise value of the native `ℓ¹` Fourier transform. -/
def l1FourierFunction
    (source : InfiniteFourierL1Source)
    (phase : ℝ) :
    NativePhaseValue :=
  ∑' scale : ℤ,
    l1FourierTerm source scale phase

/-- Every individual phase summand is continuous in phase. -/
theorem continuous_l1FourierTerm
    (source : InfiniteFourierL1Source)
    (scale : ℤ) :
    Continuous
      (l1FourierTerm source scale) := by
  apply Continuous.prodMk
  · fun_prop
  · fun_prop

/-- The absolutely convergent native Fourier series is continuous in phase. -/
theorem continuous_l1FourierFunction
    (source : InfiniteFourierL1Source) :
    Continuous
      (l1FourierFunction source) := by
  apply continuous_tsum
  · exact continuous_l1FourierTerm source
  · exact summable_l1Source_norm source
  · intro scale phase
    exact norm_l1FourierTerm_le
      source scale phase

/-- Pointwise transform values are uniformly bounded by the source norm. -/
theorem norm_l1FourierFunction_le
    (source : InfiniteFourierL1Source)
    (phase : ℝ) :
    ‖l1FourierFunction source phase‖ ≤
      ‖source‖ := by
  calc
    ‖l1FourierFunction source phase‖
        ≤ ∑' scale : ℤ,
            ‖l1FourierTerm source scale phase‖ :=
      norm_tsum_le_tsum_norm
        (summable_norm_l1FourierTerm
          source phase)
    _ ≤ ∑' scale : ℤ,
          ‖source scale‖ :=
      (summable_norm_l1FourierTerm
        source phase).tsum_le_tsum
          (fun scale =>
            norm_l1FourierTerm_le
              source scale phase)
          (summable_l1Source_norm source)
    _ = ‖source‖ :=
      tsum_l1Source_norm source

/--
The native Fourier transform of an absolutely summable marked-scale state,
as a bounded continuous two-channel phase function.
-/
def l1Fourier
    (source : InfiniteFourierL1Source) :
    BoundedContinuousFunction ℝ
      NativePhaseValue :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (l1FourierFunction source)
    (continuous_l1FourierFunction source)
    ‖source‖
    (norm_l1FourierFunction_le source)

@[simp]
theorem l1Fourier_apply
    (source : InfiniteFourierL1Source)
    (phase : ℝ) :
    l1Fourier source phase =
      l1FourierFunction source phase :=
  rfl

/-- The transform satisfies the sharp uniform norm bound. -/
theorem norm_l1Fourier_le
    (source : InfiniteFourierL1Source) :
    ‖l1Fourier source‖ ≤ ‖source‖ := by
  rw [BoundedContinuousFunction.norm_le
    (norm_nonneg source)]
  exact norm_l1FourierFunction_le source

/-! ## Real linearity -/

/-- Fourier summands respect addition of `ℓ¹` sources. -/
theorem l1FourierTerm_add
    (left right : InfiniteFourierL1Source)
    (scale : ℤ)
    (phase : ℝ) :
    l1FourierTerm (left + right) scale phase =
      l1FourierTerm left scale phase +
        l1FourierTerm right scale phase := by
  apply Prod.ext <;>
    simp [l1FourierTerm, smul_add]

/-- Fourier summands respect real scalar multiplication. -/
theorem l1FourierTerm_smul
    (scalar : ℝ)
    (source : InfiniteFourierL1Source)
    (scale : ℤ)
    (phase : ℝ) :
    l1FourierTerm (scalar • source) scale phase =
      scalar • l1FourierTerm source scale phase := by
  apply Prod.ext
  · change
      Real.cos (phase * (scale : ℝ)) •
          (scalar • source scale) =
        scalar •
          (Real.cos (phase * (scale : ℝ)) •
            source scale)
    exact smul_comm _ _ _
  · change
      Real.sin (phase * (scale : ℝ)) •
          (scalar • source scale) =
        scalar •
          (Real.sin (phase * (scale : ℝ)) •
            source scale)
    exact smul_comm _ _ _

/-- Pointwise transform values are additive. -/
theorem l1FourierFunction_add
    (left right : InfiniteFourierL1Source) :
    l1FourierFunction (left + right) =
      l1FourierFunction left +
        l1FourierFunction right := by
  funext phase
  simp_rw [l1FourierFunction,
    l1FourierTerm_add]
  exact
    (summable_l1FourierTerm
      left phase).tsum_add
        (summable_l1FourierTerm
          right phase)

/-- Pointwise transform values respect real scalar multiplication. -/
theorem l1FourierFunction_smul
    (scalar : ℝ)
    (source : InfiniteFourierL1Source) :
    l1FourierFunction (scalar • source) =
      scalar • l1FourierFunction source := by
  funext phase
  simp_rw [l1FourierFunction,
    l1FourierTerm_smul]
  exact
    (summable_l1FourierTerm
      source phase).tsum_const_smul
        scalar

/-- The native `ℓ¹` Fourier transform is real-linear. -/
def l1FourierLinear :
    InfiniteFourierL1Source →ₗ[ℝ]
      BoundedContinuousFunction ℝ
        NativePhaseValue where
  toFun := l1Fourier
  map_add' left right := by
    apply BoundedContinuousFunction.ext
    intro phase
    exact congrFun
      (l1FourierFunction_add left right)
      phase
  map_smul' scalar source := by
    apply BoundedContinuousFunction.ext
    intro phase
    exact congrFun
      (l1FourierFunction_smul
        scalar source)
      phase

theorem l1Fourier_add
    (left right : InfiniteFourierL1Source) :
    l1Fourier (left + right) =
      l1Fourier left + l1Fourier right :=
  l1FourierLinear.map_add left right

theorem l1Fourier_smul
    (scalar : ℝ)
    (source : InfiniteFourierL1Source) :
    l1Fourier (scalar • source) =
      scalar • l1Fourier source :=
  l1FourierLinear.map_smul scalar source

/-! ## Agreement with finite native-energy inputs -/

/-- Embed a finitely supported native-energy scale state in the `ℓ¹` source. -/
def finiteEnergyToL1
    (source : ℤ →₀ Hat.RealEnergySector) :
    InfiniteFourierL1Source :=
  ⟨fun scale => source scale, by
    apply (memℓp_gen_iff
      (p := 1) (by norm_num)).2
    apply summable_of_ne_finset_zero
      (s := source.support)
    intro scale hscale
    have hzero :
        source scale = 0 := by
      by_contra hne
      exact hscale
        (Finsupp.mem_support_iff.mpr hne)
    simp [hzero]⟩

@[simp]
theorem finiteEnergyToL1_apply
    (source : ℤ →₀ Hat.RealEnergySector)
    (scale : ℤ) :
    finiteEnergyToL1 source scale =
      source scale :=
  rfl

@[simp]
theorem finiteEnergyToL1_zero :
    finiteEnergyToL1
        (0 : ℤ →₀ Hat.RealEnergySector) =
      0 := by
  apply lp.ext
  funext scale
  rfl

@[simp]
theorem finiteEnergyToL1_add
    (left right :
      ℤ →₀ Hat.RealEnergySector) :
    finiteEnergyToL1 (left + right) =
      finiteEnergyToL1 left +
        finiteEnergyToL1 right := by
  apply lp.ext
  funext scale
  rfl

/-- One finite native-energy delta embedded in the `ℓ¹` source. -/
def finiteEnergyDeltaToL1
    (scale : ℤ)
    (amplitude : Hat.RealEnergySector) :
    InfiniteFourierL1Source :=
  finiteEnergyToL1
    (Finsupp.single scale amplitude)

/-- The `ℓ¹` Fourier transform of one delta is its two native phase channels. -/
theorem l1FourierFunction_energyDelta
    (scale : ℤ)
    (amplitude : Hat.RealEnergySector)
    (phase : ℝ) :
    l1FourierFunction
        (finiteEnergyDeltaToL1
          scale amplitude)
        phase =
      (Real.cos (phase * (scale : ℝ)) • amplitude,
       Real.sin (phase * (scale : ℝ)) • amplitude) := by
  rw [l1FourierFunction]
  rw [tsum_eq_single scale]
  · simp [l1FourierTerm,
      finiteEnergyDeltaToL1,
      finiteEnergyToL1]
  · intro other hother
    simp [l1FourierTerm,
      finiteEnergyDeltaToL1,
      finiteEnergyToL1, hother]

/-- Reassemble the two native energy channels in the intrinsic parameter plane. -/
def phaseValueToParameter
    (value : NativePhaseValue) :
    ParameterPlane :=
  ⟨value.1.coeff, value.2.coeff⟩

@[simp]
theorem phaseValueToParameter_add
    (left right : NativePhaseValue) :
    phaseValueToParameter (left + right) =
      phaseValueToParameter left +
        phaseValueToParameter right := by
  rfl

@[simp]
theorem phaseValueToParameter_zero :
    phaseValueToParameter
        (0 : NativePhaseValue) =
      0 := by
  rfl

/-- Native-energy coefficients embedded additively in the parameter plane. -/
def energyToParameterAddHom :
    Hat.RealEnergySector →+
      ParameterPlane where
  toFun := embedMarkedEnergy
  map_zero' := by
    ext <;>
      simp [embedMarkedEnergy,
        hatEmbed]
  map_add' left right := by
    ext <;>
      simp [embedMarkedEnergy,
        hatEmbed]

/-- Coefficientwise embedding of finite native-energy inputs. -/
def finiteEnergyToParameter
    (source :
      ℤ →₀ Hat.RealEnergySector) :
    FiniteMarkedScaleSource :=
  Finsupp.mapRange.addMonoidHom
    energyToParameterAddHom source

@[simp]
theorem finiteEnergyToParameter_zero :
    finiteEnergyToParameter
        (0 : ℤ →₀ Hat.RealEnergySector) =
      0 := by
  exact
    (Finsupp.mapRange.addMonoidHom
      energyToParameterAddHom).map_zero

@[simp]
theorem finiteEnergyToParameter_add
    (left right :
      ℤ →₀ Hat.RealEnergySector) :
    finiteEnergyToParameter (left + right) =
      finiteEnergyToParameter left +
        finiteEnergyToParameter right :=
  map_add
    (Finsupp.mapRange.addMonoidHom
      energyToParameterAddHom)
    left right

@[simp]
theorem finiteEnergyToParameter_single
    (scale : ℤ)
    (amplitude : Hat.RealEnergySector) :
    finiteEnergyToParameter
        (Finsupp.single scale amplitude) =
      markedEnergyDelta scale amplitude := by
  simp [finiteEnergyToParameter,
    markedEnergyDelta,
    energyToParameterAddHom]

/--
On every native-energy delta, the `ℓ¹` extension agrees exactly with the
finite-support Fourier transform after reassembling the two phase channels.
-/
theorem l1Fourier_energyDelta_agrees_finite
    (scale : ℤ)
    (amplitude : Hat.RealEnergySector)
    (phase : ℝ) :
    phaseValueToParameter
        (l1Fourier
          (finiteEnergyDeltaToL1
            scale amplitude)
          phase) =
      infiniteFourier
        (markedEnergyDelta scale amplitude)
        phase := by
  rw [l1Fourier_apply,
    l1FourierFunction_energyDelta,
    infiniteFourier_markedEnergyDelta]
  apply QuadraticAlgebra.ext
  · simp [phaseValueToParameter,
      embedMarkedEnergy,
      infiniteScaleCharacter,
      NativeSpectralParameterPlane.fold,
      Hat.RealEnergySector.coeff_smul,
      hatEmbed, mk4]
    ext <;>
      simp <;> ring
  · simp [phaseValueToParameter,
      embedMarkedEnergy,
      infiniteScaleCharacter,
      NativeSpectralParameterPlane.fold,
      Hat.RealEnergySector.coeff_smul,
      hatEmbed, mk4]
    ext <;>
      simp <;> ring

/--
The `ℓ¹` extension agrees with the finite-support transform on every finite
native-energy marked-scale input.
-/
theorem l1Fourier_finiteEnergy_agrees_finite
    (source : ℤ →₀ Hat.RealEnergySector)
    (phase : ℝ) :
    phaseValueToParameter
        (l1Fourier
          (finiteEnergyToL1 source)
          phase) =
      infiniteFourier
        (finiteEnergyToParameter source)
        phase := by
  induction source using Finsupp.induction with
  | zero =>
      apply QuadraticAlgebra.ext <;>
        simp [l1Fourier_apply,
          l1FourierFunction,
          l1FourierTerm,
          phaseValueToParameter]
  | @single_add scale amplitude source
      hscale hamplitude ih =>
      rw [finiteEnergyToL1_add,
        l1Fourier_add,
        BoundedContinuousFunction.add_apply,
        phaseValueToParameter_add,
        finiteEnergyToParameter_add,
        infiniteFourier_add,
        Pi.add_apply,
        finiteEnergyToParameter_single,
        ih]
      congr 1
      exact
        l1Fourier_energyDelta_agrees_finite
          scale amplitude phase

end

end NativeInfiniteFourierL1Extension
end AnalyticEEP
end HatHull
end EEPRH
