import EEPRH.AnalyticEEP.NativeInfiniteFourierL1Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Parseval energy for the native two-channel Fourier carrier

This module proves the finite-support Parseval identity for the real
two-channel infinite Hat Fourier transform.  Both channels remain in
`Hat.RealEnergySector`; no complex carrier is used.

The final theorem states that the normalized integral of the two-channel
phase energy over one full period equals the sum of the source coefficient
energies.  It is also stated directly for the `ℓ¹` Fourier transform on the
embedded finite-support subspace.

This is the exact dense algebraic core of a Plancherel theorem.  The present
module does not complete the analytic extension to every merely
square-summable source, construct the corresponding `L²` isometric
equivalence, or prove inverse-transform convergence on that completed
carrier.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeInfiniteFourierParseval

open scoped Classical Interval
open NativeInfiniteFourierL1Extension
open NativeInfiniteFourierL1Inversion

noncomputable section

/--
Pair one native two-channel phase value with the cosine and sine channels at
an integral marked scale.
-/
def parsevalRecoveryKernel
    (scale : ℤ)
    (phase : ℝ)
    (value : NativePhaseValue) :
    Hat.RealEnergySector :=
  Real.cos (phase * (scale : ℝ)) • value.1 +
    Real.sin (phase * (scale : ℝ)) • value.2

theorem parsevalRecoveryKernel_eq_recoveryKernel
    (scale : ℤ)
    (phase : ℝ)
    (value : NativePhaseValue) :
    parsevalRecoveryKernel scale phase value =
      recoveryKernel scale phase value :=
  rfl

/-! ## Integral orthogonality of the intrinsic scale characters -/

/-- The real two-channel overlap kernel of two marked integral scales. -/
def scaleOverlap
    (left right : ℤ)
    (phase : ℝ) : ℝ :=
  Real.cos (phase * (left : ℝ)) *
      Real.cos (phase * (right : ℝ)) +
    Real.sin (phase * (left : ℝ)) *
      Real.sin (phase * (right : ℝ))

/-- The two real channels combine into the difference character. -/
theorem scaleOverlap_eq_cos_sub
    (left right : ℤ)
    (phase : ℝ) :
    scaleOverlap left right phase =
      Real.cos (phase * ((left - right : ℤ) : ℝ)) := by
  rw [scaleOverlap, ← Real.cos_sub]
  congr 1
  push_cast
  ring

/-- Integral of one nonzero integral-frequency character over one period. -/
theorem integral_cos_int_mul
    (frequency : ℤ)
    (hfrequency : frequency ≠ 0) :
    (∫ phase : ℝ in 0..2 * Real.pi,
        Real.cos
          (phase * (frequency : ℝ))) = 0 := by
  have hfrequencyReal :
      (frequency : ℝ) ≠ 0 := by
    exact_mod_cast hfrequency
  have hderiv :
      ∀ phase : ℝ,
        HasDerivAt
          (fun x : ℝ =>
            Real.sin
                (x * (frequency : ℝ)) /
              (frequency : ℝ))
          (Real.cos
            (phase * (frequency : ℝ)))
          phase := by
    intro phase
    simpa [hfrequencyReal] using
      (((Real.hasDerivAt_sin
          (phase * (frequency : ℝ))).comp
        phase
        ((hasDerivAt_id phase).mul_const
          (frequency : ℝ))).div_const
        (frequency : ℝ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun phase _ => hderiv phase)
    ((by
      fun_prop :
      Continuous
        (fun phase : ℝ =>
          Real.cos
            (phase * (frequency : ℝ)))).intervalIntegrable
        0 (2 * Real.pi))]
  rw [show
      Real.sin (2 * Real.pi *
          (frequency : ℝ)) =
        Real.sin
          (((2 * frequency : ℤ) : ℝ) *
            Real.pi) by
      congr 1
      push_cast
      ring]
  rw [Real.sin_int_mul_pi]
  simp

/-- Orthogonality of distinct integral marked scales over one period. -/
theorem integral_scaleOverlap
    (left right : ℤ) :
    (∫ phase : ℝ in 0..2 * Real.pi,
        scaleOverlap left right phase) =
      if left = right then
        2 * Real.pi
      else 0 := by
  by_cases h : left = right
  · subst right
    simp [scaleOverlap_eq_cos_sub]
  · rw [if_neg h]
    simp_rw [scaleOverlap_eq_cos_sub]
    exact integral_cos_int_mul
      (left - right) (sub_ne_zero.mpr h)

/-! ## Native finite energy and its phase transform -/

/-- Intrinsic energy of one two-channel phase value. -/
def phaseEnergy
    (value : NativePhaseValue) : ℝ :=
  inner ℝ value.1 value.1 +
    inner ℝ value.2 value.2

/-- Total intrinsic energy of one finitely supported marked-scale state. -/
def finiteSourceEnergy
    (source : ℤ →₀ Hat.RealEnergySector) : ℝ :=
  source.sum fun _ amplitude =>
    inner ℝ amplitude amplitude

/-- The finite two-channel transform written as an actual finite sum. -/
def finiteFourierValue
    (source : ℤ →₀ Hat.RealEnergySector)
    (phase : ℝ) :
    NativePhaseValue :=
  source.sum fun scale amplitude =>
    (Real.cos (phase * (scale : ℝ)) • amplitude,
     Real.sin (phase * (scale : ℝ)) • amplitude)

@[simp]
theorem finiteFourierValue_add
    (left right : ℤ →₀ Hat.RealEnergySector)
    (phase : ℝ) :
    finiteFourierValue (left + right) phase =
      finiteFourierValue left phase +
        finiteFourierValue right phase := by
  rw [finiteFourierValue,
    Finsupp.sum_add_index]
  · rfl
  · intro scale hscale
    simp
  · intro scale hscale first second
    simp [smul_add]

/--
On finite inputs, the absolutely summable transform is exactly the explicit
finite two-channel sum.
-/
theorem l1FourierFunction_finiteEnergyToL1
    (source : ℤ →₀ Hat.RealEnergySector)
    (phase : ℝ) :
    l1FourierFunction
        (finiteEnergyToL1 source) phase =
      finiteFourierValue source phase := by
  induction source using Finsupp.induction with
  | zero =>
      simp [finiteFourierValue,
        l1FourierFunction,
        l1FourierTerm]
  | @single_add scale amplitude source
      hscale hamplitude ih =>
      rw [finiteEnergyToL1_add,
        l1FourierFunction_add,
        Pi.add_apply,
        ih,
        finiteFourierValue_add]
      rw [show
        l1FourierFunction
            (finiteEnergyToL1
              (Finsupp.single scale amplitude))
            phase =
          (Real.cos (phase * (scale : ℝ)) • amplitude,
           Real.sin (phase * (scale : ℝ)) • amplitude) by
        simpa [finiteEnergyDeltaToL1] using
          l1FourierFunction_energyDelta
            scale amplitude phase]
      simp [finiteFourierValue]

/-- The explicit finite two-channel transform is continuous in phase. -/
theorem continuous_finiteFourierValue
    (source : ℤ →₀ Hat.RealEnergySector) :
    Continuous
      (finiteFourierValue source) := by
  have heq :
      finiteFourierValue source =
        l1FourierFunction
          (finiteEnergyToL1 source) := by
    funext phase
    exact
      (l1FourierFunction_finiteEnergyToL1
        source phase).symm
  rw [heq]
  exact
    continuous_l1FourierFunction
      (finiteEnergyToL1 source)

/-- Every finite recovery pairing is continuous over the phase line. -/
theorem continuous_inner_parsevalRecoveryKernel_finite
    (source : ℤ →₀ Hat.RealEnergySector)
    (scale : ℤ)
    (amplitude : Hat.RealEnergySector) :
    Continuous
      (fun phase : ℝ =>
        inner ℝ amplitude
          (parsevalRecoveryKernel scale phase
            (finiteFourierValue source phase))) := by
  have hfourier :
      Continuous
        (finiteFourierValue source) :=
    continuous_finiteFourierValue source
  have hcos :
      Continuous
        (fun phase : ℝ =>
          Real.cos
            (phase * (scale : ℝ))) := by
    fun_prop
  have hsin :
      Continuous
        (fun phase : ℝ =>
          Real.sin
            (phase * (scale : ℝ))) := by
    fun_prop
  have hrecovery :
      Continuous
        (fun phase : ℝ =>
          parsevalRecoveryKernel scale phase
            (finiteFourierValue source phase)) := by
    simp only [parsevalRecoveryKernel]
    exact
      (hcos.smul hfourier.fst).add
        (hsin.smul hfourier.snd)
  exact
    (innerSL ℝ amplitude).continuous.comp
      hrecovery

/--
The finite recovery ledger is pointwise equal to the energy in the two phase
channels.
-/
theorem finite_sum_inner_recoveryKernel
    (source : ℤ →₀ Hat.RealEnergySector)
    (phase : ℝ) :
    source.sum
        (fun scale amplitude =>
          inner ℝ amplitude
            (parsevalRecoveryKernel scale phase
              (finiteFourierValue source phase))) =
      phaseEnergy
        (finiteFourierValue source phase) := by
  simp only [parsevalRecoveryKernel,
    inner_add_right,
    inner_smul_right]
  rw [Finsupp.sum_add]
  have hcos :
      source.sum
          (fun scale amplitude =>
            Real.cos (phase * (scale : ℝ)) *
              inner ℝ amplitude
                (finiteFourierValue source phase).1) =
        inner ℝ
          (source.sum
            (fun scale amplitude =>
              Real.cos
                  (phase * (scale : ℝ)) •
                amplitude))
          (finiteFourierValue source phase).1 := by
    rw [Finsupp.sum_inner]
    simp [Hat.RealEnergySector.inner_eq_tracePair,
      Hat.RealEnergySector.coeff_smul,
      Hat.tracePair_smul_left]
  have hsin :
      source.sum
          (fun scale amplitude =>
            Real.sin (phase * (scale : ℝ)) *
              inner ℝ amplitude
                (finiteFourierValue source phase).2) =
        inner ℝ
          (source.sum
            (fun scale amplitude =>
              Real.sin
                  (phase * (scale : ℝ)) •
                amplitude))
          (finiteFourierValue source phase).2 := by
    rw [Finsupp.sum_inner]
    simp [Hat.RealEnergySector.inner_eq_tracePair,
      Hat.RealEnergySector.coeff_smul,
      Hat.tracePair_smul_left]
  have hfirst :
      (finiteFourierValue source phase).1 =
        source.sum
          (fun scale amplitude =>
            Real.cos
                (phase * (scale : ℝ)) •
              amplitude) := by
    rw [finiteFourierValue, Finsupp.sum]
    rw [Prod.fst_sum]
    rw [Finsupp.sum]
  have hsecond :
      (finiteFourierValue source phase).2 =
        source.sum
          (fun scale amplitude =>
            Real.sin
                (phase * (scale : ℝ)) •
              amplitude) := by
    rw [finiteFourierValue, Finsupp.sum]
    rw [Prod.snd_sum]
    rw [Finsupp.sum]
  rw [hcos, hsin]
  rw [← hfirst, ← hsecond, phaseEnergy]

/-! ## Exact period energy -/

/--
Pairing one finite source coefficient against its complete phase transform
recovers the same coefficient, before period normalization.
-/
theorem integral_inner_parsevalRecoveryKernel_finite
    (source : ℤ →₀ Hat.RealEnergySector)
    (scale : ℤ)
    (amplitude : Hat.RealEnergySector) :
    (∫ phase : ℝ in 0..2 * Real.pi,
      inner ℝ amplitude
        (parsevalRecoveryKernel scale phase
          (finiteFourierValue source phase))) =
      inner ℝ amplitude
        ((2 * Real.pi) • source scale) := by
  simp_rw [parsevalRecoveryKernel_eq_recoveryKernel,
    ← l1FourierFunction_finiteEnergyToL1
      source]
  have hintegrable :
      IntervalIntegrable
        (fun phase : ℝ =>
          recoveryKernel scale phase
            (l1FourierFunction
              (finiteEnergyToL1 source) phase))
        MeasureTheory.volume 0
          (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    simp only [recoveryKernel]
    have hfourier :
        Continuous
          (l1FourierFunction
            (finiteEnergyToL1 source)) :=
      continuous_l1FourierFunction
        (finiteEnergyToL1 source)
    have hcos :
        Continuous
          (fun phase : ℝ =>
            Real.cos
              (phase * (scale : ℝ))) := by
      fun_prop
    have hsin :
        Continuous
          (fun phase : ℝ =>
            Real.sin
              (phase * (scale : ℝ))) := by
      fun_prop
    exact
      (hcos.smul hfourier.fst).add
        (hsin.smul hfourier.snd)
  change
    (∫ phase : ℝ in 0..2 * Real.pi,
      (innerSL ℝ amplitude)
        (recoveryKernel scale phase
          (l1FourierFunction
            (finiteEnergyToL1 source) phase))) =
      (innerSL ℝ amplitude)
        ((2 * Real.pi) • source scale)
  rw [(innerSL ℝ amplitude).intervalIntegral_comp_comm
    hintegrable]
  rw [integral_recoveryKernel_l1FourierFunction]
  rfl

/--
Unnormalized Parseval identity: integrating one full native phase period
multiplies the finite marked-scale energy by the period length.
-/
theorem integral_phaseEnergy_finiteFourierValue
    (source : ℤ →₀ Hat.RealEnergySector) :
    (∫ phase : ℝ in 0..2 * Real.pi,
      phaseEnergy
        (finiteFourierValue source phase)) =
      (2 * Real.pi) *
        finiteSourceEnergy source := by
  calc
    (∫ phase : ℝ in 0..2 * Real.pi,
      phaseEnergy
        (finiteFourierValue source phase)) =
        ∫ phase : ℝ in 0..2 * Real.pi,
          source.sum
            (fun scale amplitude =>
              inner ℝ amplitude
                (parsevalRecoveryKernel
                  scale phase
                  (finiteFourierValue
                    source phase))) := by
      apply intervalIntegral.integral_congr
      intro phase hphase
      exact
        (finite_sum_inner_recoveryKernel
          source phase).symm
    _ = source.sum
          (fun scale amplitude =>
            ∫ phase : ℝ in 0..2 * Real.pi,
              inner ℝ amplitude
                (parsevalRecoveryKernel
                  scale phase
                  (finiteFourierValue
                    source phase))) := by
      rw [Finsupp.sum]
      exact
        intervalIntegral.integral_finsetSum
          (fun scale hscale =>
            (continuous_inner_parsevalRecoveryKernel_finite
              source scale (source scale)).intervalIntegrable
              0 (2 * Real.pi))
    _ = source.sum
          (fun scale amplitude =>
            inner ℝ amplitude
              ((2 * Real.pi) • source scale)) := by
      rw [Finsupp.sum, Finsupp.sum]
      apply Finset.sum_congr rfl
      intro scale hscale
      exact
        integral_inner_parsevalRecoveryKernel_finite
          source scale (source scale)
    _ = (2 * Real.pi) *
          finiteSourceEnergy source := by
      rw [finiteSourceEnergy]
      simp only [inner_smul_right]
      rw [Finsupp.sum, Finsupp.sum,
        Finset.mul_sum]

/-- Native finite source energy is the sum of the squared Hilbert norms. -/
theorem finiteSourceEnergy_eq_sum_norm_sq
    (source : ℤ →₀ Hat.RealEnergySector) :
    finiteSourceEnergy source =
      source.sum fun _ amplitude =>
        ‖amplitude‖ ^ 2 := by
  rw [finiteSourceEnergy]
  apply Finsupp.sum_congr
  intro scale hscale
  exact
    real_inner_self_eq_norm_sq
      (source scale)

/--
Normalized finite-support Parseval identity for the native real two-channel
Hat Fourier transform.
-/
theorem normalized_parseval_finiteFourierValue
    (source : ℤ →₀ Hat.RealEnergySector) :
    (2 * Real.pi)⁻¹ *
        (∫ phase : ℝ in 0..2 * Real.pi,
          phaseEnergy
            (finiteFourierValue source phase)) =
      finiteSourceEnergy source := by
  rw [integral_phaseEnergy_finiteFourierValue]
  rw [inv_mul_eq_iff_eq_mul₀
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/--
The same normalized Parseval law stated directly for the convergent `ℓ¹`
transform on an embedded finite native-energy source.
-/
theorem normalized_parseval_l1Fourier_finiteEnergy
    (source : ℤ →₀ Hat.RealEnergySector) :
    (2 * Real.pi)⁻¹ *
        (∫ phase : ℝ in 0..2 * Real.pi,
          phaseEnergy
            (l1FourierFunction
              (finiteEnergyToL1 source)
              phase)) =
      finiteSourceEnergy source := by
  simp_rw [l1FourierFunction_finiteEnergyToL1]
  exact
    normalized_parseval_finiteFourierValue
      source

end

end NativeInfiniteFourierParseval
end AnalyticEEP
end HatHull
end EEPRH
