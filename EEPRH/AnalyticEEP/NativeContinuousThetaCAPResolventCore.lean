import EEPRH.AnalyticEEP.NativeContinuousThetaCAPFourierCore
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Explicit shifted resolvents on the continuous theta/CAP Fourier core

The Fourier normal form of the native logarithmic-scale operator is the
two-channel Hermitian symbol

`(2 * π * ξ) I + S_CAP`.

This file solves both imaginary shifts of that symbol explicitly.  For
`ε² = 1`, the denominator of `(q I + S_CAP - ε i I)⁻¹` is proved nonzero
for every real `q`; the inverse is then lifted to smooth compactly supported
profiles.  Thus every smooth compactly supported Fourier target has an exact
Schwartz preimage under the shifted symbol.

No Xi zero, critical-line statement, spectral admission hypothesis, or
Riemann-hypothesis premise occurs in the construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaCAPResolventCore

open MeasureTheory FourierTransform
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCAPUnboundedPencil
open NativeContinuousThetaCAPFourierCore
open NativeChiralCAPFiberHilbertLift
open scoped ContDiff ENNReal

noncomputable section

/-- Determinant of the two-channel shifted Fourier symbol. -/
def continuousThetaCAPShiftDenominator (epsilon q : ℝ) : ℂ :=
  let a : ℂ := (q : ℂ) - (epsilon : ℂ) * Complex.I
  1 + a * (a + 3)

/-- Both imaginary shifts are pointwise invertible on every real Fourier
frequency.  This is an elementary two-channel determinant calculation. -/
theorem continuousThetaCAPShiftDenominator_ne_zero
    (epsilon q : ℝ) (hepsilon : epsilon ^ 2 = 1) :
    continuousThetaCAPShiftDenominator epsilon q ≠ 0 := by
  intro hzero
  have him := congrArg Complex.im hzero
  have hre := congrArg Complex.re hzero
  simp [continuousThetaCAPShiftDenominator] at him hre
  have hepsilon0 : epsilon ≠ 0 := by
    intro h
    simp [h] at hepsilon
  have hq : 2 * q + 3 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hepsilon0
    nlinarith [him]
  nlinarith [hre, hepsilon]

/-- The shifted symbol on one coefficient fibre. -/
def continuousThetaCAPShiftedSymbolFiber
    (epsilon frequency : ℝ)
    (state : ContinuousThetaCAPCoefficientFiber) :
    ContinuousThetaCAPCoefficientFiber :=
  continuousThetaCAPMomentumSymbol frequency • state +
    continuousThetaCAPCompanionFiberCLM state -
    ((epsilon : ℂ) * Complex.I) • state

/-- Explicit inverse of `a I + S_CAP` on the two coefficient channels. -/
def continuousThetaCAPCompanionResolventPreimage
    (a d : ℂ)
    (target : ContinuousThetaCAPCoefficientFiber) :
    ContinuousThetaCAPCoefficientFiber :=
  WithLp.toLp 2 ![
    d⁻¹ • (WithLp.ofLp target 1 +
      (a + 3) • WithLp.ofLp target 0),
    d⁻¹ • (a • WithLp.ofLp target 1 -
      WithLp.ofLp target 0)
  ]

/-- The displayed two-channel inverse is exact. -/
theorem continuousThetaCAPCompanionResolvent_identity
    (a d : ℂ) (hd : d ≠ 0)
    (hdef : d = 1 + a * (a + 3))
    (target : ContinuousThetaCAPCoefficientFiber) :
    a • continuousThetaCAPCompanionResolventPreimage a d target +
        continuousThetaCAPCompanionFiberCLM
          (continuousThetaCAPCompanionResolventPreimage a d target) =
      target := by
  subst d
  have hd' : 1 + a * 3 + a ^ 2 ≠ 0 := by
    convert hd using 1 <;> ring
  have hdinv :
      (1 + a * 3 + a ^ 2)⁻¹ * (1 + a * 3 + a ^ 2) = 1 :=
    inv_mul_cancel₀ hd'
  have hcoef :
      a * (1 + a * 3 + a ^ 2)⁻¹ * 3 +
          a ^ 2 * (1 + a * 3 + a ^ 2)⁻¹ +
          (1 + a * 3 + a ^ 2)⁻¹ = 1 := by
    calc
      _ = (1 + a * 3 + a ^ 2)⁻¹ *
          (1 + a * 3 + a ^ 2) := by ring
      _ = 1 := hdinv
  apply PiLp.ext
  intro index
  fin_cases index
  · simp [continuousThetaCAPCompanionResolventPreimage,
      continuousThetaCAPCompanionFiberCLM,
      capFiberCompanionSubstitution]
    calc
      _ = (a * (1 + a * 3 + a ^ 2)⁻¹ * 3 +
              a ^ 2 * (1 + a * 3 + a ^ 2)⁻¹ +
              (1 + a * 3 + a ^ 2)⁻¹) •
            target.ofLp 0 := by module
      _ = target.ofLp 0 := by rw [hcoef]; simp
  · simp [continuousThetaCAPCompanionResolventPreimage,
      continuousThetaCAPCompanionFiberCLM,
      capFiberCompanionSubstitution]
    calc
      _ = (a * (1 + a * 3 + a ^ 2)⁻¹ * 3 +
              a ^ 2 * (1 + a * 3 + a ^ 2)⁻¹ +
              (1 + a * 3 + a ^ 2)⁻¹) •
            target.ofLp 1 := by module
      _ = target.ofLp 1 := by rw [hcoef]; simp

/-- Pointwise inverse of the shifted native Fourier symbol. -/
def continuousThetaCAPResolventPreimageFiber
    (epsilon frequency : ℝ)
    (target : ContinuousThetaCAPCoefficientFiber) :
    ContinuousThetaCAPCoefficientFiber :=
  let q : ℝ := 2 * Real.pi * frequency
  let a : ℂ := (q : ℂ) - (epsilon : ℂ) * Complex.I
  let d : ℂ := continuousThetaCAPShiftDenominator epsilon q
  continuousThetaCAPCompanionResolventPreimage a d target

/-- The pointwise inverse solves the shifted fibre equation. -/
theorem continuousThetaCAPShiftedSymbol_resolventPreimage
    (epsilon frequency : ℝ) (hepsilon : epsilon ^ 2 = 1)
    (target : ContinuousThetaCAPCoefficientFiber) :
    continuousThetaCAPShiftedSymbolFiber epsilon frequency
        (continuousThetaCAPResolventPreimageFiber
          epsilon frequency target) =
      target := by
  rw [show continuousThetaCAPShiftedSymbolFiber epsilon frequency
      (continuousThetaCAPResolventPreimageFiber
        epsilon frequency target) =
      ((continuousThetaCAPMomentumSymbol frequency : ℂ) -
          (epsilon : ℂ) * Complex.I) •
          continuousThetaCAPResolventPreimageFiber
            epsilon frequency target +
        continuousThetaCAPCompanionFiberCLM
          (continuousThetaCAPResolventPreimageFiber
            epsilon frequency target) by
    simp [continuousThetaCAPShiftedSymbolFiber]
    module]
  apply continuousThetaCAPCompanionResolvent_identity
  · exact continuousThetaCAPShiftDenominator_ne_zero epsilon
      (2 * Real.pi * frequency) hepsilon
  · simp [continuousThetaCAPShiftDenominator,
      continuousThetaCAPMomentumSymbol]

/-- The pointwise inverse preserves smoothness. -/
theorem continuousThetaCAPResolventPreimageFiber_contDiff
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1)
    {target : ℝ → ContinuousThetaCAPCoefficientFiber}
    (htarget : ContDiff ℝ ∞ target) :
    ContDiff ℝ ∞
      (fun frequency => continuousThetaCAPResolventPreimageFiber
        epsilon frequency (target frequency)) := by
  let q : ℝ → ℂ := fun frequency =>
    ((2 * Real.pi * frequency : ℝ) : ℂ)
  let a : ℝ → ℂ := fun frequency =>
    q frequency - (epsilon : ℂ) * Complex.I
  let d : ℝ → ℂ := fun frequency =>
    1 + a frequency * (a frequency + 3)
  have hq : ContDiff ℝ ∞ q := by
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)
  have ha : ContDiff ℝ ∞ a := by
    exact hq.sub contDiff_const
  have hd : ContDiff ℝ ∞ d := by
    exact contDiff_const.add (ha.mul (ha.add contDiff_const))
  have hdne : ∀ frequency, d frequency ≠ 0 := by
    intro frequency
    simpa [d, a, q, continuousThetaCAPShiftDenominator] using
      continuousThetaCAPShiftDenominator_ne_zero epsilon
        (2 * Real.pi * frequency) hepsilon
  have hdinv : ContDiff ℝ ∞ (fun frequency =>
      (d frequency)⁻¹) := hd.inv hdne
  apply (contDiff_piLp 2).2
  intro index
  have hcoordinate (i : Fin 2) :
      ContDiff ℝ ∞ (fun frequency => target frequency i) :=
    (contDiff_piLp 2).1 htarget i
  fin_cases index
  · change ContDiff ℝ ∞ (fun frequency =>
      (d frequency)⁻¹ •
        (target frequency 1 +
          (a frequency + 3) • target frequency 0))
    exact hdinv.smul
      ((hcoordinate 1).add
        ((ha.add contDiff_const).smul (hcoordinate 0)))
  · change ContDiff ℝ ∞ (fun frequency =>
      (d frequency)⁻¹ •
        (a frequency • target frequency 1 - target frequency 0))
    exact hdinv.smul
      (ha.smul (hcoordinate 1) |>.sub (hcoordinate 0))

/-- The pointwise inverse does not enlarge support. -/
theorem continuousThetaCAPResolventPreimageFiber_hasCompactSupport
    (epsilon : ℝ)
    {target : ℝ → ContinuousThetaCAPCoefficientFiber}
    (htarget : HasCompactSupport target) :
    HasCompactSupport
      (fun frequency => continuousThetaCAPResolventPreimageFiber
        epsilon frequency (target frequency)) := by
  apply HasCompactSupport.of_support_subset_isCompact htarget
  intro frequency hfrequency
  by_contra htargetSupport
  have hnotSupport : frequency ∉ Function.support target := by
    intro hsupport
    exact htargetSupport (subset_tsupport target hsupport)
  have hzero : target frequency = 0 :=
    Function.notMem_support.mp hnotSupport
  apply hfrequency
  simp [continuousThetaCAPResolventPreimageFiber,
    continuousThetaCAPCompanionResolventPreimage, hzero]

/-- Exact Schwartz preimage of a smooth compactly supported Fourier target. -/
def continuousThetaCAPResolventPreimageSchwartz
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1)
    (target : ℝ → ContinuousThetaCAPCoefficientFiber)
    (hcompact : HasCompactSupport target)
    (hsmooth : ContDiff ℝ ∞ target) :
    ContinuousThetaCAPSchwartzCore :=
  (continuousThetaCAPResolventPreimageFiber_hasCompactSupport
      epsilon hcompact).toSchwartzMap
    (continuousThetaCAPResolventPreimageFiber_contDiff
      epsilon hepsilon hsmooth)

@[simp] theorem continuousThetaCAPResolventPreimageSchwartz_apply
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1)
    (target : ℝ → ContinuousThetaCAPCoefficientFiber)
    (hcompact : HasCompactSupport target)
    (hsmooth : ContDiff ℝ ∞ target)
    (frequency : ℝ) :
    continuousThetaCAPResolventPreimageSchwartz
        epsilon hepsilon target hcompact hsmooth frequency =
      continuousThetaCAPResolventPreimageFiber
        epsilon frequency (target frequency) := rfl

/-- Direct fibrewise symbol, before applying Fourier transform. -/
def continuousThetaCAPDirectFourierSymbol
    (state : ContinuousThetaCAPSchwartzCore) :
    ContinuousThetaCAPSchwartzCore :=
  SchwartzMap.smulLeftCLM ContinuousThetaCAPCoefficientFiber
      continuousThetaCAPMomentumSymbol state +
    continuousThetaCAPSchwartzCompanion state

/-- Shifted direct fibrewise symbol on Schwartz profiles. -/
def continuousThetaCAPShiftedDirectFourierSymbol
    (epsilon : ℝ)
    (state : ContinuousThetaCAPSchwartzCore) :
    ContinuousThetaCAPSchwartzCore :=
  continuousThetaCAPDirectFourierSymbol state -
    ((epsilon : ℂ) * Complex.I) • state

/-- Every smooth compactly supported target has an exact Schwartz preimage
under either shifted direct Fourier symbol. -/
theorem continuousThetaCAPShiftedDirectFourierSymbol_resolvent
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1)
    (target : ℝ → ContinuousThetaCAPCoefficientFiber)
    (hcompact : HasCompactSupport target)
    (hsmooth : ContDiff ℝ ∞ target) :
    continuousThetaCAPShiftedDirectFourierSymbol epsilon
        (continuousThetaCAPResolventPreimageSchwartz
          epsilon hepsilon target hcompact hsmooth) =
      hcompact.toSchwartzMap hsmooth := by
  apply SchwartzMap.ext
  intro frequency
  simp [continuousThetaCAPShiftedDirectFourierSymbol,
    continuousThetaCAPDirectFourierSymbol,
    continuousThetaCAPSchwartzCompanion]
  rw [SchwartzMap.smulLeftCLM_apply
    continuousThetaCAPMomentumSymbol_hasTemperateGrowth]
  change continuousThetaCAPShiftedSymbolFiber epsilon frequency
      (continuousThetaCAPResolventPreimageFiber
        epsilon frequency (target frequency)) = target frequency
  exact continuousThetaCAPShiftedSymbol_resolventPreimage
    epsilon frequency hepsilon (target frequency)

/-! ## Dense shifted core ranges -/

/-- Either imaginary shift of the native coefficient core generator. -/
def continuousThetaCAPCoefficientShiftedCore
    (epsilon : ℝ) :
    ContinuousThetaCAPSchwartzCore →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  continuousThetaCAPCoefficientCoreGenerator -
    ((epsilon : ℂ) * Complex.I) • continuousThetaCAPCoreInclusion

/-- Fourier transform of a shifted coefficient-core value is the direct
shifted fibrewise symbol of the Fourier-transformed Schwartz profile. -/
theorem fourier_continuousThetaCAPCoefficientShiftedCore
    (epsilon : ℝ)
    (state : ContinuousThetaCAPSchwartzCore) :
    𝓕 (continuousThetaCAPCoefficientShiftedCore epsilon state) =
      (continuousThetaCAPShiftedDirectFourierSymbol
        epsilon (𝓕 state)).toLp 2 volume := by
  change 𝓕 (continuousThetaCAPCoefficientCoreGenerator state -
      ((epsilon : ℂ) * Complex.I) •
        continuousThetaCAPCoreInclusion state) = _
  rw [show 𝓕 (continuousThetaCAPCoefficientCoreGenerator state -
        ((epsilon : ℂ) * Complex.I) •
          continuousThetaCAPCoreInclusion state) =
      𝓕 (continuousThetaCAPCoefficientCoreGenerator state) -
        ((epsilon : ℂ) * Complex.I) •
          𝓕 (continuousThetaCAPCoreInclusion state) by
    simp [sub_eq_add_neg],
    fourier_continuousThetaCAPCoefficientCoreGenerator,
    ]
  rw [show 𝓕 (continuousThetaCAPCoreInclusion state) =
      (𝓕 state).toLp 2 volume by
    exact SchwartzMap.toLp_fourier_eq state]
  change (continuousThetaCAPFourierSymbol state).toLp 2 volume -
      ((epsilon : ℂ) * Complex.I) •
        ((𝓕 state).toLp 2 volume) = _
  change (SchwartzMap.toLpCLM ℂ ContinuousThetaCAPCoefficientFiber
        2 volume) (continuousThetaCAPFourierSymbol state) -
      ((epsilon : ℂ) * Complex.I) •
        (SchwartzMap.toLpCLM ℂ ContinuousThetaCAPCoefficientFiber
          2 volume) (𝓕 state) =
    (SchwartzMap.toLpCLM ℂ ContinuousThetaCAPCoefficientFiber
      2 volume)
        (continuousThetaCAPShiftedDirectFourierSymbol epsilon (𝓕 state))
  rw [← map_smul, ← map_sub]
  rfl

/-- Exact preimage, before inverse Fourier transform, for a smooth compactly
supported target. -/
def continuousThetaCAPShiftedCorePreimage
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1)
    (target : ℝ → ContinuousThetaCAPCoefficientFiber)
    (hcompact : HasCompactSupport target)
    (hsmooth : ContDiff ℝ ∞ target) :
    ContinuousThetaCAPSchwartzCore :=
  𝓕⁻ (continuousThetaCAPResolventPreimageSchwartz
    epsilon hepsilon target hcompact hsmooth)

/-- The shifted core followed by Fourier transform hits every smooth
compactly supported target exactly. -/
theorem fourier_continuousThetaCAPCoefficientShiftedCore_preimage
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1)
    (target : ℝ → ContinuousThetaCAPCoefficientFiber)
    (hcompact : HasCompactSupport target)
    (hsmooth : ContDiff ℝ ∞ target) :
    𝓕 (continuousThetaCAPCoefficientShiftedCore epsilon
        (continuousThetaCAPShiftedCorePreimage
          epsilon hepsilon target hcompact hsmooth)) =
      (hcompact.toSchwartzMap hsmooth).toLp 2 volume := by
  rw [fourier_continuousThetaCAPCoefficientShiftedCore]
  change (continuousThetaCAPShiftedDirectFourierSymbol epsilon
      (𝓕 (𝓕⁻ (continuousThetaCAPResolventPreimageSchwartz
        epsilon hepsilon target hcompact hsmooth)))).toLp 2 volume = _
  rw [fourier_fourierInv_eq,
    continuousThetaCAPShiftedDirectFourierSymbol_resolvent]

/-- The Fourier-transformed shifted core has dense range because it contains
the dense class of smooth compactly supported `L²` profiles. -/
theorem denseRange_fourier_continuousThetaCAPCoefficientShiftedCore
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1) :
    DenseRange (fun state : ContinuousThetaCAPSchwartzCore =>
      𝓕 (continuousThetaCAPCoefficientShiftedCore epsilon state)) := by
  apply (MeasureTheory.Lp.dense_hasCompactSupport_contDiff
    (μ := volume) (p := (2 : ℝ≥0∞)) (by simp)).mono
  intro state hstate
  rcases hstate with ⟨target, htarget, hcompact, hsmooth⟩
  let targetMemLp : MemLp target 2 volume :=
    hsmooth.continuous.memLp_of_hasCompactSupport hcompact
  have hstate_eq : state = targetMemLp.toLp := by
    apply Lp.ext (μ := volume)
    exact htarget.trans targetMemLp.coeFn_toLp.symm
  refine ⟨continuousThetaCAPShiftedCorePreimage
    epsilon hepsilon target hcompact hsmooth, ?_⟩
  change 𝓕 (continuousThetaCAPCoefficientShiftedCore epsilon
      (continuousThetaCAPShiftedCorePreimage
        epsilon hepsilon target hcompact hsmooth)) = state
  rw [fourier_continuousThetaCAPCoefficientShiftedCore_preimage]
  rw [hstate_eq]
  apply Lp.ext (μ := volume)
  exact ((hcompact.toSchwartzMap hsmooth).coeFn_toLp 2 volume).trans
    targetMemLp.coeFn_toLp.symm

/-- The shifted coefficient core itself has dense range; Fourier is unitary,
so density of its Fourier image transports back without loss. -/
theorem denseRange_continuousThetaCAPCoefficientShiftedCore
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1) :
    DenseRange (continuousThetaCAPCoefficientShiftedCore epsilon) := by
  have hfourier :=
    denseRange_fourier_continuousThetaCAPCoefficientShiftedCore
      epsilon hepsilon
  have htransport :=
    continuousThetaCAPCoefficientFourier.symm.surjective.denseRange.comp
      hfourier continuousThetaCAPCoefficientFourier.symm.continuous
  have hfunctions :
      (fun state : ContinuousThetaCAPSchwartzCore =>
        continuousThetaCAPCoefficientFourier.symm
          (𝓕 (continuousThetaCAPCoefficientShiftedCore epsilon state))) =
        continuousThetaCAPCoefficientShiftedCore epsilon := by
    funext state
    exact continuousThetaCAPCoefficientFourier.symm_apply_apply _
  change DenseRange (fun state : ContinuousThetaCAPSchwartzCore =>
    continuousThetaCAPCoefficientFourier.symm
      (𝓕 (continuousThetaCAPCoefficientShiftedCore epsilon state))) at htransport
  rw [hfunctions] at htransport
  exact htransport

end

end NativeContinuousThetaCAPResolventCore
end AnalyticEEP
end HatHull
end EEPRH
