import EEPRH.EEPPrimeProduct
import EEPRH.AnalyticEEP.ClassicalAnalyticLegalHierarchyState

/-!
# Conservative agreement of the native and classical Euler values

This module proves the exact comparison available on the unconditional
Euler half-plane.  A classical spectral point `σ + τ I` is never used as a
chart for decoding a general EEP state.  Instead, its classical Euler value
is inserted by the faithful map

`ℂ → PhaseScalar → legal Hat hierarchy`.

On `1 < σ`, that inserted value equals the native spectral Dirichlet value
already constructed from the EEP inverse-power arithmetic.  Consequently
the pointwise classical `riemannZeta` value and the native Euler value give
the same finite legal representatives and the same completed legal Hat
hierarchy state.

The result is deliberately restricted to `1 < σ`.  It proves no analytic
continuation, functional equation, `Xi` identification, critical-line
statement, or Riemann-hypothesis conclusion.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeClassicalEulerAgreement

open scoped Topology
open Complex Filter Topology
open NativeSpectralEulerHalfPlane
open NativePositiveRealEuler
open NativeEulerLegalHierarchyState
open ClassicalAnalyticLegalHierarchyState

noncomputable section

/-- The classical spectral point corresponding to the native pair `(σ, τ)`. -/
def classicalSpectralPoint
    (σ τ : ℝ) : ℂ :=
  (σ : ℂ) + (τ : ℂ) * I

@[simp]
theorem classicalSpectralPoint_re
    (σ τ : ℝ) :
    (classicalSpectralPoint σ τ).re = σ := by
  simp [classicalSpectralPoint]

@[simp]
theorem classicalSpectralPoint_im
    (σ τ : ℝ) :
    (classicalSpectralPoint σ τ).im = τ := by
  simp [classicalSpectralPoint]

/--
The faithful classical-to-phase insertion is continuous.  This is only used
to carry a convergent classical series into the native phase carrier.
-/
theorem continuous_complexToNativePhase :
    Continuous complexToNativePhase := by
  rw [show
      complexToNativePhase =
        fun value : ℂ =>
          phaseMk value.re value.im by
    funext value
    rfl]
  have hp :
      Continuous
        (fun value : ℂ =>
          WithLp.toLp 1 (value.re, value.im)) :=
    (WithLp.prod_continuous_toLp 1 ℝ ℝ).comp
      (Complex.continuous_re.prodMk
        Complex.continuous_im)
  have h :=
    phaseIsometryEquivPair.symm.continuous.comp hp
  convert h using 1
  funext value
  rfl

/--
For every natural number, the classical inverse power at `σ + τ I` enters
the native phase carrier as the intrinsic spectral inverse-power term.
-/
theorem complexToNativePhase_cpow_neg_spectralPoint
    {σ τ : ℝ}
    (hσ : 1 < σ)
    (value : ℕ) :
    complexToNativePhase
        ((value : ℂ) ^
          (-classicalSpectralPoint σ τ)) =
      spectralPowerTerm σ τ value := by
  rcases eq_or_ne value 0 with rfl | hvalue
  · have hpoint :
        classicalSpectralPoint σ τ ≠ 0 := by
      intro hzero
      have hre := congrArg Complex.re hzero
      simp only [classicalSpectralPoint_re,
        Complex.zero_re] at hre
      linarith
    simp [spectralPowerTerm, hpoint]
  · have hvalueR : (0 : ℝ) < value := by
      exact_mod_cast Nat.pos_of_ne_zero hvalue
    have hvalueC : (value : ℂ) ≠ 0 := by
      exact_mod_cast hvalue
    have hlogRe :
        (Complex.log (value : ℂ)).re =
          Real.log value :=
      Complex.log_ofReal_re _
    have hlogIm :
        (Complex.log (value : ℂ)).im = 0 := by
      rw [Complex.log_im,
        ← Complex.ofReal_natCast]
      exact
        Complex.arg_ofReal_of_nonneg
          (Nat.cast_nonneg value)
    rw [Complex.cpow_def_of_ne_zero hvalueC]
    rw [complexToNativePhase_apply]
    simp only [spectralPowerTerm, if_neg hvalue]
    apply phaseToRaw.injective
    apply QuadraticAlgebra.ext
    · change
        (Complex.exp
            (Complex.log (value : ℂ) *
              (-classicalSpectralPoint σ τ))).re =
          realPowerTerm σ value *
            Real.cos (τ * Real.log value)
      rw [Complex.exp_re]
      simp [classicalSpectralPoint, hlogRe, hlogIm,
        realPowerTerm, Real.rpow_def_of_pos hvalueR,
        Real.exp_neg]
      ring
    · change
        (Complex.exp
            (Complex.log (value : ℂ) *
              (-classicalSpectralPoint σ τ))).im =
          -(realPowerTerm σ value *
            Real.sin (τ * Real.log value))
      rw [Complex.exp_im]
      simp [classicalSpectralPoint, hlogRe, hlogIm,
        realPowerTerm, Real.rpow_def_of_pos hvalueR,
        Real.exp_neg, Real.sin_neg]
      ring

/-! ## Equality of the completed Dirichlet values on `σ > 1` -/

/--
On the unconditional Euler half-plane, the faithfully inserted classical
zeta value is exactly the native spectral EEP Dirichlet value.
-/
theorem complexToNativePhase_riemannZeta_eq_spectralAllNaturalValue
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    complexToNativePhase
        (riemannZeta (classicalSpectralPoint σ τ)) =
      spectralAllNaturalValue σ τ := by
  have hs :
      1 <
        (classicalSpectralPoint σ τ).re := by
    simpa using hσ
  have hclassical :
      HasSum
        (fun value : ℕ =>
          (value : ℂ) ^
            (-classicalSpectralPoint σ τ))
        (riemannZeta
          (classicalSpectralPoint σ τ)) := by
    have hsum :=
      (summable_riemannZetaSummand hs).of_norm.hasSum
    rw [tsum_riemannZetaSummand hs] at hsum
    simpa [riemannZetaSummandHom] using hsum
  have hmapped :=
    hclassical.map
      complexToNativePhase.toAddMonoidHom
      continuous_complexToNativePhase
  have hmapped' :
      HasSum
        (spectralPowerTerm σ τ)
        (complexToNativePhase
          (riemannZeta
            (classicalSpectralPoint σ τ))) := by
    exact hmapped.congr_fun
      (fun value =>
        (complexToNativePhase_cpow_neg_spectralPoint
          hσ value).symm)
  have hnative :
      HasSum
        (spectralPowerTerm σ τ)
        (spectralAllNaturalValue σ τ) := by
    simpa only [spectralAllNaturalValue] using
      (spectralPowerTerm_summable
        (τ := τ) hσ).hasSum
  exact hmapped'.unique hnative

/-! ## Equality of the legal Hat hierarchy states -/

/-- Classical `ζ(σ + τ I)` inserted as a full legal Hat hierarchy state. -/
def classicalZetaLegalHierarchy
    (σ τ : ℝ) :
    CompletedLegalPhaseHierarchy :=
  classicalValueLegalHierarchy
    (riemannZeta
      (classicalSpectralPoint σ τ))

/--
On `σ > 1`, the classical and native constructions give the very same
all-level legal Hat hierarchy package.
-/
theorem classicalZetaLegalHierarchy_eq_native
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    classicalZetaLegalHierarchy σ τ =
      spectralEulerLegalHierarchy σ τ := by
  unfold classicalZetaLegalHierarchy
  unfold classicalValueLegalHierarchy
  unfold spectralEulerLegalHierarchy
  rw [complexToNativePhase_riemannZeta_eq_spectralAllNaturalValue hσ]

/-- Exact equality of the finite legal representatives at every level. -/
theorem classicalZetaAtLevel_eq_spectralEulerState
    {σ τ : ℝ}
    (hσ : 1 < σ)
    (level : ℕ) :
    classicalValueAtLevel level
        (riemannZeta
          (classicalSpectralPoint σ τ)) =
      spectralEulerStateAtLevel level σ τ := by
  unfold classicalValueAtLevel
  unfold spectralEulerStateAtLevel
  rw [complexToNativePhase_riemannZeta_eq_spectralAllNaturalValue hσ]

/-- Exact equality of the completed legal hierarchy states. -/
theorem completedClassicalZeta_eq_completedSpectralEulerState
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    completedClassicalValue
        (riemannZeta
          (classicalSpectralPoint σ τ)) =
      completedSpectralEulerState σ τ := by
  unfold completedClassicalValue
  unfold completedSpectralEulerState
  rw [complexToNativePhase_riemannZeta_eq_spectralAllNaturalValue hσ]

/-- Root evaluation reads the faithfully inserted classical zeta value. -/
theorem evaluateRootPhase_classicalZeta
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    evaluateRootPhase
        (classicalValueAtLevel 0
          (riemannZeta
            (classicalSpectralPoint σ τ))) =
      spectralAllNaturalValue σ τ := by
  rw [evaluateRootPhase_classicalValue,
    complexToNativePhase_riemannZeta_eq_spectralAllNaturalValue
      hσ]

/-- The completed classical-value realization is nonzero on `σ > 1`. -/
theorem completedClassicalZeta_ne_zero
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    completedClassicalValue
        (riemannZeta
          (classicalSpectralPoint σ τ)) ≠ 0 := by
  rw [
    completedClassicalZeta_eq_completedSpectralEulerState
      hσ]
  exact completedSpectralEulerState_ne_zero hσ

/-! ## Classical finite Euler products converge inside the legal carrier -/

/-- A classical finite Hat Euler cascade, inserted into the legal completion. -/
def completedClassicalPrimeFoldState
    (cutoff : ℕ)
    (σ τ : ℝ) :
    CompletedPhaseHierarchyState :=
  completedClassicalValue
    ((Hat.primeFold cutoff
      (classicalSpectralPoint σ τ)).coeff.re)

/-- The classical-value insertion into the legal completion is continuous. -/
theorem continuous_completedClassicalValue :
    Continuous completedClassicalValue := by
  exact
    continuous_phaseCompletedState.comp
      continuous_complexToNativePhase

/--
The exact finite classical Hat Fold cascades converge, after faithful
insertion, to the same completed legal Hat state as the native Euler series.
-/
theorem completedClassicalPrimeFoldState_tendsto_native
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    Tendsto
      (fun cutoff : ℕ =>
        completedClassicalPrimeFoldState
          cutoff σ τ)
      atTop
      (𝓝
        (completedSpectralEulerState σ τ)) := by
  have hs :
      1 <
        (classicalSpectralPoint σ τ).re := by
    simpa using hσ
  have hclassical :=
    Hat.primeFold_tendsto_riemannZeta hs
  have hmapped :=
    (continuous_completedClassicalValue.tendsto
      (riemannZeta
        (classicalSpectralPoint σ τ))).comp
      hclassical
  rw [
    completedClassicalZeta_eq_completedSpectralEulerState
      hσ] at hmapped
  change
    Tendsto
      (completedClassicalValue ∘
        fun cutoff : ℕ =>
          (Hat.primeFold cutoff
            (classicalSpectralPoint σ τ)).coeff.re)
      atTop
      (𝓝 (completedSpectralEulerState σ τ))
  exact hmapped

/-!
The whole comparison in one theorem: exact native value equality, exact
all-level legal hierarchy equality, nonvanishing of the completed state, and
convergence of the inserted finite classical Hat Fold cascades.
-/
theorem conservativeEulerAgreement_on_halfPlane
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    complexToNativePhase
          (riemannZeta
            (classicalSpectralPoint σ τ)) =
        spectralAllNaturalValue σ τ ∧
      classicalZetaLegalHierarchy σ τ =
        spectralEulerLegalHierarchy σ τ ∧
      completedClassicalValue
          (riemannZeta
            (classicalSpectralPoint σ τ)) ≠ 0 ∧
      Tendsto
        (fun cutoff : ℕ =>
          completedClassicalPrimeFoldState
            cutoff σ τ)
        atTop
        (𝓝
          (completedSpectralEulerState σ τ)) := by
  exact
    ⟨complexToNativePhase_riemannZeta_eq_spectralAllNaturalValue
        hσ,
      classicalZetaLegalHierarchy_eq_native hσ,
      completedClassicalZeta_ne_zero hσ,
      completedClassicalPrimeFoldState_tendsto_native hσ⟩

/-!
## Exact boundary

The comparison above is one-way and conservative: classical values enter the
native phase carrier and then genuine legal Hat hierarchy states.  No map
from arbitrary EEP states back to `ℂ` is defined.  The proof uses only the
classical Dirichlet/Euler theorem on `σ > 1`; it supplies no continuation,
functional equation, completed `Xi`, or critical-line theorem.
-/

end

end NativeClassicalEulerAgreement
end AnalyticEEP
end HatHull
end EEPRH
