import EEPRH.AnalyticEEP.NativeParameterizedDeterminantFamily
import EEPRH.AnalyticEEP.NativeSpectralEulerNonvanishing

/-!
# Native Euler determinant profile on the unconditional half-plane

This module couples two previously independent native constructions:

* the intrinsic spectral Euler value in the EEP phase carrier on `σ > 1`;
* the self-dual, scale-decaying marked-Hat determinant blocks.

At a spectral point `s = (σ, τ)`, the Euler amplitude is the native phase
norm of the all-natural Euler value.  The local marked-scale factor is

`1 + ‖E(s)‖² * selfDualScaleWeight scale²`.

The coupling is non-circular: `E(s)` was constructed as an absolutely
convergent native Dirichlet/Euler object before the determinant family was
introduced.  We prove continuity of `E` by a native Dirichlet-series
M-test, uniform convergence of the determinant products on every compact
subset of `σ > 1`, and strict positivity/nonvanishing there.

No Mathlib complex scalar, classical Gamma, zeta, Xi, analytic continuation,
functional equation, or RH statement is imported or used.  This module also
does not identify the product with a library Fredholm determinant.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerDeterminantProfile

open scoped BigOperators Classical Topology
open Filter Set
open NativePositiveRealEuler
open NativeSpectralEulerHalfPlane
open NativeSpectralEulerNonvanishing
open NativeScaleDecayingTransferLimit
open NativeFredholmDeterminantBridge
open NativeParameterizedDeterminantFamily

noncomputable section

/-! ## The native spectral domain and Euler amplitude -/

/-- Real two-coordinate chart used only to index the native EEP phase value. -/
abbrev SpectralPoint := ℝ × ℝ

/-- The unconditional native Euler half-plane. -/
def EulerHalfPlane : Set SpectralPoint :=
  {point | 1 < point.1}

/-- A closed sub-half-plane, used for uniform Dirichlet majorants. -/
def ClosedEulerHalfPlane (σ₀ : ℝ) : Set SpectralPoint :=
  {point | σ₀ ≤ point.1}

/--
The intrinsic Euler amplitude.  The norm is the faithful `ℓ¹` norm on the
native two-coordinate phase carrier.
-/
def spectralEulerAmplitude
    (point : SpectralPoint) : ℝ :=
  ‖spectralAllNaturalValue point.1 point.2‖

/-! ## Continuity of the native spectral Euler value -/

/-- Every fixed native inverse-power term varies continuously in `(σ, τ)`. -/
theorem continuous_spectralPowerTerm
    (value : ℕ) :
    Continuous
      (fun point : SpectralPoint =>
        spectralPowerTerm point.1 point.2 value) := by
  rcases eq_or_ne value 0 with rfl | hvalue
  · simpa [spectralPowerTerm] using
      (continuous_const :
        Continuous (fun _ : SpectralPoint => (0 : PhaseScalar)))
  · have hmag :
        Continuous
          (fun point : SpectralPoint =>
            realPowerTerm point.1 value) := by
      unfold realPowerTerm
      exact
        ((Real.continuous_const_rpow
              (Nat.cast_ne_zero.mpr hvalue)).comp
            continuous_fst).inv₀
          (fun _ => ne_of_gt
            (Real.rpow_pos_of_pos
              (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hvalue)) _))
    have hangle :
        Continuous
          (fun point : SpectralPoint =>
            point.2 * Real.log value) :=
      continuous_snd.mul continuous_const
    have hre :
        Continuous
          (fun point : SpectralPoint =>
            realPowerTerm point.1 value *
              Real.cos (point.2 * Real.log value)) :=
      hmag.mul (Real.continuous_cos.comp hangle)
    have him :
        Continuous
          (fun point : SpectralPoint =>
            -(realPowerTerm point.1 value *
              Real.sin (point.2 * Real.log value))) :=
      (hmag.mul (Real.continuous_sin.comp hangle)).neg
    have hpair :
        Continuous
          (fun point : SpectralPoint =>
            (realPowerTerm point.1 value *
                Real.cos (point.2 * Real.log value),
              -(realPowerTerm point.1 value *
                Real.sin (point.2 * Real.log value)))) :=
      hre.prodMk him
    have hlp :
        Continuous
          (fun point : SpectralPoint =>
            WithLp.toLp 1
              (realPowerTerm point.1 value *
                  Real.cos (point.2 * Real.log value),
                -(realPowerTerm point.1 value *
                  Real.sin (point.2 * Real.log value)))) :=
      (WithLp.prod_continuous_toLp 1 ℝ ℝ).comp hpair
    rw [show
      (fun point : SpectralPoint =>
        spectralPowerTerm point.1 point.2 value) =
        (fun point : SpectralPoint =>
          phaseIsometryEquivPair.symm
            (WithLp.toLp 1
              (realPowerTerm point.1 value *
                  Real.cos (point.2 * Real.log value),
                -(realPowerTerm point.1 value *
                  Real.sin (point.2 * Real.log value))))) by
      funext point
      simp only [spectralPowerTerm, if_neg hvalue]
      rfl]
    exact phaseIsometryEquivPair.symm.continuous.comp hlp

/-!
The next comparison is the native Dirichlet-series majorant.  Increasing the
real spectral coordinate decreases every inverse-power term.
-/

theorem realPowerTerm_le_of_le
    {σ₀ σ : ℝ}
    (hσ₀ : 1 < σ₀)
    (hσ : σ₀ ≤ σ)
    (value : ℕ) :
    realPowerTerm σ value ≤
      realPowerTerm σ₀ value := by
  rcases eq_or_ne value 0 with rfl | hvalue
  · simp [realPowerTerm_zero hσ₀,
      realPowerTerm_zero (hσ₀.trans_le hσ)]
  · rw [realPowerTerm, realPowerTerm]
    apply
      (inv_le_inv₀
        (Real.rpow_pos_of_pos
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hvalue)) σ)
        (Real.rpow_pos_of_pos
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hvalue)) σ₀)).mpr
    exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hvalue))
      hσ

/--
On a closed sub-half-plane, every native spectral term is bounded by one
summable positive-real Dirichlet majorant independent of the phase.
-/
theorem norm_spectralPowerTerm_le_majorant
    {σ₀ : ℝ}
    (hσ₀ : 1 < σ₀)
    (point : SpectralPoint)
    (hpoint : point ∈ ClosedEulerHalfPlane σ₀)
    (value : ℕ) :
    ‖spectralPowerTerm point.1 point.2 value‖ ≤
      2 * realPowerTerm σ₀ value := by
  calc
    ‖spectralPowerTerm point.1 point.2 value‖
        ≤ 2 * realPowerTerm point.1 value :=
      norm_spectralPowerTerm_le point.1 point.2 value
    _ ≤ 2 * realPowerTerm σ₀ value := by
      exact mul_le_mul_of_nonneg_left
        (realPowerTerm_le_of_le hσ₀ hpoint value)
        (by norm_num)

/--
The intrinsic all-natural Euler value is continuous on every closed
sub-half-plane lying strictly inside `σ > 1`.
-/
theorem continuousOn_spectralAllNaturalValue_closedHalfPlane
    {σ₀ : ℝ}
    (hσ₀ : 1 < σ₀) :
    ContinuousOn
      (fun point : SpectralPoint =>
        spectralAllNaturalValue point.1 point.2)
      (ClosedEulerHalfPlane σ₀) := by
  unfold spectralAllNaturalValue
  apply continuousOn_tsum
  · intro value
    exact (continuous_spectralPowerTerm value).continuousOn
  · exact (realPowerTerm_summable hσ₀).mul_left 2
  · intro value point hpoint
    exact norm_spectralPowerTerm_le_majorant
      hσ₀ point hpoint value

/-- The native Euler amplitude is continuous on the same closed domain. -/
theorem continuousOn_spectralEulerAmplitude_closedHalfPlane
    {σ₀ : ℝ}
    (hσ₀ : 1 < σ₀) :
    ContinuousOn spectralEulerAmplitude
      (ClosedEulerHalfPlane σ₀) := by
  exact
    (continuousOn_spectralAllNaturalValue_closedHalfPlane
      hσ₀).norm

/-- The intrinsic Euler amplitude is strictly positive on `σ > 1`. -/
theorem spectralEulerAmplitude_pos
    (point : SpectralPoint)
    (hpoint : point ∈ EulerHalfPlane) :
    0 < spectralEulerAmplitude point := by
  rw [spectralEulerAmplitude, norm_pos_iff]
  exact spectralAllNaturalValue_ne_zero hpoint

/-!
Phase reversal is already an exact involution of the native Euler carrier.
Because the determinant profile is built from the faithful native phase norm,
it is even in the spectral phase coordinate.  This is a genuine symmetry on
the proved half-plane; it is not the still-missing critical-strip reflection
`σ ↦ 1 - σ`.
-/

theorem spectralEulerAmplitude_neg_phase
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    spectralEulerAmplitude (σ, -τ) =
      spectralEulerAmplitude (σ, τ) := by
  rw [spectralEulerAmplitude, spectralEulerAmplitude]
  simpa [spectralAllNaturalValue_neg_phase hσ] using
    phaseNorm_conj (spectralAllNaturalValue σ τ)

/-! ## Euler-coupled scale factors -/

/--
The EEP Euler amplitude inserted into one native self-dual scale
perturbation.
-/
def eulerScalePerturbation
    (scale : ℤ)
    (point : SpectralPoint) : ℝ :=
  parameterizedScalePerturbation scale
    (spectralEulerAmplitude point)

/-- Exact local factor of the Euler-coupled marked-scale block. -/
def eulerLocalFactor
    (scale : ℤ)
    (point : SpectralPoint) : ℝ :=
  parameterizedLocalFactor scale
    (spectralEulerAmplitude point)

/-- Infinite determinant product of the Euler-coupled native blocks. -/
def nativeEulerDeterminant
    (point : SpectralPoint) : ℝ :=
  ∏' scale : ℤ, eulerLocalFactor scale point

/-- Canonical symmetric finite Euler determinant. -/
def finiteSymmetricEulerDeterminant
    (radius : ℕ)
    (point : SpectralPoint) : ℝ :=
  finiteSymmetricParameterizedDeterminant radius
    (spectralEulerAmplitude point)

/--
Actual finite block matrix of the Euler-coupled native transfer on one
canonical symmetric marked-scale window.
-/
def finiteSymmetricEulerBlockMatrix
    (radius : ℕ)
    (point : SpectralPoint) :
    Matrix
      (Fin 2 × SymmetricScale radius)
      (Fin 2 × SymmetricScale radius)
      ℝ :=
    finiteSymmetricParameterizedBlockMatrix radius
      (spectralEulerAmplitude point)

theorem eulerScalePerturbation_neg_phase
    {σ τ : ℝ}
    (hσ : 1 < σ)
    (scale : ℤ) :
    eulerScalePerturbation scale (σ, -τ) =
      eulerScalePerturbation scale (σ, τ) := by
  simp [eulerScalePerturbation,
    spectralEulerAmplitude_neg_phase hσ]

theorem eulerLocalFactor_neg_phase
    {σ τ : ℝ}
    (hσ : 1 < σ)
    (scale : ℤ) :
    eulerLocalFactor scale (σ, -τ) =
      eulerLocalFactor scale (σ, τ) := by
  simp [eulerLocalFactor,
    spectralEulerAmplitude_neg_phase hσ]

theorem finiteSymmetricEulerDeterminant_neg_phase
    {σ τ : ℝ}
    (hσ : 1 < σ)
    (radius : ℕ) :
    finiteSymmetricEulerDeterminant radius (σ, -τ) =
      finiteSymmetricEulerDeterminant radius (σ, τ) := by
  simp [finiteSymmetricEulerDeterminant,
    spectralEulerAmplitude_neg_phase hσ]

theorem nativeEulerDeterminant_neg_phase
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    nativeEulerDeterminant (σ, -τ) =
      nativeEulerDeterminant (σ, τ) := by
  unfold nativeEulerDeterminant
  apply tprod_congr
  intro scale
  exact eulerLocalFactor_neg_phase hσ scale

theorem eulerLocalFactor_eq
    (scale : ℤ)
    (point : SpectralPoint) :
    eulerLocalFactor scale point =
      1 + spectralEulerAmplitude point ^ 2 *
        selfDualScaleWeight scale ^ 2 :=
  rfl

theorem eulerScalePerturbation_nonneg
    (scale : ℤ)
    (point : SpectralPoint) :
    0 ≤ eulerScalePerturbation scale point :=
  parameterizedScalePerturbation_nonneg
    scale (spectralEulerAmplitude point)

theorem one_le_eulerLocalFactor
    (scale : ℤ)
    (point : SpectralPoint) :
    1 ≤ eulerLocalFactor scale point :=
  one_le_parameterizedLocalFactor
    scale (spectralEulerAmplitude point)

/--
The ordinary determinant of every finite Euler-coupled block matrix is
exactly the corresponding native local-factor product.
-/
theorem det_finiteSymmetricEulerBlockMatrix
    (radius : ℕ)
    (point : SpectralPoint) :
    Matrix.det
        (finiteSymmetricEulerBlockMatrix radius point) =
      finiteSymmetricEulerDeterminant radius point := by
  exact
    det_finiteSymmetricParameterizedBlockMatrix
      radius (spectralEulerAmplitude point)

theorem det_finiteSymmetricEulerBlockMatrix_pos
    (radius : ℕ)
    (point : SpectralPoint) :
    0 <
      Matrix.det
        (finiteSymmetricEulerBlockMatrix radius point) := by
  rw [det_finiteSymmetricEulerBlockMatrix]
  exact
    finiteSymmetricParameterizedDeterminant_pos
      radius (spectralEulerAmplitude point)

/-- Fixed-parameter summability of the Euler-coupled perturbations. -/
theorem summable_eulerScalePerturbation
    (point : SpectralPoint) :
    Summable
      (fun scale : ℤ =>
        eulerScalePerturbation scale point) :=
  summable_parameterizedScalePerturbation
    (spectralEulerAmplitude point)

/-- Fixed-parameter convergence of the Euler-coupled determinant product. -/
theorem multipliable_eulerLocalFactor
    (point : SpectralPoint) :
    Multipliable
      (fun scale : ℤ =>
        eulerLocalFactor scale point) :=
  multipliable_parameterizedLocalFactor
    (spectralEulerAmplitude point)

/-! ## Compact-uniform convergence inside `σ > 1` -/

/-- Summable native majorant for one closed spectral sub-half-plane. -/
def spectralEulerMajorant
    (σ₀ : ℝ) : ℝ :=
  ∑' value : ℕ,
    2 * realPowerTerm σ₀ value

/-- The native Euler amplitude is uniformly bounded by the Dirichlet M-test. -/
theorem spectralEulerAmplitude_le_majorant
    {σ₀ : ℝ}
    (hσ₀ : 1 < σ₀)
    (point : SpectralPoint)
    (hpoint : point ∈ ClosedEulerHalfPlane σ₀) :
    spectralEulerAmplitude point ≤
      spectralEulerMajorant σ₀ := by
  have hpointEuler : 1 < point.1 :=
    hσ₀.trans_le hpoint
  calc
    spectralEulerAmplitude point
        =
      ‖∑' value : ℕ,
        spectralPowerTerm point.1 point.2 value‖ := rfl
    _ ≤
      ∑' value : ℕ,
        ‖spectralPowerTerm point.1 point.2 value‖ :=
      norm_tsum_le_tsum_norm
        (spectralPowerTerm_norm_summable hpointEuler)
    _ ≤
      ∑' value : ℕ,
        2 * realPowerTerm σ₀ value := by
      exact Summable.tsum_le_tsum
        (fun value =>
          norm_spectralPowerTerm_le_majorant
            hσ₀ point hpoint value)
        (spectralPowerTerm_norm_summable hpointEuler)
        ((realPowerTerm_summable hσ₀).mul_left 2)
    _ = spectralEulerMajorant σ₀ := rfl

theorem spectralEulerMajorant_nonneg
    {σ₀ : ℝ}
    (_hσ₀ : 1 < σ₀) :
    0 ≤ spectralEulerMajorant σ₀ := by
  exact tsum_nonneg
    (fun value =>
      mul_nonneg (by norm_num)
        (realPowerTerm_nonneg σ₀ value))

/--
Every compact family bounded away from `σ = 1` has a uniformly convergent
Euler-coupled determinant product.
-/
theorem hasProdUniformlyOn_eulerLocalFactor
    {σ₀ : ℝ}
    (hσ₀ : 1 < σ₀)
    {K : Set SpectralPoint}
    (hK : IsCompact K)
    (hKσ : K ⊆ ClosedEulerHalfPlane σ₀) :
    HasProdUniformlyOn
      eulerLocalFactor
      nativeEulerDeterminant
      K := by
  let B := spectralEulerMajorant σ₀
  have hB : 0 ≤ B :=
    spectralEulerMajorant_nonneg hσ₀
  have hu :
      Summable
        (fun scale : ℤ =>
          B ^ 2 *
            selfDualScaleWeight scale ^ 2) :=
    summable_selfDualScaleWeight_sq.mul_left (B ^ 2)
  apply Summable.hasProdUniformlyOn_one_add hK hu
  · exact Filter.Eventually.of_forall
      (fun scale point hpoint => by
        have hamp :
            spectralEulerAmplitude point ≤ B :=
          spectralEulerAmplitude_le_majorant
            hσ₀ point (hKσ hpoint)
        change
          ‖spectralEulerAmplitude point ^ 2 *
              selfDualScaleWeight scale ^ 2‖ ≤
            B ^ 2 * selfDualScaleWeight scale ^ 2
        rw [
          Real.norm_eq_abs,
          abs_of_nonneg
            (mul_nonneg
              (sq_nonneg (spectralEulerAmplitude point))
              (sq_nonneg (selfDualScaleWeight scale)))]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀
            (norm_nonneg
              (spectralAllNaturalValue point.1 point.2))
            hamp 2)
          (sq_nonneg (selfDualScaleWeight scale)))
  · intro scale
    have hamp :
        ContinuousOn spectralEulerAmplitude K :=
      (continuousOn_spectralEulerAmplitude_closedHalfPlane
        hσ₀).mono hKσ
    change
      ContinuousOn
        (fun point : SpectralPoint =>
          spectralEulerAmplitude point ^ 2 *
            selfDualScaleWeight scale ^ 2)
        K
    exact
      ((hamp.pow 2).mul continuousOn_const).congr
        (fun _point _ => rfl)

/--
The Euler-coupled determinant product converges locally uniformly throughout
the full unconditional native half-plane `σ > 1`.
-/
theorem hasProdLocallyUniformlyOn_eulerLocalFactor :
    HasProdLocallyUniformlyOn
      eulerLocalFactor
      nativeEulerDeterminant
      EulerHalfPlane := by
  apply hasProdLocallyUniformlyOn_of_forall_compact
  · exact isOpen_lt continuous_const continuous_fst
  · intro K hKsubset hKcompact
    rcases K.eq_empty_or_nonempty with rfl | hKnonempty
    · apply hasProdUniformlyOn_eulerLocalFactor
        (σ₀ := 2) (by norm_num) hKcompact
      simp
    · obtain ⟨point, hpoint, hminimal⟩ :=
        hKcompact.exists_isMinOn hKnonempty
          continuous_fst.continuousOn
      apply hasProdUniformlyOn_eulerLocalFactor
        (σ₀ := point.1)
        (hKsubset hpoint)
        hKcompact
      intro other hother
      exact hminimal hother

/--
The native Euler determinant is at least one, hence strictly positive, at
every spectral point.  On `σ > 1`, its amplitude is additionally known to be
the norm of a nonzero EEP unit.
-/
theorem one_le_nativeEulerDeterminant
    (point : SpectralPoint) :
    1 ≤ nativeEulerDeterminant point := by
  exact
    one_le_nativeParameterizedDeterminant
      (spectralEulerAmplitude point)

theorem nativeEulerDeterminant_pos
    (point : SpectralPoint) :
    0 < nativeEulerDeterminant point :=
  zero_lt_one.trans_le
    (one_le_nativeEulerDeterminant point)

theorem nativeEulerDeterminant_ne_zero
    (point : SpectralPoint) :
    nativeEulerDeterminant point ≠ 0 :=
  ne_of_gt (nativeEulerDeterminant_pos point)

end

end NativeEulerDeterminantProfile
end AnalyticEEP
end HatHull
end EEPRH
