import EEPRH.AnalyticEEP.NativeSpectralEulerHalfPlane

/-!
# Native nonvanishing on `Re(s) > 1`

This module closes the nonvanishing boundary left explicit in
`NativeSpectralEulerHalfPlane`.  The proof stays inside the native
two-coordinate EEP phase ring.  It does not invoke Mathlib's complex zeta
function, complex powers, analytic continuation, Gamma, Xi, or RH.

The construction is the intrinsic Möbius inverse:

`M(s) = ∑ μ(n) n⁻ˢ`.

Absolute convergence follows from `|μ(n)| ≤ 1`.  Complete multiplicativity
of the native inverse powers and the exact divisor-sum identity for `μ` give

`(∑ n⁻ˢ) · M(s) = 1`.

Consequently the native spectral Euler value, and hence its faithful
four-coordinate EEP transport, is nonzero throughout `σ > 1`.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeSpectralEulerNonvanishing

open scoped BigOperators Topology QuadraticAlgebra ENNReal
open Filter
open ArithmeticFunction
open NativeSpectralEulerHalfPlane
open NativeSpectralParameterPlane

noncomputable section

/-! ## The native Möbius inverse series -/

/-- One coefficient of the native Möbius inverse Dirichlet series. -/
def mobiusSpectralTerm
    (σ τ : ℝ)
    (value : ℕ) : PhaseScalar :=
  ArithmeticFunction.moebius value •
    spectralPowerTerm σ τ value

/-- A Möbius coefficient never increases the native phase norm. -/
theorem norm_mobiusSpectralTerm_le
    (σ τ : ℝ)
    (value : ℕ) :
    ‖mobiusSpectralTerm σ τ value‖ ≤
      ‖spectralPowerTerm σ τ value‖ := by
  calc
    ‖mobiusSpectralTerm σ τ value‖
        ≤ ‖ArithmeticFunction.moebius value‖ *
            ‖spectralPowerTerm σ τ value‖ := by
          exact norm_zsmul_le _ _
    _ ≤ 1 * ‖spectralPowerTerm σ τ value‖ := by
          gcongr
          rw [Int.norm_eq_abs]
          exact_mod_cast
            (ArithmeticFunction.abs_moebius_le_one
              (n := value))
    _ = ‖spectralPowerTerm σ τ value‖ := one_mul _

/-- Absolute convergence of the native Möbius inverse on `σ > 1`. -/
theorem mobiusSpectralTerm_norm_summable
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    Summable
      (fun value : ℕ =>
        ‖mobiusSpectralTerm σ τ value‖) :=
  Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _)
    (fun value =>
      norm_mobiusSpectralTerm_le σ τ value)
    (spectralPowerTerm_norm_summable hσ)

/-- Convergence of the native Möbius inverse series. -/
theorem mobiusSpectralTerm_summable
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    Summable (mobiusSpectralTerm σ τ) :=
  Summable.of_norm
    (mobiusSpectralTerm_norm_summable hσ)

/-- The completed native Möbius inverse. -/
def spectralMobiusValue
    (σ τ : ℝ) : PhaseScalar :=
  ∑' value : ℕ, mobiusSpectralTerm σ τ value

/-! ## Exact multiplicative fiber cancellation -/

/--
The divisor sum of the integer Möbius function, written in the
`divisorsAntidiagonal` coordinates used by multiplicative fibers.
-/
theorem sum_moebius_divisorsAntidiagonal
    {value : ℕ}
    (hvalue : value ≠ 0) :
    (∑ pair ∈ value.divisorsAntidiagonal,
        ArithmeticFunction.moebius pair.2) =
      if value = 1 then 1 else 0 := by
  have hid :
      ((ArithmeticFunction.zeta *
          ArithmeticFunction.moebius :
            ArithmeticFunction ℤ) value) =
        (1 : ArithmeticFunction ℤ) value :=
    congrArg
      (fun f : ArithmeticFunction ℤ => f value)
      ArithmeticFunction.coe_zeta_mul_moebius
  rw [ArithmeticFunction.mul_apply] at hid
  rw [ArithmeticFunction.one_apply] at hid
  calc
    (∑ pair ∈ value.divisorsAntidiagonal,
        ArithmeticFunction.moebius pair.2)
        =
      ∑ pair ∈ value.divisorsAntidiagonal,
        ArithmeticFunction.zeta pair.1 *
          ArithmeticFunction.moebius pair.2 := by
            apply Finset.sum_congr rfl
            intro pair hpair
            have hpair_ne :
                pair.1 ≠ 0 :=
              (Nat.ne_zero_of_mem_divisorsAntidiagonal
                hpair).1
            simp [ArithmeticFunction.zeta_apply,
              hpair_ne]
    _ = if value = 1 then 1 else 0 := hid

/--
Every nonzero multiplicative fiber cancels to the Kronecker delta at `1`.
-/
theorem spectral_mobius_fiber_nonzero
    (σ τ : ℝ)
    {value : ℕ}
    (hvalue : value ≠ 0) :
    (∑ pair ∈ value.divisorsAntidiagonal,
        spectralPowerTerm σ τ pair.1 *
          mobiusSpectralTerm σ τ pair.2) =
      if value = 1 then 1 else 0 := by
  calc
    (∑ pair ∈ value.divisorsAntidiagonal,
        spectralPowerTerm σ τ pair.1 *
          mobiusSpectralTerm σ τ pair.2)
        =
      ∑ pair ∈ value.divisorsAntidiagonal,
        ArithmeticFunction.moebius pair.2 •
          spectralPowerTerm σ τ value := by
            apply Finset.sum_congr rfl
            intro pair hpair
            have hproduct :
                pair.1 * pair.2 = value :=
              (Nat.mem_divisorsAntidiagonal.mp hpair).1
            simp only [mobiusSpectralTerm,
              zsmul_eq_mul]
            calc
              spectralPowerTerm σ τ pair.1 *
                    ((ArithmeticFunction.moebius pair.2 :
                        PhaseScalar) *
                      spectralPowerTerm σ τ pair.2)
                  =
                (ArithmeticFunction.moebius pair.2 :
                    PhaseScalar) *
                  (spectralPowerTerm σ τ pair.1 *
                    spectralPowerTerm σ τ pair.2) := by
                      ac_rfl
              _ =
                (ArithmeticFunction.moebius pair.2 :
                    PhaseScalar) *
                  spectralPowerTerm σ τ value := by
                    rw [← spectralPowerTerm_mul,
                      hproduct]
    _ =
      (∑ pair ∈ value.divisorsAntidiagonal,
          ArithmeticFunction.moebius pair.2) •
        spectralPowerTerm σ τ value := by
          rw [Finset.sum_smul]
    _ = if value = 1 then 1 else 0 := by
          rw [sum_moebius_divisorsAntidiagonal hvalue]
          split_ifs with hone
          · subst value
            simp
          · simp

/--
The complete multiplicative fiber, including the zero fiber, is the
Kronecker delta at `1`.
-/
theorem spectral_mobius_fiber
    (σ τ : ℝ)
    (value : ℕ) :
    (∑' pair :
        (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {value},
        spectralPowerTerm σ τ pair.val.1 *
          mobiusSpectralTerm σ τ pair.val.2) =
      if value = 1 then 1 else 0 := by
  rcases eq_or_ne value 0 with rfl | hvalue
  · have hterm :
        ∀ pair :
            (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {0},
          spectralPowerTerm σ τ pair.val.1 *
              mobiusSpectralTerm σ τ pair.val.2 = 0 := by
        rintro ⟨⟨left, right⟩, hproduct⟩
        have hproduct_eq : left * right = 0 := by
          simpa using hproduct
        have hzero : left = 0 ∨ right = 0 := by
          exact Nat.mul_eq_zero.mp hproduct_eq
        rcases hzero with rfl | rfl
        · simp
        · simp [mobiusSpectralTerm]
    calc
      (∑' pair :
          (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {0},
          spectralPowerTerm σ τ pair.val.1 *
            mobiusSpectralTerm σ τ pair.val.2)
          =
        ∑' _pair :
            (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {0},
          (0 : PhaseScalar) :=
            tsum_congr hterm
      _ = 0 := tsum_zero
      _ = if (0 : ℕ) = 1 then 1 else 0 := by
            simp
  · rw [show
      (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {value} =
        (value.divisorsAntidiagonal : Set (ℕ × ℕ)) by
          ext pair
          simp [hvalue]]
    calc
      (∑' pair :
          (value.divisorsAntidiagonal :
            Set (ℕ × ℕ)),
          spectralPowerTerm σ τ pair.val.1 *
            mobiusSpectralTerm σ τ pair.val.2)
          =
        ∑ pair ∈ value.divisorsAntidiagonal,
          spectralPowerTerm σ τ pair.1 *
            mobiusSpectralTerm σ τ pair.2 :=
              Finset.tsum_subtype'
                value.divisorsAntidiagonal
                (fun pair =>
                  spectralPowerTerm σ τ pair.1 *
                    mobiusSpectralTerm σ τ pair.2)
      _ = if value = 1 then 1 else 0 :=
        spectral_mobius_fiber_nonzero σ τ hvalue

/-! ## Native inverse identity and nonvanishing -/

/-- The native Euler value times its intrinsic Möbius inverse is exactly one. -/
theorem spectralAllNaturalValue_mul_mobius
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    spectralAllNaturalValue σ τ *
        spectralMobiusValue σ τ = 1 := by
  have hproduct :
      HasSum
        (fun pair : ℕ × ℕ =>
          spectralPowerTerm σ τ pair.1 *
            mobiusSpectralTerm σ τ pair.2)
        (spectralAllNaturalValue σ τ *
          spectralMobiusValue σ τ) := by
    apply HasSum.mul
      (spectralPowerTerm_summable hσ).hasSum
      (mobiusSpectralTerm_summable hσ).hasSum
    exact summable_mul_of_summable_norm
      (spectralPowerTerm_norm_summable hσ)
      (mobiusSpectralTerm_norm_summable hσ)
  have hfiber :=
    hproduct.tsum_fiberwise
      (fun pair : ℕ × ℕ => pair.1 * pair.2)
  have hdelta :
      HasSum
        (fun value : ℕ =>
          if value = 1 then (1 : PhaseScalar) else 0)
        1 :=
    hasSum_ite_eq 1 1
  have hfiber' :
      HasSum
        (fun value : ℕ =>
          if value = 1 then (1 : PhaseScalar) else 0)
        (spectralAllNaturalValue σ τ *
          spectralMobiusValue σ τ) := by
    exact hfiber.congr_fun
      (fun value =>
        (spectral_mobius_fiber σ τ value).symm)
  exact hfiber'.unique hdelta

/-- Commutativity gives the reverse native inverse identity as well. -/
theorem spectralMobiusValue_mul_allNatural
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    spectralMobiusValue σ τ *
        spectralAllNaturalValue σ τ = 1 := by
  rw [mul_comm,
    spectralAllNaturalValue_mul_mobius hσ]

/--
The completed native spectral value is a unit throughout `σ > 1`, with the
explicit Möbius series as its inverse.
-/
theorem spectralAllNaturalValue_isUnit
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    IsUnit (spectralAllNaturalValue σ τ) :=
  isUnit_iff_exists_inv.mpr
    ⟨spectralMobiusValue σ τ,
      spectralAllNaturalValue_mul_mobius hσ⟩

/--
After faithful transport, EEP Fold with the transported Möbius series is
exactly the unit carrier.
-/
theorem spectralEEPValue_fold_mobius
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    fold
        (spectralEEPValue σ τ)
        (phaseToEEP (spectralMobiusValue σ τ)) =
      1 := by
  rw [spectralEEPValue, ← phaseToEEP_mul,
    spectralAllNaturalValue_mul_mobius hσ,
    phaseToEEP_one]

/-- The native four-coordinate EEP spectral value is itself a unit. -/
theorem spectralEEPValue_isUnit
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    IsUnit (spectralEEPValue σ τ) := by
  have hmapped :=
    (spectralAllNaturalValue_isUnit
      (τ := τ) hσ).map phaseToEEPHom
  simpa [spectralEEPValue, phaseToEEPHom] using hmapped

/-- The native spectral Euler value cannot vanish on `σ > 1`. -/
theorem spectralAllNaturalValue_ne_zero
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    spectralAllNaturalValue σ τ ≠ 0 := by
  intro hzero
  have hinverse :=
    spectralAllNaturalValue_mul_mobius
      (τ := τ) hσ
  rw [hzero, zero_mul] at hinverse
  have hzero_ne_one :
      (0 : PhaseScalar) ≠ 1 := by
    intro heq
    have hre := congrArg phaseRe heq
    simpa using hre
  exact hzero_ne_one hinverse

/-- Faithful transport gives native EEP nonvanishing on `σ > 1`. -/
theorem spectralEEPValue_ne_zero
    {σ τ : ℝ}
    (hσ : 1 < σ) :
    spectralEEPValue σ τ ≠ 0 := by
  intro hzero
  have hphase :
      spectralAllNaturalValue σ τ = 0 :=
    phaseToEEP_injective <| by
      simpa [spectralEEPValue] using hzero
  exact spectralAllNaturalValue_ne_zero hσ hphase

/-!
## Exact boundary

This file proves the missing inverse and nonvanishing theorem throughout the
unconditional native half-plane `σ > 1`.  The result is entirely internal to
the EEP phase carrier.  It still does not define analytic continuation, a
functional equation, a completed Xi object, critical-line values, or RH.
-/

end

end NativeSpectralEulerNonvanishing
end AnalyticEEP
end HatHull
end EEPRH
