import EEPRH.EulerFactor
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The actual mathlib Riemann-hypothesis target

This file connects the abstract EEP critical-line theorem to mathlib's
`RiemannHypothesis` definition.  The remaining concrete construction is
represented by an `EulerEEPRealization` for `IsNontrivialRiemannZero`.
-/

namespace EEPRH

open Complex
open scoped ComplexConjugate

/-- The exact nontrivial-zero predicate used by mathlib's RH statement. -/
def IsNontrivialRiemannZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧
    (¬ ∃ n : ℕ, s = -2 * (n + 1)) ∧
    s ≠ 1

theorem riemannHypothesis_iff :
    RiemannHypothesis ↔
      CriticalLineHypothesis IsNontrivialRiemannZero := by
  constructor
  · intro hRH s hs
    exact hRH s hs.1 hs.2.1 hs.2.2
  · intro hcritical s hzero hnontrivial hne_one
    exact hcritical s ⟨hzero, hnontrivial, hne_one⟩

/--
The standard functional equation and conjugation symmetry preserve the exact
nontrivial-zero predicate used by mathlib.
-/
theorem hasCriticalReflection_isNontrivialRiemannZero :
    HasCriticalReflection IsNontrivialRiemannZero := by
  intro ρ hρ
  rcases hρ with ⟨hzero, hnontrivial, hne_one⟩
  have hne_zero : ρ ≠ 0 := by
    intro h
    subst ρ
    simpa [riemannZeta_zero] using hzero
  have hconj_zero : riemannZeta (conj ρ) = 0 := by
    rw [riemannZeta_conj, hzero, map_zero]
  have hconj_ne_zero : conj ρ ≠ 0 := by
    intro h
    apply hne_zero
    simpa using congrArg conj h
  have hconj_gamma : Gammaℝ (conj ρ) ≠ 0 := by
    intro hgamma
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hgamma
    cases n with
    | zero =>
        apply hne_zero
        simpa using congrArg conj hn
    | succ n =>
        apply hnontrivial
        refine ⟨n, ?_⟩
        have hc := congrArg conj hn
        simp only [map_neg, map_mul, map_natCast, map_ofNat] at hc
        simpa [Nat.cast_add, Nat.cast_one] using hc
  have hcompleted_conj : completedRiemannZeta (conj ρ) = 0 := by
    have hdiv : completedRiemannZeta (conj ρ) / Gammaℝ (conj ρ) = 0 := by
      rw [← riemannZeta_def_of_ne_zero hconj_ne_zero, hconj_zero]
    exact (div_eq_zero_iff.mp hdiv).resolve_right hconj_gamma
  have hcompleted_reflect :
      completedRiemannZeta (1 - conj ρ) = 0 := by
    rw [completedRiemannZeta_one_sub]
    exact hcompleted_conj
  have hreflect_ne_zero : 1 - conj ρ ≠ 0 := by
    intro h
    have hc : conj ρ = 1 := (sub_eq_zero.mp h).symm
    apply hne_one
    simpa using congrArg conj hc
  have hreflect_zero : riemannZeta (1 - conj ρ) = 0 := by
    rw [riemannZeta_def_of_ne_zero hreflect_ne_zero, hcompleted_reflect, zero_div]
  refine ⟨hreflect_zero, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have hrho : ρ = 1 + 2 * (n + 1) := by
      have hc := congrArg conj hn
      simp only [map_neg, map_mul, map_natCast, map_sub, map_add, map_one, map_ofNat] at hc
      change 1 - star (star ρ) = -2 * (n + 1) at hc
      rw [star_star] at hc
      linear_combination -hc
    have hre : 1 ≤ ρ.re := by
      rw [hrho]
      norm_num
      positivity
    exact (riemannZeta_ne_zero_of_one_le_re hre) hzero
  · intro h
    apply hne_zero
    have hc : conj ρ = 0 := by
      linear_combination -h
    simpa using congrArg conj hc

/--
An EEP realization of all nontrivial zeta zeros implies mathlib's exact
`RiemannHypothesis`.  Critical reflection is now discharged from mathlib's
functional equation rather than retained as a project premise.
-/
theorem riemannHypothesis_of_eep
    {S : GlobalEEPSystem}
    (E : EulerEEPRealization S IsNontrivialRiemannZero) :
    RiemannHypothesis := by
  rw [riemannHypothesis_iff]
  exact E.criticalLineHypothesis hasCriticalReflection_isNontrivialRiemannZero

/--
The final theorem specialized to the explicit Hat hierarchy multiplier
`η ^ (Re ρ - 1/2 - ω)`.
-/
theorem riemannHypothesis_of_hat_eep
    {S : GlobalEEPSystem}
    {η : ℝ}
    (hη : 1 < η)
    (D : HatEulerEEPData S IsNontrivialRiemannZero η) :
    RiemannHypothesis := by
  exact riemannHypothesis_of_eep (D.toEulerEEPRealization hη)

end EEPRH
