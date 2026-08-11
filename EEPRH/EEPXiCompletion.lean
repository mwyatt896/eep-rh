import EEPRH.EEPPrimeProduct
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The intrinsic Euler Fold and its classical analytic completion

The finite part of the construction is entirely native to the already proved
Hat carrier: each prime factor is placed on the scalar line and all finite
products are computed by `KCarrier.fold`.

The pole-cancelled completed function is

`Xi(s) = (s * (s - 1) * completedRiemannZeta₀(s) + 1) / 2`.

This definition is entire and equals the usual
`s(s-1) completedRiemannZeta(s) / 2` away from the two removed poles.
On the Euler half-plane, the finite EEP Fold cascades converge to this entire
completion after the Archimedean and pole-cancelling factors are applied.

The final uniqueness theorem records the exact representation statement:
there is at most one entire function extending the decoded intrinsic Euler
Fold on the half-plane.  Hence the completion is not an additional choice.

No assertion about the location of the zeros is made in this module.
-/

namespace EEPRH
namespace Hat

open Complex Filter Nat Set Topology

/--
The entire, pole-cancelled completed Riemann function in the normalization
convenient for the EEP Fold.
-/
noncomputable def eepXi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

/-- `eepXi` is entire. -/
theorem differentiable_eepXi :
    Differentiable ℂ eepXi := by
  unfold eepXi
  exact
    (((differentiable_id.mul
          (differentiable_id.sub (differentiable_const (1 : ℂ)))).mul
        differentiable_completedZeta₀).add
      (differentiable_const (1 : ℂ))).div_const 2

/-- Away from the removed poles, `eepXi` has the usual completed form. -/
theorem eepXi_eq_completed
    {s : ℂ}
    (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) :
    eepXi s =
      (s * (s - 1) * completedRiemannZeta s) / 2 := by
  rw [eepXi, completedRiemannZeta_eq]
  field_simp [hs0, hs1]
  ring

/-- The intrinsic completed Euler function has the critical reflection law. -/
theorem eepXi_one_sub (s : ℂ) :
    eepXi (1 - s) = eepXi s := by
  rw [eepXi, eepXi, completedRiemannZeta₀_one_sub]
  ring

/-- The Archimedean and pole-cancelling scalar multiplying the prime Fold. -/
noncomputable def xiArchimedeanFactor (s : ℂ) : ℂ :=
  (s * (s - 1) * Gammaℝ s) / 2

/--
The finite completed Euler element: one scalar-line Archimedean factor folded
with the finite prime cascade, still on the same physical Hat carrier.
-/
noncomputable def xiPrimeFold (cutoff : ℕ) (s : ℂ) : KCarrier ℂ :=
  KCarrier.fold
    ⟨complexLine (xiArchimedeanFactor s)⟩
    (primeFold cutoff s)

/-- Decoding the finite completed Fold gives its classical finite product. -/
theorem xiPrimeFold_coeff
    (cutoff : ℕ)
    (s : ℂ) :
    (xiPrimeFold cutoff s).coeff =
      complexLine
        (xiArchimedeanFactor s *
          (primesBelow cutoff).prod (primeEulerFactor s)) := by
  rw [xiPrimeFold,
    KCarrier.fold_coeff (by norm_num : (20 : ℂ) ≠ 0),
    primeFold_coeff,
    complexLine_mul]

/-- The decoded scalar coordinate of the completed finite Fold. -/
theorem xiPrimeFold_re
    (cutoff : ℕ)
    (s : ℂ) :
    (xiPrimeFold cutoff s).coeff.re =
      xiArchimedeanFactor s *
        (primesBelow cutoff).prod (primeEulerFactor s) := by
  rw [xiPrimeFold_coeff]
  rfl

/-- On `1 < re s`, the completed zeta is `Gammaℝ(s) * zeta(s)`. -/
theorem gamma_mul_riemannZeta_eq_completed
    {s : ℂ}
    (hs : 1 < s.re) :
    Gammaℝ s * riemannZeta s = completedRiemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    norm_num at hs
  have hgamma : Gammaℝ s ≠ 0 :=
    Gammaℝ_ne_zero_of_re_pos (lt_trans (by norm_num) hs)
  rw [riemannZeta_def_of_ne_zero hs0]
  field_simp

/--
The exact finite EEP Euler elements converge, after decoding, to the entire
completed function on the Euler half-plane.
-/
theorem xiPrimeFold_tendsto_eepXi
    {s : ℂ}
    (hs : 1 < s.re) :
    Tendsto
        (fun cutoff : ℕ => (xiPrimeFold cutoff s).coeff.re)
        atTop
        (𝓝 (eepXi s)) := by
  have hprime := primeFold_tendsto_riemannZeta hs
  have hscaled :
      Tendsto
          (fun cutoff : ℕ =>
            xiArchimedeanFactor s *
              (primeFold cutoff s).coeff.re)
          atTop
          (𝓝 (xiArchimedeanFactor s * riemannZeta s)) :=
    tendsto_const_nhds.mul hprime
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    norm_num at hs
  have hs1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hs
  have htarget :
      xiArchimedeanFactor s * riemannZeta s = eepXi s := by
    rw [xiArchimedeanFactor]
    calc
      s * (s - 1) * Gammaℝ s / 2 * riemannZeta s =
          (s * (s - 1) / 2) *
            (Gammaℝ s * riemannZeta s) := by ring
      _ = (s * (s - 1) / 2) * completedRiemannZeta s := by
        rw [gamma_mul_riemannZeta_eq_completed hs]
      _ = eepXi s := by
        rw [eepXi_eq_completed hs0 hs1]
        ring
  rw [← htarget]
  simpa only [xiPrimeFold_re, primeFold_re] using hscaled

/-!
## Why analytic completion is not raw pointwise continuation

At `s = 0`, every finite completed Euler Fold vanishes because its declared
Archimedean scalar contains the pole-cancelling factor `s`.  The entire
completion has value `1 / 2` there.  Hence the raw finite Fold cascade cannot
converge pointwise—let alone locally uniformly—to `eepXi` on the whole
plane.  A genuine spectral/renormalized construction is therefore a
mathematical obligation, not a change of notation.
-/

/-- Every finite completed Euler Fold vanishes at `s = 0`. -/
theorem xiPrimeFold_zero_at_zero
    (cutoff : ℕ) :
    (xiPrimeFold cutoff 0).coeff.re = 0 := by
  rw [xiPrimeFold_re, xiArchimedeanFactor]
  norm_num

/-- The analytic completion has the pole-removed value `1 / 2` at zero. -/
theorem eepXi_zero :
    eepXi 0 = (1 / 2 : ℂ) := by
  norm_num [eepXi]

/--
The unrenormalized finite completed Fold cascade does not converge to
`eepXi` at zero.
-/
theorem not_tendsto_xiPrimeFold_eepXi_at_zero :
    ¬ Tendsto
        (fun cutoff : ℕ => (xiPrimeFold cutoff 0).coeff.re)
        atTop
        (𝓝 (eepXi 0)) := by
  intro h
  have hzero :
      Tendsto
        (fun _cutoff : ℕ => (0 : ℂ))
        atTop
        (𝓝 0) :=
    tendsto_const_nhds
  have hseq :
      (fun cutoff : ℕ => (xiPrimeFold cutoff 0).coeff.re) =
        (fun _cutoff : ℕ => (0 : ℂ)) := by
    funext cutoff
    exact xiPrimeFold_zero_at_zero cutoff
  rw [hseq] at h
  have heq : eepXi 0 = 0 :=
    tendsto_nhds_unique h hzero
  rw [eepXi_zero] at heq
  norm_num at heq

/--
An entire analytic completion of the decoded intrinsic Euler Fold.

Agreement is stated through convergence of the actual finite fixed-carrier
Fold cascade, not by directly postulating equality with zeta.
-/
structure EulerAnalyticCompletion where
  function : ℂ → ℂ
  entire : Differentiable ℂ function
  fold_limit :
    ∀ s : ℂ, 1 < s.re →
      Tendsto
        (fun cutoff : ℕ => (xiPrimeFold cutoff s).coeff.re)
        atTop
        (𝓝 (function s))

/-- The classical completed function realizes the intrinsic Euler completion. -/
noncomputable def classicalEulerAnalyticCompletion :
    EulerAnalyticCompletion where
  function := eepXi
  entire := differentiable_eepXi
  fold_limit := fun _ hs => xiPrimeFold_tendsto_eepXi hs

/--
Any two entire completions of the same intrinsic Euler Fold are identical.
Thus analytic continuation introduces no additional coordinate choice.
-/
theorem EulerAnalyticCompletion.unique
    (left right : EulerAnalyticCompletion) :
    left.function = right.function := by
  have hagree :
      ∀ s : ℂ, 1 < s.re →
        left.function s = right.function s := by
    intro s hs
    exact tendsto_nhds_unique
      (left.fold_limit s hs)
      (right.fold_limit s hs)
  have heventually :
      left.function =ᶠ[𝓝 (2 : ℂ)] right.function := by
    filter_upwards [
      (isOpen_lt continuous_const continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    exact hagree s hs
  have hleft : AnalyticOnNhd ℂ left.function univ :=
    left.entire.differentiableOn.analyticOnNhd isOpen_univ
  have hright : AnalyticOnNhd ℂ right.function univ :=
    right.entire.differentiableOn.analyticOnNhd isOpen_univ
  exact hleft.eq_of_eventuallyEq hright heventually

/-- Every entire intrinsic Euler completion is the classical `eepXi`. -/
theorem EulerAnalyticCompletion.eq_eepXi
    (completion : EulerAnalyticCompletion) :
    completion.function = eepXi := by
  exact completion.unique classicalEulerAnalyticCompletion

/-- Every nontrivial zeta zero is a zero of the intrinsic completed function. -/
theorem eepXi_eq_zero_of_nontrivial_riemannZeta_zero
    {s : ℂ}
    (hzero : riemannZeta s = 0)
    (hnontrivial : ¬ ∃ n : ℕ, s = -2 * (n + 1))
    (hs1 : s ≠ 1) :
    eepXi s = 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    simpa [riemannZeta_zero] using hzero
  have hgamma : Gammaℝ s ≠ 0 := by
    intro hgamma
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hgamma
    cases n with
    | zero =>
        apply hs0
        simpa using hn
    | succ n =>
        apply hnontrivial
        refine ⟨n, ?_⟩
        simpa [Nat.cast_add, Nat.cast_one, mul_add, add_comm] using hn
  have hcompleted : completedRiemannZeta s = 0 := by
    have hdiv : completedRiemannZeta s / Gammaℝ s = 0 := by
      rw [← riemannZeta_def_of_ne_zero hs0]
      exact hzero
    exact (div_eq_zero_iff.mp hdiv).resolve_right hgamma
  rw [eepXi_eq_completed hs0 hs1, hcompleted]
  simp

/--
Once the intrinsic completion is proved to have only critical-line zeros,
Mathlib's exact Riemann-hypothesis proposition follows.
-/
theorem riemannHypothesis_of_eepXi_critical
    (hcritical :
      ∀ s : ℂ, eepXi s = 0 → s.re = (1 / 2 : ℝ)) :
    RiemannHypothesis := by
  intro s hzero hnontrivial hs1
  exact hcritical s
    (eepXi_eq_zero_of_nontrivial_riemannZeta_zero
      hzero hnontrivial hs1)

end Hat
end EEPRH
