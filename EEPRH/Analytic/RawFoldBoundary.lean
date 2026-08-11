import EEPRH.Analytic.SpectralLimit

/-!
# Multiplicative normalization cannot complete the raw Euler Fold

The existing finite completed Euler Fold contains the pole-cancelling scalar

`s * (s - 1) * Gammaℝ s / 2`.

Consequently, every decoded finite Fold vanishes at `s = 0`.  Multiplying by
an arbitrary finite-valued cutoff-dependent function cannot change that
fact—even if the multiplier is allowed to be non-holomorphic, to have zeros,
or to depend on the cutoff without restriction.

The completed intrinsic function satisfies `eepXi 0 = 1 / 2`.  Therefore no
family obtained solely by multiplicatively normalizing the existing raw
decoded Fold can converge pointwise at zero, and a fortiori it cannot
converge locally uniformly on the whole plane.

This is also stated without confusing two distinct representations:
`EEPSpectralApproximation` stores normalized centered determinants of finite
Hermitian matrices, whereas `xiPrimeFold` is a decoded finite Euler product.
The theorem proves that an EEP spectral approximation cannot have its
approximant functions *equal* to any multiplicatively normalized raw Fold.
Thus the remaining spectral construction requires a genuinely different
canonical/additive completion, not merely multiplication by another ordinary
complex-valued factor.
-/

open Filter Set

open scoped Topology

namespace EEPRH
namespace Hat

/-- The decoded scalar value of the existing finite completed Euler Fold. -/
noncomputable def decodedXiPrimeFold
    (cutoff : ℕ)
    (s : ℂ) : ℂ :=
  (xiPrimeFold cutoff s).coeff.re

/--
An arbitrary cutoff-dependent multiplicative normalization of the decoded
finite Euler Fold.  No analytic or nonvanishing property is imposed on `N`.
-/
noncomputable def multiplicativelyNormalizedXiPrimeFold
    (N : ℕ → ℂ → ℂ)
    (cutoff : ℕ)
    (s : ℂ) : ℂ :=
  N cutoff s * decodedXiPrimeFold cutoff s

/-- Every decoded finite completed Euler Fold vanishes at `s = 0`. -/
theorem decodedXiPrimeFold_zero
    (cutoff : ℕ) :
    decodedXiPrimeFold cutoff 0 = 0 := by
  rw [decodedXiPrimeFold, xiPrimeFold_re]
  simp [xiArchimedeanFactor]

/--
Arbitrary finite-valued multiplicative normalization preserves the forced
zero at `s = 0`.
-/
theorem multiplicativelyNormalizedXiPrimeFold_zero
    (N : ℕ → ℂ → ℂ)
    (cutoff : ℕ) :
    multiplicativelyNormalizedXiPrimeFold N cutoff 0 = 0 := by
  simp [multiplicativelyNormalizedXiPrimeFold,
    decodedXiPrimeFold_zero]

/--
No multiplicatively normalized raw Fold family converges at `s = 0` to
`eepXi 0`.
-/
theorem not_tendsto_multiplicativelyNormalizedXiPrimeFold_zero
    (N : ℕ → ℂ → ℂ) :
    ¬Tendsto
      (fun cutoff : ℕ =>
        multiplicativelyNormalizedXiPrimeFold N cutoff 0)
      atTop
      (𝓝 (eepXi 0)) := by
  intro htarget
  have hzero :
      Tendsto
        (fun cutoff : ℕ =>
          multiplicativelyNormalizedXiPrimeFold N cutoff 0)
        atTop
        (𝓝 0) := by
    simpa only [multiplicativelyNormalizedXiPrimeFold_zero]
      using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (𝓝 0))
  have heq : eepXi 0 = 0 :=
    tendsto_nhds_unique htarget hzero
  rw [eepXi_zero] at heq
  norm_num at heq

/--
Pointwise convergence on the whole plane is impossible for every
multiplicatively normalized raw Fold family.
-/
theorem not_pointwise_tendsto_multiplicativelyNormalizedXiPrimeFold
    (N : ℕ → ℂ → ℂ) :
    ¬∀ s : ℂ,
      Tendsto
        (fun cutoff : ℕ =>
          multiplicativelyNormalizedXiPrimeFold N cutoff s)
        atTop
        (𝓝 (eepXi s)) := by
  intro h
  exact not_tendsto_multiplicativelyNormalizedXiPrimeFold_zero N (h 0)

/--
Global locally uniform convergence to `eepXi` is impossible for every
multiplicatively normalized raw Fold family.
-/
theorem not_tendstoLocallyUniformly_multiplicativelyNormalizedXiPrimeFold
    (N : ℕ → ℂ → ℂ) :
    ¬TendstoLocallyUniformly
      (multiplicativelyNormalizedXiPrimeFold N)
      eepXi
      atTop := by
  intro h
  have hpoint :
      Tendsto
        (fun cutoff : ℕ =>
          multiplicativelyNormalizedXiPrimeFold N cutoff 0)
        atTop
        (𝓝 (eepXi 0)) :=
    (tendstoLocallyUniformlyOn_univ.mpr h).tendsto_at (mem_univ 0)
  exact not_tendsto_multiplicativelyNormalizedXiPrimeFold_zero N hpoint

/--
The exact comparison predicate between the two representations: a finite
Hermitian spectral approximation is represented by a multiplicatively
normalized decoded raw Fold when all of its approximant functions agree with
that family.
-/
def IsMultiplicativeRawFoldRepresentation
    (A : EEPSpectralApproximation)
    (N : ℕ → ℂ → ℂ) : Prop :=
  ∀ cutoff s,
    A.family.approximant cutoff s =
      multiplicativelyNormalizedXiPrimeFold N cutoff s

/--
No valid EEP spectral approximation can be represented by a merely
multiplicatively normalized raw `xiPrimeFold` family.

This is the strongest type-correct obstruction: it does not identify the raw
Fold carrier with a Hermitian determinant carrier; it rules out equality of
their resulting complex-valued approximant functions.
-/
theorem EEPSpectralApproximation.not_isMultiplicativeRawFoldRepresentation
    (A : EEPSpectralApproximation)
    (N : ℕ → ℂ → ℂ) :
    ¬IsMultiplicativeRawFoldRepresentation A N := by
  intro hrepresentation
  have hpoint :
      Tendsto
        (fun cutoff : ℕ =>
          A.family.approximant cutoff 0)
        atTop
        (𝓝 (eepXi 0)) :=
    (tendstoLocallyUniformlyOn_univ.mpr A.converges).tendsto_at
      (mem_univ 0)
  have hraw :
      Tendsto
        (fun cutoff : ℕ =>
          multiplicativelyNormalizedXiPrimeFold N cutoff 0)
        atTop
        (𝓝 (eepXi 0)) :=
    hpoint.congr'
      (Eventually.of_forall fun cutoff ↦
        hrepresentation cutoff 0)
  exact not_tendsto_multiplicativelyNormalizedXiPrimeFold_zero N hraw

/--
There is no EEP spectral approximation together with an arbitrary
multiplicative raw-Fold representation.
-/
theorem no_eepSpectralApproximation_from_multiplicativeRawFold :
    ¬∃ (A : EEPSpectralApproximation) (N : ℕ → ℂ → ℂ),
      IsMultiplicativeRawFoldRepresentation A N := by
  rintro ⟨A, N, h⟩
  exact A.not_isMultiplicativeRawFoldRepresentation N h

end Hat
end EEPRH
