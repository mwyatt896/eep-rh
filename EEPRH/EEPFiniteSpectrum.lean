import Mathlib.Analysis.Matrix.Spectrum

/-!
# Finite Hermitian EEP spectral determinants

This module isolates the finite-dimensional spectral step needed by the
analytic EEP construction.  A Hermitian scale operator has real eigenvalues.
After centering at `1/2` and rotating by `I`, its spectral determinant

`∏ i, (s - 1/2 - I * λᵢ)`

can therefore vanish only on the critical line.

This theorem is unconditional and independent of zeta.  The later EEP module
must construct the matrices from Hat inflation/Fold data and prove convergence
of their determinants to the intrinsic Euler completion.
-/

namespace EEPRH
namespace Hat

open Complex Matrix

variable
  {n : Type*}
  [Fintype n]
  [DecidableEq n]

/-- The centered spectral matrix associated with one Hermitian operator. -/
noncomputable def centeredSpectralMatrix
    (H : Matrix n n ℂ)
    (hH : H.IsHermitian)
    (s : ℂ) :
    Matrix n n ℂ :=
  diagonal
    (fun i =>
      s - (1 / 2 : ℂ) -
        I * (hH.eigenvalues i : ℂ))

/-- The finite EEP spectral determinant. -/
noncomputable def finiteSpectralDet
    (H : Matrix n n ℂ)
    (hH : H.IsHermitian)
    (s : ℂ) : ℂ :=
  (centeredSpectralMatrix H hH s).det

/-- Product formula for the finite spectral determinant. -/
theorem finiteSpectralDet_eq_prod
    (H : Matrix n n ℂ)
    (hH : H.IsHermitian)
    (s : ℂ) :
    finiteSpectralDet H hH s =
      ∏ i : n,
        (s - (1 / 2 : ℂ) -
          I * (hH.eigenvalues i : ℂ)) := by
  simp [finiteSpectralDet, centeredSpectralMatrix]

/--
Every zero of a finite Hermitian EEP determinant lies on the critical line.
-/
theorem finiteSpectralDet_zero_re
    (H : Matrix n n ℂ)
    (hH : H.IsHermitian)
    {s : ℂ}
    (hzero : finiteSpectralDet H hH s = 0) :
    s.re = (1 / 2 : ℝ) := by
  rw [finiteSpectralDet_eq_prod] at hzero
  obtain ⟨i, _hi, hfactor⟩ :=
    Finset.prod_eq_zero_iff.mp hzero
  have hreal := congrArg Complex.re hfactor
  norm_num [Complex.mul_re] at hreal
  linarith

/-- The corresponding critical-line statement in centered coordinates. -/
theorem finiteSpectralDet_zero_centered_re
    (H : Matrix n n ℂ)
    (hH : H.IsHermitian)
    {z : ℂ}
    (hzero :
      finiteSpectralDet H hH (z + (1 / 2 : ℂ)) = 0) :
    z.re = 0 := by
  have hline :=
    finiteSpectralDet_zero_re H hH hzero
  simpa using hline

end Hat
end EEPRH
