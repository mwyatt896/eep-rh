import EEPRH.EEPHatScaleOperator
import EEPRH.EEPPrimeOperator
import EEPRH.HatChirality

/-!
# A source-derived finite Hat--Euler operator

This module couples the two independently constructed Hermitian operators:

* the four-dimensional Hat substitution Hamiltonian; and
* the finite prime-log Hamiltonian.

At cutoff `J`, every prime below `J` carries one copy of the Hat scale
operator, shifted on the diagonal by `log p`.  This is the finite Kronecker
sum

`H_Hat ⊗ I + I ⊗ H_prime`

written directly on the product index.  It is an explicit source-derived
growing Hermitian family, and therefore every zero of its finite centered
determinant lies on the critical line.

The module does not claim that these determinants converge to `eepXi`.
That analytic determinant identity remains the final spectral construction
obligation.
-/

namespace EEPRH
namespace Hat

open Complex Matrix

/-- Product indices for the coupled Hat and finite-prime system. -/
abbrev HatPrimeIndex (cutoff : ℕ) :=
  Fin 4 × PrimeBelow cutoff

/--
The finite Hat--Euler Kronecker-sum operator.

The first term transports within one Hat block.  The second term is the
prime-log energy on the diagonal.
-/
noncomputable def hatEulerCoupledOperator
    (cutoff : ℕ) :
    Matrix (HatPrimeIndex cutoff) (HatPrimeIndex cutoff) ℂ :=
  fun x y =>
    if hp : x.2 = y.2 then
      hatSymmetricScale x.1 y.1 +
        if hi : x.1 = y.1 then
          Complex.ofReal (Real.log (x.2.1 : ℝ))
        else
          0
    else
      0

/-- Real prime-log energies are fixed by complex conjugation. -/
private theorem star_realLog_nat (n : ℕ) :
    star ((Real.log (n : ℝ) : ℂ)) =
      (Real.log (n : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

/-- The same fact after Mathlib rewrites the real logarithm as a complex one. -/
private theorem star_complexLog_nat (n : ℕ) :
    star (Complex.log (n : ℂ)) =
      Complex.log (n : ℂ) := by
  rw [← Complex.natCast_log]
  exact star_realLog_nat n

/-- The coupled finite Hat--Euler operator is Hermitian. -/
theorem hatEulerCoupledOperator_isHermitian
    (cutoff : ℕ) :
    (hatEulerCoupledOperator cutoff).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext x y
  rcases x with ⟨i, p⟩
  rcases y with ⟨j, q⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.conjTranspose_apply, hatEulerCoupledOperator]
  all_goals
    by_cases hp : p = q
    · subst q
      simp [hatSymmetricScale] <;>
        exact star_complexLog_nat p.1
    · have hqp : q ≠ p := Ne.symm hp
      simp [hp, hqp]

/-- The finite centered determinant of the coupled Hat--Euler operator. -/
noncomputable def hatEulerCoupledSpectralDet
    (cutoff : ℕ)
    (s : ℂ) : ℂ :=
  finiteSpectralDet
    (hatEulerCoupledOperator cutoff)
    (hatEulerCoupledOperator_isHermitian cutoff)
    s

/-- Every finite coupled Hat--Euler spectral zero is critical. -/
theorem hatEulerCoupledSpectralDet_zero_re
    (cutoff : ℕ)
    {s : ℂ}
    (hzero : hatEulerCoupledSpectralDet cutoff s = 0) :
    s.re = (1 / 2 : ℝ) :=
  finiteSpectralDet_zero_re
    (hatEulerCoupledOperator cutoff)
    (hatEulerCoupledOperator_isHermitian cutoff)
    hzero

/-!
## Chiral completion of the finite operator

The Hat hull supplies two handed superselection sectors.  Reflection exchanges
them, so the natural finite spectral carrier contains a positive and a
negative polarization of the same Hat--prime operator.  This produces the
required spectral symmetry without appending an unrelated copy.
-/

namespace Chirality

/-- The two real spectral polarizations carried by Hat chirality. -/
def spectralSign : Chirality → ℂ
  | .left => -1
  | .right => 1

theorem star_spectralSign (χ : Chirality) :
    star (spectralSign χ) = spectralSign χ := by
  cases χ <;> norm_num [spectralSign]

end Chirality

/-- Product index including the native Hat chirality sector. -/
abbrev ChiralHatPrimeIndex (cutoff : ℕ) :=
  Chirality × HatPrimeIndex cutoff

/--
The chiral Hat--Euler operator, with reflection-related opposite
polarizations.
-/
noncomputable def chiralHatEulerOperator
    (cutoff : ℕ) :
    Matrix
      (ChiralHatPrimeIndex cutoff)
      (ChiralHatPrimeIndex cutoff)
      ℂ :=
  fun x y =>
    if x.1 = y.1 then
      Chirality.spectralSign x.1 *
        hatEulerCoupledOperator cutoff x.2 y.2
    else
      0

/-- The chiral source-derived finite operator is Hermitian. -/
theorem chiralHatEulerOperator_isHermitian
    (cutoff : ℕ) :
    (chiralHatEulerOperator cutoff).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext x y
  have hbase :
      star (hatEulerCoupledOperator cutoff y.2 x.2) =
        hatEulerCoupledOperator cutoff x.2 y.2 := by
    have h :=
      congrArg
        (fun M =>
          M x.2 y.2)
        (hatEulerCoupledOperator_isHermitian cutoff).eq
    simpa [Matrix.conjTranspose_apply] using h
  cases x with
  | mk χx ix =>
    cases y with
    | mk χy iy =>
      cases χx <;> cases χy <;>
        simp [chiralHatEulerOperator,
          Chirality.spectralSign,
          Matrix.conjTranspose_apply,
          hbase]

/-- The finite chiral Hat--Euler centered determinant. -/
noncomputable def chiralHatEulerSpectralDet
    (cutoff : ℕ)
    (s : ℂ) : ℂ :=
  finiteSpectralDet
    (chiralHatEulerOperator cutoff)
    (chiralHatEulerOperator_isHermitian cutoff)
    s

/-- Every finite chiral Hat--Euler spectral zero is critical. -/
theorem chiralHatEulerSpectralDet_zero_re
    (cutoff : ℕ)
    {s : ℂ}
    (hzero : chiralHatEulerSpectralDet cutoff s = 0) :
    s.re = (1 / 2 : ℝ) :=
  finiteSpectralDet_zero_re
    (chiralHatEulerOperator cutoff)
    (chiralHatEulerOperator_isHermitian cutoff)
    hzero

end Hat
end EEPRH
