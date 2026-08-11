import EEPRH.Analytic.SpectralLimit
import EEPRH.EEPHatEulerOperator
import Mathlib.Data.Fintype.EquivFin

/-!
# The explicit Hat--Euler finite spectral candidate

This module packages the source-derived coupled Hat--prime operators as the
finite family expected by the analytic spectral-limit theorem.

All algebraic fields of `FiniteHermitianSpectralFamily` are now supplied:

* cutoff-dependent finite dimensions;
* explicit operators;
* Hermiticity;
* an entire zero-free normalization.

The normalization is initially `1`.  The module deliberately does not assert
locally uniform convergence to `eepXi`.  Constructing the canonical completed
normalization and proving that convergence is the remaining RH-strength
analytic theorem.
-/

namespace EEPRH
namespace Hat

/-- Canonical finite indexing of one coupled Hat--prime cutoff. -/
noncomputable def hatPrimeIndexEquivFin (cutoff : ℕ) :
    HatPrimeIndex cutoff ≃
      Fin (Fintype.card (HatPrimeIndex cutoff)) :=
  Fintype.equivFin (HatPrimeIndex cutoff)

/-- The coupled operator reindexed onto the standard finite carrier. -/
noncomputable def hatEulerCoupledFinOperator
    (cutoff : ℕ) :
    Matrix
      (Fin (Fintype.card (HatPrimeIndex cutoff)))
      (Fin (Fintype.card (HatPrimeIndex cutoff)))
      ℂ :=
  (hatEulerCoupledOperator cutoff).reindex
    (hatPrimeIndexEquivFin cutoff)
    (hatPrimeIndexEquivFin cutoff)

/-- Reindexing preserves the source-derived Hermiticity proof. -/
theorem hatEulerCoupledFinOperator_isHermitian
    (cutoff : ℕ) :
    (hatEulerCoupledFinOperator cutoff).IsHermitian := by
  exact
    (hatEulerCoupledOperator_isHermitian cutoff).reindex
      (hatPrimeIndexEquivFin cutoff)

/--
The explicit finite Hat--Euler Hermitian family.

The unit normalizer records the uncompleted candidate.  A later construction
may replace it by a canonically derived zero-free entire normalization.
-/
noncomputable def hatEulerFiniteSpectralFamily :
    FiniteHermitianSpectralFamily where
  dimension := fun cutoff =>
    Fintype.card (HatPrimeIndex cutoff)
  operator := hatEulerCoupledFinOperator
  hermitian := hatEulerCoupledFinOperator_isHermitian
  normalizer := fun _ _ => 1
  normalizer_entire := by
    intro cutoff
    fun_prop
  normalizer_ne_zero := by
    intro cutoff s
    norm_num

/-- Every zero of every explicit finite Hat--Euler approximant is critical. -/
theorem hatEulerFiniteSpectralFamily_approximant_zero_re
    (cutoff : ℕ)
    {s : ℂ}
    (hzero :
      hatEulerFiniteSpectralFamily.approximant cutoff s = 0) :
    s.re = (1 / 2 : ℝ) := by
  have hs :
      hatEulerFiniteSpectralFamily.rawDeterminant cutoff s = 0 := by
    simpa [FiniteHermitianSpectralFamily.approximant,
      hatEulerFiniteSpectralFamily] using hzero
  exact finiteSpectralDet_zero_re
    (hatEulerFiniteSpectralFamily.operator cutoff)
    (hatEulerFiniteSpectralFamily.hermitian cutoff)
    hs

/-!
## Chirality-completed candidate

The preferred candidate uses the two native Hat sectors as opposite spectral
polarizations.  This makes reflection symmetry part of the finite operator
rather than adding an external sign copy.
-/

/-- Canonical finite indexing of the chiral coupled cutoff. -/
noncomputable def chiralHatPrimeIndexEquivFin (cutoff : ℕ) :
    ChiralHatPrimeIndex cutoff ≃
      Fin (Fintype.card (ChiralHatPrimeIndex cutoff)) :=
  Fintype.equivFin (ChiralHatPrimeIndex cutoff)

/-- The chiral coupled operator on the standard finite carrier. -/
noncomputable def chiralHatEulerFinOperator
    (cutoff : ℕ) :
    Matrix
      (Fin (Fintype.card (ChiralHatPrimeIndex cutoff)))
      (Fin (Fintype.card (ChiralHatPrimeIndex cutoff)))
      ℂ :=
  (chiralHatEulerOperator cutoff).reindex
    (chiralHatPrimeIndexEquivFin cutoff)
    (chiralHatPrimeIndexEquivFin cutoff)

/-- Reindexing preserves chiral Hat--Euler Hermiticity. -/
theorem chiralHatEulerFinOperator_isHermitian
    (cutoff : ℕ) :
    (chiralHatEulerFinOperator cutoff).IsHermitian := by
  exact
    (chiralHatEulerOperator_isHermitian cutoff).reindex
      (chiralHatPrimeIndexEquivFin cutoff)

/-- The preferred explicit chirality-completed finite spectral family. -/
noncomputable def chiralHatEulerFiniteSpectralFamily :
    FiniteHermitianSpectralFamily where
  dimension := fun cutoff =>
    Fintype.card (ChiralHatPrimeIndex cutoff)
  operator := chiralHatEulerFinOperator
  hermitian := chiralHatEulerFinOperator_isHermitian
  normalizer := fun _ _ => 1
  normalizer_entire := by
    intro cutoff
    fun_prop
  normalizer_ne_zero := by
    intro cutoff s
    norm_num

/-- Every finite zero of the preferred chiral candidate is critical. -/
theorem chiralHatEulerFiniteSpectralFamily_approximant_zero_re
    (cutoff : ℕ)
    {s : ℂ}
    (hzero :
      chiralHatEulerFiniteSpectralFamily.approximant cutoff s = 0) :
    s.re = (1 / 2 : ℝ) := by
  have hs :
      chiralHatEulerFiniteSpectralFamily.rawDeterminant cutoff s = 0 := by
    simpa [FiniteHermitianSpectralFamily.approximant,
      chiralHatEulerFiniteSpectralFamily] using hzero
  exact finiteSpectralDet_zero_re
    (chiralHatEulerFiniteSpectralFamily.operator cutoff)
    (chiralHatEulerFiniteSpectralFamily.hermitian cutoff)
    hs

end Hat
end EEPRH
