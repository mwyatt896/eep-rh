import EEPRH.HatFunctionalRealization
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Finite Euler products as exact Hat Fold cascades

This module is the first analytic bridge from the already constructed
fixed-carrier Hat arithmetic to the classical Euler product.

For a complex scalar `z`, `complexLine z` is the scalar line inside the
quadratic Hat coefficient plane.  Folding a finite list of such elements is
proved to return their ordinary complex product on that same line.  Applying
this to the prime Euler factors gives a genuine Hat Fold cascade at every
finite cutoff.  Mathlib's Euler-product theorem then proves that the decoded
cascades converge to `riemannZeta s` on `1 < re s`.

No zero-location statement, Riemann-hypothesis premise, or abstract
`EulerEEPRealization` is used here.
-/

namespace EEPRH
namespace Hat

open Complex Filter Nat Topology

/-- The ordinary complex scalar line inside the Einstein coefficient plane. -/
def complexLine (z : ℂ) : Coeff ℂ :=
  mk z 0

@[simp]
theorem complexLine_re (z : ℂ) :
    (complexLine z).re = z :=
  rfl

@[simp]
theorem complexLine_im (z : ℂ) :
    (complexLine z).im = 0 :=
  rfl

/-- The scalar line is closed under the native EEP product. -/
@[simp]
theorem complexLine_mul (z w : ℂ) :
    complexLine z * complexLine w = complexLine (z * w) := by
  rw [complexLine, complexLine, complexLine, mk_mul_mk]
  simp

/-- A left-associated finite cascade of native fixed-carrier Hat Folds. -/
noncomputable def foldList : List ℂ → KCarrier ℂ
  | [] => ⟨complexLine 1⟩
  | z :: zs => KCarrier.fold ⟨complexLine z⟩ (foldList zs)

/-- Every finite Hat Fold cascade decodes to the corresponding product. -/
@[simp]
theorem foldList_coeff (zs : List ℂ) :
    (foldList zs).coeff = complexLine zs.prod := by
  induction zs with
  | nil =>
      rfl
  | cons z zs ih =>
      simp only [foldList]
      rw [KCarrier.fold_coeff (by norm_num : (20 : ℂ) ≠ 0), ih]
      exact complexLine_mul z zs.prod

/-- The classical Euler factor belonging to a natural prime. -/
noncomputable def primeEulerFactor (s : ℂ) (p : ℕ) : ℂ :=
  (1 - (p : ℂ) ^ (-s))⁻¹

/--
The finite prime product evaluated as a same-carrier Hat Fold cascade.
-/
noncomputable def primeFold (cutoff : ℕ) (s : ℂ) : KCarrier ℂ :=
  foldList ((primesBelow cutoff).toList.map (primeEulerFactor s))

/-- Decoding the finite Hat cascade gives the ordinary finite Euler product. -/
theorem primeFold_coeff
    (cutoff : ℕ)
    (s : ℂ) :
    (primeFold cutoff s).coeff =
      complexLine
        ((primesBelow cutoff).prod (primeEulerFactor s)) := by
  rw [primeFold, foldList_coeff]
  congr 1
  simp

/-- The physical scalar coordinate of the Hat cascade is the Euler product. -/
theorem primeFold_re
    (cutoff : ℕ)
    (s : ℂ) :
    (primeFold cutoff s).coeff.re =
      (primesBelow cutoff).prod (primeEulerFactor s) := by
  rw [primeFold_coeff]
  rfl

/--
On the Euler half-plane, the exact finite Hat Fold cascades converge to the
classical Riemann zeta function.
-/
theorem primeFold_tendsto_riemannZeta
    {s : ℂ}
    (hs : 1 < s.re) :
    Tendsto
        (fun cutoff : ℕ => (primeFold cutoff s).coeff.re)
        atTop
        (𝓝 (riemannZeta s)) := by
  rw [show
      (fun cutoff : ℕ => (primeFold cutoff s).coeff.re) =
        (fun cutoff : ℕ =>
          ∏ p ∈ primesBelow cutoff, (1 - (p : ℂ) ^ (-s))⁻¹) by
    funext cutoff
    rw [primeFold_re]
    apply Finset.prod_congr rfl
    intro p hp
    rfl]
  exact riemannZeta_eulerProduct hs

end Hat
end EEPRH
