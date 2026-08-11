import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# The Hat quadratic coefficient algebra

This file is the concrete coefficient layer used by the Einstein extension
plane.  It formalizes

`O_H = R[η] / (η² - 3η + 1)`

as Mathlib's quadratic algebra with `η² = -1 + 3η`.  Unlike the abstract EEP
interfaces elsewhere in this project, the operations below are executable
two-coordinate formulas.

Over a field `K`, the same two-coordinate type is a field whenever the Hat
polynomial has no root in `K`.  In particular, this is the exact condition
used by the inert-prime residue family.
-/

namespace EEPRH
namespace Hat

open scoped QuadraticAlgebra

/-- The Hat quadratic algebra over a commutative ring. -/
abbrev Coeff (R : Type*) [CommRing R] :=
  QuadraticAlgebra R (-1 : R) (3 : R)

/-- The Hat inflation coordinate `η`. -/
def eta {R : Type*} [CommRing R] : Coeff R :=
  QuadraticAlgebra.omega

/-- Coordinate constructor: `mk a b = a + bη`. -/
def mk {R : Type*} [CommRing R] (a b : R) : Coeff R :=
  ⟨a, b⟩

@[simp]
theorem mk_re
    {R : Type*} [CommRing R] (a b : R) :
    (mk a b : Coeff R).re = a :=
  rfl

@[simp]
theorem mk_im
    {R : Type*} [CommRing R] (a b : R) :
    (mk a b : Coeff R).im = b :=
  rfl

@[simp]
theorem eta_re
    {R : Type*} [CommRing R] :
    (eta : Coeff R).re = 0 :=
  rfl

@[simp]
theorem eta_im
    {R : Type*} [CommRing R] :
    (eta : Coeff R).im = 1 :=
  rfl

/-- The defining Hat relation `η² - 3η + 1 = 0`. -/
theorem eta_relation
    {R : Type*} [CommRing R] :
    (eta : Coeff R) * eta - 3 * eta + 1 = 0 := by
  ext <;> simp [eta]

/-- The multiplication formula from the EEP paper. -/
theorem mk_mul_mk
    {R : Type*} [CommRing R]
    (a b c d : R) :
    (mk a b : Coeff R) * mk c d =
      mk (a * c - b * d) (a * d + b * c + 3 * b * d) := by
  ext <;> simp [mk] <;> ring

/-- Quadratic conjugation sends `a + bη` to `(a+3b)-bη`. -/
def conj
    {R : Type*} [CommRing R] :
    Coeff R → Coeff R :=
  star

@[simp]
theorem conj_mk
    {R : Type*} [CommRing R]
    (a b : R) :
    conj (mk a b : Coeff R) = mk (a + 3 * b) (-b) := by
  rfl

@[simp]
theorem conj_eta
    {R : Type*} [CommRing R] :
    conj (eta : Coeff R) = 3 - eta := by
  ext <;> simp [conj, eta]

@[simp]
theorem conj_conj
    {R : Type*} [CommRing R]
    (x : Coeff R) :
    conj (conj x) = x :=
  star_star x

@[simp]
theorem conj_add
    {R : Type*} [CommRing R]
    (x y : Coeff R) :
    conj (x + y) = conj x + conj y :=
  star_add x y

@[simp]
theorem conj_mul
    {R : Type*} [CommRing R]
    (x y : Coeff R) :
    conj (x * y) = conj x * conj y :=
  map_mul (starRingEnd (Coeff R)) x y

/-- The Hat norm `N(a+bη)=a²+3ab+b²`. -/
def norm
    {R : Type*} [CommRing R] :
    Coeff R →* R :=
  QuadraticAlgebra.norm

@[simp]
theorem norm_mk
    {R : Type*} [CommRing R]
    (a b : R) :
    norm (mk a b : Coeff R) = a * a + 3 * a * b + b * b := by
  simp [norm, QuadraticAlgebra.norm_def]

/-- The physical cross-unit `δ = -6 + 4η`. -/
def delta
    {R : Type*} [CommRing R] :
    Coeff R :=
  mk (-6) 4

/-- The integral norm of the physical cross-unit is `-20`. -/
@[simp]
theorem norm_delta :
    norm (delta : Coeff ℤ) = -20 := by
  norm_num [delta, norm_mk]

/-- The same norm identity over an arbitrary commutative ring. -/
@[simp]
theorem norm_delta_general
    {R : Type*} [CommRing R] :
    norm (delta : Coeff R) = (-20 : R) := by
  simp [delta, norm_mk]
  ring

/-- The algebraic deflation coordinate `η⁻¹ = 3-η`. -/
def etaInv
    {R : Type*} [CommRing R] :
  Coeff R :=
  3 - eta

@[simp]
theorem conj_etaInv
    {R : Type*} [CommRing R] :
    conj (etaInv : Coeff R) = eta := by
  ext <;> simp [conj, etaInv, eta]

@[simp]
theorem eta_mul_etaInv
    {R : Type*} [CommRing R] :
    (eta : Coeff R) * etaInv = 1 := by
  ext <;> simp [eta, etaInv]

@[simp]
theorem etaInv_mul_eta
    {R : Type*} [CommRing R] :
    (etaInv : Coeff R) * eta = 1 := by
  rw [mul_comm, eta_mul_etaInv]

/-- The no-root condition making the Hat quadratic algebra a field. -/
def RootFree (K : Type*) [Field K] : Prop :=
  ∀ r : K, r ^ 2 ≠ (-1 : K) + 3 * r

/--
Expose the named Hat no-root condition in the exact form expected by
Mathlib's quadratic-algebra field instance.
-/
instance rootFreePolynomialFact
    (K : Type*)
    [Field K]
    [Fact (RootFree K)] :
    Fact (∀ r : K, r ^ 2 ≠ (-1 : K) + 3 * r) :=
  ⟨(Fact.out : RootFree K)⟩

/-- A residue modulus in the inert Hat congruence classes. -/
def AdmittedPrime (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)

/--
For every odd prime in the two inert classes modulo five, the Hat polynomial
has no root.  The proof is the exact quadratic-reciprocity argument:
a root of `r²-3r+1` would make the discriminant `5` a square, while
`(5/p)=(p/5)=-1` for `p ≡ 2,3 (mod 5)`.
-/
theorem rootFree_of_mod_five
    (p : ℕ)
    [Fact p.Prime]
    (hne : p ≠ 2)
    (hmod : p % 5 = 2 ∨ p % 5 = 3) :
    RootFree (ZMod p) := by
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hleg : legendreSym p (5 : ℤ) = -1 := by
    rcases hmod with hp2 | hp3
    · calc
        legendreSym p (5 : ℤ) = legendreSym 5 (p : ℤ) := by
          simpa using
            (legendreSym.quadratic_reciprocity_one_mod_four
              (p := 5) (q := p) (by norm_num) hne)
        _ = legendreSym 5 ((p : ℤ) % 5) := legendreSym.mod 5 p
        _ = -1 := by
          have hi : (p : ℤ) % 5 = 2 := by
            exact_mod_cast hp2
          rw [hi]
          norm_num
    · calc
        legendreSym p (5 : ℤ) = legendreSym 5 (p : ℤ) := by
          simpa using
            (legendreSym.quadratic_reciprocity_one_mod_four
              (p := 5) (q := p) (by norm_num) hne)
        _ = legendreSym 5 ((p : ℤ) % 5) := legendreSym.mod 5 p
        _ = -1 := by
          have hi : (p : ℤ) % 5 = 3 := by
            exact_mod_cast hp3
          rw [hi]
          norm_num
  have hns : ¬ IsSquare (5 : ZMod p) := by
    simpa using (legendreSym.eq_neg_one_iff p).mp hleg
  intro r hr
  apply hns
  refine ⟨2 * r - 3, ?_⟩
  calc
    (5 : ZMod p) = 4 * r ^ 2 - 12 * r + 9 := by
      rw [hr]
      ring
    _ = (2 * r - 3) * (2 * r - 3) := by ring

/-- The physical denominator `20` survives at every admitted odd prime. -/
theorem twenty_ne_zero_of_mod_five
    (p : ℕ)
    [Fact p.Prime]
    (hne : p ≠ 2)
    (hmod : p % 5 = 2 ∨ p % 5 = 3) :
    (20 : ZMod p) ≠ 0 := by
  change ((20 : ℕ) : ZMod p) ≠ 0
  intro hzero
  have hd : p ∣ 20 :=
    (ZMod.natCast_eq_zero_iff 20 p).mp hzero
  have hfac : p ∣ 2 * (2 * 5) := by
    norm_num at hd ⊢
    exact hd
  rcases (Fact.out : p.Prime).dvd_mul.mp hfac with hp2 | hp10
  · rcases
      (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hp2 with
      hp1 | hp2eq
    · exact (Fact.out : p.Prime).ne_one hp1
    · exact hne hp2eq
  · rcases (Fact.out : p.Prime).dvd_mul.mp hp10 with hp2 | hp5
    · rcases
        (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hp2 with
        hp1 | hp2eq
      · exact (Fact.out : p.Prime).ne_one hp1
      · exact hne hp2eq
    · rcases
        (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hp5 with
        hp1 | hp5eq
      · exact (Fact.out : p.Prime).ne_one hp1
      · subst p
        norm_num at hmod

/--
The concrete residue carrier.  Mathlib supplies its field instance from the
displayed no-root certificate.
-/
abbrev Residue
    (p : ℕ)
    [Fact p.Prime]
    [Fact (RootFree (ZMod p))] :=
  Coeff (ZMod p)

/-- The first residue example is the exact `F₉` Hat field. -/
theorem rootFree_three : RootFree (ZMod 3) := by
  change ∀ r : ZMod 3, r ^ 2 ≠ -1 + 3 * r
  decide

instance : Fact (RootFree (ZMod 3)) :=
  ⟨rootFree_three⟩

/-- `η²+1=0` in the first Hat residue field `F₉`. -/
example :
    (eta : Residue 3) ^ 2 + 1 = 0 := by
  ext <;> decide

end Hat
end EEPRH
