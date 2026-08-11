import EEPRH.HatCohomology

/-!
# Division in the Einstein extension plane

The integral Hat coefficient ring is not a field, so division cannot be
unconditional there.  Over a field `K` for which `X² - 3X + 1` has no root,
the quadratic Hat algebra is a field.  This file records the resulting
inverse/division laws and lifts them to the fixed physical `KCarrier`.

The inverse is not an additional operation invented for the formalization:

`x⁻¹ = N(x)⁻¹ * conjugate(x)`.

As usual in Lean's field hierarchy, `0⁻¹ = 0`.  All cancellation statements
therefore state the required nonzero hypothesis explicitly.
-/

namespace EEPRH
namespace Hat

variable
  {K : Type*}
  [Field K]
  [Fact (RootFree K)]

/-- The norm detects zero in every inert Hat field. -/
theorem norm_eq_zero_iff (x : Coeff K) :
    norm x = 0 ↔ x = 0 :=
  QuadraticAlgebra.norm_eq_zero_iff_eq_zero

/-- Nonzero Hat values have nonzero norm. -/
theorem norm_ne_zero_iff (x : Coeff K) :
    norm x ≠ 0 ↔ x ≠ 0 := by
  simpa only [not_iff_not] using (norm_eq_zero_iff x)

/-- The field inverse is conjugation divided by the Hat norm. -/
theorem inv_eq_norm_smul_conj (x : Coeff K) :
    x⁻¹ = (norm x)⁻¹ • conj x :=
  rfl

/-- Coordinate formula for inversion in the Einstein extension plane. -/
theorem inv_mk (a b : K) :
    (mk a b : Coeff K)⁻¹ =
      mk ((a + 3 * b) / (a * a + 3 * a * b + b * b))
        (-b / (a * a + 3 * a * b + b * b)) := by
  ext <;>
    simp [inv_eq_norm_smul_conj, conj_mk, norm_mk, div_eq_mul_inv] <;>
    ring

/-- Multiplication by a nonzero EEP value and its inverse normalizes to one. -/
theorem mul_inv_normalize
    (x : Coeff K)
    (hx : x ≠ 0) :
    x * x⁻¹ = 1 :=
  mul_inv_cancel₀ hx

/-- Division followed by multiplication recovers the numerator. -/
theorem div_mul_recover
    (x y : Coeff K)
    (hy : y ≠ 0) :
    (x / y) * y = x := by
  exact div_mul_cancel₀ x hy

/-- Multiplication followed by division recovers the numerator. -/
theorem mul_div_recover
    (x y : Coeff K)
    (hy : y ≠ 0) :
    (x * y) / y = x := by
  exact mul_div_cancel_right₀ x hy

/-- Conjugation commutes with field inversion. -/
theorem conj_inv (x : Coeff K) :
    conj x⁻¹ = (conj x)⁻¹ := by
  exact map_inv₀ (starRingEnd (Coeff K)) x

/-- The norm of an inverse is the inverse norm. -/
theorem norm_inv (x : Coeff K) :
    norm x⁻¹ = (norm x)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx, norm]
  · have hn : norm x ≠ 0 := (norm_ne_zero_iff x).2 hx
    apply mul_left_cancel₀ hn
    calc
      norm x * norm x⁻¹ = norm (x * x⁻¹) := by
        rw [map_mul]
      _ = 1 := by rw [mul_inv_cancel₀ hx, map_one]
      _ = norm x * (norm x)⁻¹ := by
        rw [mul_inv_cancel₀ hn]

/-- Physical fixed-carrier inversion. -/
def KCarrier.inverse (x : KCarrier K) :
    KCarrier K :=
  ⟨x.coeff⁻¹⟩

/-- Physical fixed-carrier division. -/
def KCarrier.divide (x y : KCarrier K) :
    KCarrier K :=
  ⟨x.coeff / y.coeff⟩

@[simp]
theorem KCarrier.inverse_coeff (x : KCarrier K) :
    x.inverse.coeff = x.coeff⁻¹ :=
  rfl

@[simp]
theorem KCarrier.divide_coeff (x y : KCarrier K) :
    (x.divide y).coeff = x.coeff / y.coeff :=
  rfl

/-- Fold against the inverse computes semantic division. -/
theorem KCarrier.fold_inverse_coeff
    (h20 : (20 : K) ≠ 0)
    (x y : KCarrier K) :
    (KCarrier.fold x y.inverse).coeff = x.coeff / y.coeff := by
  rw [KCarrier.fold_coeff h20]
  rfl

/-- Fixed-carrier division has the ordinary cancellation law. -/
theorem KCarrier.divide_fold_recover
    (h20 : (20 : K) ≠ 0)
    (x y : KCarrier K)
    (hy : y.coeff ≠ 0) :
    (KCarrier.fold (x.divide y) y).coeff = x.coeff := by
  rw [KCarrier.fold_coeff h20]
  exact div_mul_cancel₀ x.coeff hy

/--
Arithmetic expressions with inversion.  This extends the polynomial circuit
language used by the earlier fixed-carrier theorem.
-/
inductive RationalCircuit (n : ℕ) (A : Type*) where
  | input : Fin n → RationalCircuit n A
  | constant : A → RationalCircuit n A
  | add : RationalCircuit n A → RationalCircuit n A → RationalCircuit n A
  | mul : RationalCircuit n A → RationalCircuit n A → RationalCircuit n A
  | neg : RationalCircuit n A → RationalCircuit n A
  | inv : RationalCircuit n A → RationalCircuit n A

namespace RationalCircuit

/-- Semantic evaluation of a rational EEP expression. -/
def eval
    {n : ℕ}
    {A : Type*}
    [Field A] :
    RationalCircuit n A →
      (Fin n → A) →
      A
  | .input i, xs => xs i
  | .constant a, _ => a
  | .add f g, xs => eval f xs + eval g xs
  | .mul f g, xs => eval f xs * eval g xs
  | .neg f, xs => -eval f xs
  | .inv f, xs => (eval f xs)⁻¹

/-- Fixed-carrier evaluation of a rational EEP expression. -/
def carrierEval
    (h20 : (20 : K) ≠ 0)
    {n : ℕ} :
    RationalCircuit n (Coeff K) →
      (Fin n → KCarrier K) →
      KCarrier K
  | .input i, Cs => Cs i
  | .constant a, _ => ⟨a⟩
  | .add f g, Cs =>
      KCarrier.add (carrierEval h20 f Cs) (carrierEval h20 g Cs)
  | .mul f g, Cs =>
      KCarrier.fold (carrierEval h20 f Cs) (carrierEval h20 g Cs)
  | .neg f, Cs => ⟨-(carrierEval h20 f Cs).coeff⟩
  | .inv f, Cs => (carrierEval h20 f Cs).inverse

/--
Every rational expression evaluates exactly on the same physical carrier.
There is no algebraic depth bound.
-/
theorem carrierEval_correct
    (h20 : (20 : K) ≠ 0)
    {n : ℕ}
    (F : RationalCircuit n (Coeff K))
    (Cs : Fin n → KCarrier K) :
    (carrierEval h20 F Cs).coeff =
      eval F (fun i => (Cs i).coeff) := by
  induction F with
  | input i => rfl
  | constant a => rfl
  | add f g hf hg =>
      simp only [carrierEval, eval, KCarrier.add_coeff]
      rw [hf, hg]
  | mul f g hf hg =>
      simp only [carrierEval, eval]
      rw [KCarrier.fold_coeff h20, hf, hg]
  | neg f hf =>
      simp only [carrierEval, eval]
      rw [hf]
  | inv f hf =>
      simp only [carrierEval, eval, KCarrier.inverse_coeff]
      rw [hf]

end RationalCircuit

end Hat
end EEPRH
