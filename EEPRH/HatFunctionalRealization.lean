import EEPRH.HatRoute

/-!
# Exact functional realization and circuit correctness

This file packages the algebraic interface used by the EEP paper.  It makes
the conditional boundary explicit:

* `FunctionalRealization` contains one fixed ciphertext type and exact public
  addition, multiplication, negation, and rerandomization laws;
* `eval_correct` proves arbitrary arithmetic-circuit correctness by structural
  induction; and
* `Route.clearFunctionalRealization` instantiates the interface with the clear
  secret-route quotient.

The clear instantiation is intentionally transparent.  Replacing its carrier
by an opaque serialization while retaining these laws is the cryptographic
`Q-HCFI±` realization problem; Lean can verify the consequences of those laws,
but it cannot manufacture or certify computational hardness from algebraic
equalities alone.
-/

namespace EEPRH
namespace Hat

universe u v w

/--
One exact, fixed-carrier realization of ring arithmetic.

Every evaluator returns the same `Ciphertext` type.  `rerandomize` may change
the representative, but it must preserve its semantic chart.
-/
structure FunctionalRealization
    (A : Type u)
    [CommRing A] where
  Ciphertext : Type v
  chart : Ciphertext → A
  constant : A → Ciphertext
  add : Ciphertext → Ciphertext → Ciphertext
  mul : Ciphertext → Ciphertext → Ciphertext
  neg : Ciphertext → Ciphertext
  Randomness : Type w
  rerandomize : Ciphertext → Randomness → Ciphertext
  chart_constant :
    ∀ a : A, chart (constant a) = a
  chart_add :
    ∀ C D : Ciphertext,
      chart (add C D) = chart C + chart D
  chart_mul :
    ∀ C D : Ciphertext,
      chart (mul C D) = chart C * chart D
  chart_neg :
    ∀ C : Ciphertext,
      chart (neg C) = -chart C
  chart_rerandomize :
    ∀ (C : Ciphertext) (r : Randomness),
      chart (rerandomize C r) = chart C

namespace FunctionalRealization

variable
  {A : Type*}
  [CommRing A]
  (E : FunctionalRealization A)

/-- Evaluate a semantic arithmetic circuit on fixed-carrier ciphertexts. -/
def eval
    {n : ℕ} :
    Route.Circuit n A →
      (Fin n → E.Ciphertext) →
      E.Ciphertext
  | .input i, Cs => Cs i
  | .constant a, _ => E.constant a
  | .add f g, Cs => E.add (eval f Cs) (eval g Cs)
  | .mul f g, Cs => E.mul (eval f Cs) (eval g Cs)
  | .neg f, Cs => E.neg (eval f Cs)

/--
Exact correctness for every finite arithmetic circuit.  The proof has no
depth budget and no approximation or noise hypothesis.
-/
theorem eval_correct
    {n : ℕ}
    (F : Route.Circuit n A)
    (Cs : Fin n → E.Ciphertext) :
    E.chart (E.eval F Cs) =
      Route.Circuit.eval F (fun i => E.chart (Cs i)) := by
  induction F with
  | input i => rfl
  | constant a =>
      exact E.chart_constant a
  | add f g hf hg =>
      simp only [eval, Route.Circuit.eval]
      rw [E.chart_add, hf, hg]
  | mul f g hf hg =>
      simp only [eval, Route.Circuit.eval]
      rw [E.chart_mul, hf, hg]
  | neg f hf =>
      simp only [eval, Route.Circuit.eval]
      rw [E.chart_neg, hf]

/-- Rerandomization after an arbitrary evaluation preserves its result. -/
theorem rerandomize_eval_correct
    {n : ℕ}
    (F : Route.Circuit n A)
    (Cs : Fin n → E.Ciphertext)
    (r : E.Randomness) :
    E.chart (E.rerandomize (E.eval F Cs) r) =
      Route.Circuit.eval F (fun i => E.chart (Cs i)) := by
  rw [E.chart_rerandomize, E.eval_correct]

end FunctionalRealization

/--
The transparent physical Hat realization: ciphertexts are the rank-four
`K`-carrier values, and multiplication is the normalized cup/Fold operation.

This is the direct bridge from the earlier Hat cohomology construction to the
general arbitrary-circuit theorem.  Its rerandomization is intentionally the
identity; hiding is supplied only after replacing this transparent carrier by
an opaque realization.
-/
def cupFunctionalRealization
    {K : Type*}
    [Field K]
    (h20 : (20 : K) ≠ 0) :
    FunctionalRealization (Coeff K) where
  Ciphertext := KCarrier K
  chart := KCarrier.coeff
  constant a := ⟨a⟩
  add := KCarrier.add
  mul := KCarrier.fold
  neg := fun C => ⟨-C.coeff⟩
  Randomness := Unit
  rerandomize C _ := C
  chart_constant _ := rfl
  chart_add _ _ := rfl
  chart_mul C D := KCarrier.fold_coeff h20 C D
  chart_neg _ := rfl
  chart_rerandomize _ _ := rfl

/--
The physical Hat cup/Fold carrier evaluates every finite arithmetic circuit
exactly, at arbitrary depth, without leaving its fixed carrier type.
-/
theorem cup_eval_correct
    {K : Type*}
    [Field K]
    (h20 : (20 : K) ≠ 0)
    {n : ℕ}
    (F : Route.Circuit n (Coeff K))
    (Cs : Fin n → KCarrier K) :
    ((cupFunctionalRealization h20).eval F Cs).coeff =
      Route.Circuit.eval F (fun i => (Cs i).coeff) :=
  (cupFunctionalRealization h20).eval_correct F Cs

namespace Route

/--
The transparent clear-route realization.  It proves that the semantic quotient
and fixed-width arithmetic exist.  It is not an opaque or secure
serialization.
-/
noncomputable def clearFunctionalRealization
    {A B : Type*}
    [CommRing A] [CommRing B]
    {L : ℕ}
    (φ : B →+* A)
    (hφ : Function.Surjective φ)
    (ρ : Fin L) :
    FunctionalRealization A where
  Ciphertext := Clear L B
  chart := character φ ρ
  constant a :=
    Classical.choose (character_surjective φ hφ ρ a)
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  Randomness := Kernel φ ρ
  rerandomize C Z := C + Z.1
  chart_constant a :=
    Classical.choose_spec (character_surjective φ hφ ρ a)
  chart_add C D := by simp
  chart_mul C D := by simp
  chart_neg C := by simp
  chart_rerandomize C Z :=
    rerandomize_preserves φ ρ C Z

/-- The clear route therefore evaluates every arithmetic circuit exactly. -/
theorem clear_eval_correct
    {A B : Type*}
    [CommRing A] [CommRing B]
    {L n : ℕ}
    (φ : B →+* A)
    (hφ : Function.Surjective φ)
    (ρ : Fin L)
    (F : Circuit n A)
    (Cs : Fin n → Clear L B) :
    character φ ρ
        ((clearFunctionalRealization φ hφ ρ).eval F Cs) =
      Circuit.eval F (fun i => character φ ρ (Cs i)) :=
  (clearFunctionalRealization φ hφ ρ).eval_correct F Cs

/--
The paper's concrete transparent `m × L` cyclic-route realization:
each lane is `A[Z/mZ]`, the secret character evaluates its selected lane at
the clock unit `s`, and all public arithmetic is exact cyclic convolution.
-/
noncomputable def cyclicRouteFunctionalRealization
    {A : Type*}
    [CommRing A]
    (m L : ℕ)
    (s : Aˣ)
    (hs : s ^ m = 1)
    (ρ : Fin L) :
    FunctionalRealization A :=
  clearFunctionalRealization
    (cyclicCharacter m s hs)
    (cyclicCharacter_surjective m s hs)
    ρ

/-- Arbitrary-circuit correctness for the concrete cyclic route. -/
theorem cyclicRoute_eval_correct
    {A : Type*}
    [CommRing A]
    (m L : ℕ)
    (s : Aˣ)
    (hs : s ^ m = 1)
    (ρ : Fin L)
    {n : ℕ}
    (F : Circuit n A)
    (Cs : Fin n → Clear L (CyclicCell A m)) :
    character (cyclicCharacter m s hs) ρ
        ((cyclicRouteFunctionalRealization m L s hs ρ).eval F Cs) =
      Circuit.eval F
        (fun i => character (cyclicCharacter m s hs) ρ (Cs i)) :=
  (cyclicRouteFunctionalRealization m L s hs ρ).eval_correct F Cs

end Route

end Hat
end EEPRH
