import EEPRH.HatFixedCarrierFold
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# The clear secret-route quotient

This file formalizes the representation-independent algebra underlying the
`Kᶜ` route construction.

A concrete clock lane is any commutative ring `B` equipped with a surjective
ring character `φ : B →+* A`.  The paper's
`A[X]/(X^m-1) → A`, `X ↦ s`, is one instance.  An `L`-lane route is a
fixed-width vector in `B^L`; the secret route selects one lane `ρ` and applies
`φ`.

The results below prove, without a hiding assumption:

* the selected route is a surjective ring homomorphism;
* its zero fibre is a two-sided ideal;
* translating that kernel gives a bijection onto every semantic fibre; and
* evaluation of every arithmetic circuit commutes exactly with the route.

The opaque serialization and its computational security are deliberately not
assumed or claimed here.
-/

namespace EEPRH
namespace Hat
namespace Route

/-- The paper's cyclic clock cell `A[X]/(X^m-1)` as a cyclic group algebra. -/
abbrev CyclicCell
    (A : Type*)
    [CommRing A]
    (m : ℕ) :=
  AddMonoidAlgebra A (ZMod m)

/--
The clock character `k ↦ s^k`, defined intrinsically on `Z/mZ`.
The unit equation `s^m=1` is exactly what makes the exponent independent of
the selected integer representative.
-/
noncomputable def cyclicExponent
    {A : Type*}
    [CommRing A]
    (m : ℕ)
    (s : Aˣ)
    (hs : s ^ m = 1) :
    Multiplicative (ZMod m) →* A := by
  let zpow : ℤ →+ Additive Aˣ :=
    { toFun := fun z => z • Additive.ofMul s
      map_zero' := by simp
      map_add' := by
        intro x y
        simp [add_zsmul] }
  let f : ZMod m →+ Additive Aˣ :=
    (ZMod.lift m) ⟨zpow, by
      change (m : ℤ) • Additive.ofMul s = 0
      change Additive.ofMul (s ^ m) = Additive.ofMul 1
      rw [hs]⟩
  exact
    (Units.coeHom A).comp
      (AddMonoidHom.toMultiplicative f)

/-- Evaluation `A[Z/mZ] → A` at the secret clock phase `s`. -/
noncomputable def cyclicCharacter
    {A : Type*}
    [CommRing A]
    (m : ℕ)
    (s : Aˣ)
    (hs : s ^ m = 1) :
    CyclicCell A m →+* A :=
  ((AddMonoidAlgebra.lift A A (ZMod m))
    (cyclicExponent m s hs)).toRingHom

/-- Constant clock polynomials prove the cyclic character is surjective. -/
theorem cyclicCharacter_surjective
    {A : Type*}
    [CommRing A]
    (m : ℕ)
    (s : Aˣ)
    (hs : s ^ m = 1) :
    Function.Surjective (cyclicCharacter m s hs) := by
  intro a
  refine ⟨AddMonoidAlgebra.single 0 a, ?_⟩
  simp [cyclicCharacter, AddMonoidAlgebra.lift_single, cyclicExponent]

/-- A fixed-width `L`-lane clear route. -/
abbrev Clear
    (L : ℕ)
    (B : Type*)
    [CommRing B] :=
  Fin L → B

/--
The secret selected-lane character.  Multiplication on `Clear L B` is
pointwise; cyclic convolution is obtained by choosing the lane cell `B` to be
the cyclic group algebra or the quotient `A[X]/(X^m-1)`.
-/
def character
    {A B : Type*}
    [CommRing A] [CommRing B]
    {L : ℕ}
    (φ : B →+* A)
    (ρ : Fin L) :
    Clear L B →+* A where
  toFun C := φ (C ρ)
  map_one' := by simp
  map_mul' C D := by simp
  map_zero' := by simp
  map_add' C D := by simp

/-- A constant in the selected lane gives a preimage of a semantic value. -/
def selectedLift
    {B : Type*}
    [CommRing B]
    {L : ℕ}
    (ρ : Fin L)
    (b : B) :
    Clear L B :=
  fun j => if j = ρ then b else 0

@[simp]
theorem selectedLift_at
    {B : Type*}
    [CommRing B]
    {L : ℕ}
    (ρ : Fin L)
    (b : B) :
    selectedLift ρ b ρ = b := by
  simp [selectedLift]

/-- Surjectivity of the cell character implies surjectivity of the route. -/
theorem character_surjective
    {A B : Type*}
    [CommRing A] [CommRing B]
    {L : ℕ}
    (φ : B →+* A)
    (hφ : Function.Surjective φ)
    (ρ : Fin L) :
    Function.Surjective (character φ ρ) := by
  intro a
  obtain ⟨b, hb⟩ := hφ a
  exact ⟨selectedLift ρ b, by simpa [character] using hb⟩

/-- The semantic fibre over `a`. -/
abbrev Fibre
    {A B : Type*}
    [CommRing A] [CommRing B]
    {L : ℕ}
    (φ : B →+* A)
    (ρ : Fin L)
    (a : A) :=
  {C : Clear L B // character φ ρ C = a}

/-- The hidden-zero fibre, i.e. the kernel ideal as a carrier type. -/
abbrev Kernel
    {A B : Type*}
    [CommRing A] [CommRing B]
    {L : ℕ}
    (φ : B →+* A)
    (ρ : Fin L) :=
  RingHom.ker (character φ ρ)

/--
Translation by one representative is an exact equivalence between the kernel
and its semantic fibre.  On finite carriers this proves exact uniform
clear-fibre freshness, because an equivalence transports the uniform
distribution to the uniform distribution.
-/
def kernelEquivFibre
    {A B : Type*}
    [CommRing A] [CommRing B]
    {L : ℕ}
    (φ : B →+* A)
    (ρ : Fin L)
    {a : A}
    (C : Fibre φ ρ a) :
    Kernel φ ρ ≃ Fibre φ ρ a where
  toFun Z := by
    refine ⟨C.1 + Z.1, ?_⟩
    simp only [map_add, C.2]
    rw [Z.2, add_zero]
  invFun D := by
    refine ⟨D.1 - C.1, RingHom.mem_ker.mpr ?_⟩
    rw [map_sub, D.2, C.2, sub_self]
  left_inv Z := by
    apply Subtype.ext
    change C.1 + (Z.1) - C.1 = Z.1
    abel
  right_inv D := by
    apply Subtype.ext
    change C.1 + (D.1 - C.1) = D.1
    abel

/-- Every semantic fibre is nonempty when the character is surjective. -/
theorem fibre_nonempty
    {A B : Type*}
    [CommRing A] [CommRing B]
    {L : ℕ}
    (φ : B →+* A)
    (hφ : Function.Surjective φ)
    (ρ : Fin L)
    (a : A) :
    Nonempty (Fibre φ ρ a) := by
  obtain ⟨C, hC⟩ := character_surjective φ hφ ρ a
  exact ⟨⟨C, hC⟩⟩

/-- Arithmetic circuits over a commutative ring. -/
inductive Circuit (n : ℕ) (R : Type*) where
  | input : Fin n → Circuit n R
  | constant : R → Circuit n R
  | add : Circuit n R → Circuit n R → Circuit n R
  | mul : Circuit n R → Circuit n R → Circuit n R
  | neg : Circuit n R → Circuit n R

namespace Circuit

/-- Exact evaluation of one arithmetic circuit. -/
def eval
    {n : ℕ}
    {R : Type*}
    [CommRing R] :
    Circuit n R → (Fin n → R) → R
  | input i, xs => xs i
  | constant c, _ => c
  | add f g, xs => eval f xs + eval g xs
  | mul f g, xs => eval f xs * eval g xs
  | neg f, xs => -eval f xs

/-- Map the constants of a circuit through a function. -/
def map
    {n : ℕ}
    {R S : Type*}
    (f : R → S) :
    Circuit n R → Circuit n S
  | input i => input i
  | constant c => constant (f c)
  | add p q => add (map f p) (map f q)
  | mul p q => mul (map f p) (map f q)
  | neg p => neg (map f p)

/-- Ring homomorphisms commute with arbitrary arithmetic-circuit evaluation. -/
theorem hom_eval
    {n : ℕ}
    {R S : Type*}
    [CommRing R] [CommRing S]
    (ψ : R →+* S)
    (F : Circuit n R)
    (xs : Fin n → R) :
    ψ (eval F xs) =
      eval (F.map ψ) (fun i => ψ (xs i)) := by
  induction F with
  | input i => rfl
  | constant c => rfl
  | add f g hf hg =>
      simp [eval, map, hf, hg]
  | mul f g hf hg =>
      simp [eval, map, hf, hg]
  | neg f hf =>
      simp [eval, map, hf]

end Circuit

/--
Exact clear-route correctness for circuits of arbitrary finite depth.

The evaluated object remains one element of the same fixed type `Clear L B`;
there is no level index, degree-expanded carrier, approximation error, or
decryption radius in this statement.
-/
theorem character_eval
    {A B : Type*}
    [CommRing A] [CommRing B]
    {L n : ℕ}
    (φ : B →+* A)
    (ρ : Fin L)
    (F : Circuit n (Clear L B))
    (xs : Fin n → Clear L B) :
    character φ ρ (Circuit.eval F xs) =
      Circuit.eval (F.map (character φ ρ))
        (fun i => character φ ρ (xs i)) :=
  Circuit.hom_eval (character φ ρ) F xs

/--
Rerandomizing by a kernel element preserves the semantic value exactly.
-/
theorem rerandomize_preserves
    {A B : Type*}
    [CommRing A] [CommRing B]
    {L : ℕ}
    (φ : B →+* A)
    (ρ : Fin L)
    (C : Clear L B)
    (Z : Kernel φ ρ) :
    character φ ρ (C + Z.1) = character φ ρ C := by
  have hZ : character φ ρ Z.1 = 0 := by
    exact RingHom.mem_ker.mp Z.2
  rw [map_add, hZ, add_zero]

end Route
end Hat
end EEPRH
