import EEPRH.HatDivision
import EEPRH.ScaleIndexedEEP
import Mathlib.Data.ZMod.Basic

/-!
# Modular refinements and the p-adic Einstein coefficient tower

At precision `n`, the Hat coefficient carrier is

`(ℤ / p^(n+1)ℤ)[η] / (η² - 3η + 1)`.

Reduction from a greater precision to a lesser precision is coordinatewise
modular reduction.  This file proves that reduction is a surjective ring
homomorphism, commutes with the Hat operations, and forms a projective tower.
Its inverse-limit states are the concrete p-adic refinement of the two
coordinate Einstein extension plane.

This is an arithmetic completion.  It does not assert a cryptographic hiding
property and does not use any RH material.
-/

namespace EEPRH
namespace Hat

open scoped QuadraticAlgebra

/-- Apply a scalar ring homomorphism to both Hat coordinates. -/
def coeffMap
    {R S : Type*}
    [CommRing R]
    [CommRing S]
    (f : R →+* S) :
    Coeff R →+* Coeff S where
  toFun x := mk (f x.re) (f x.im)
  map_zero' := by
    change mk (f 0) (f 0) = 0
    ext <;> simp
  map_one' := by
    change mk (f 1) (f 0) = 1
    ext <;> simp
  map_add' x y := by
    ext <;> simp
  map_mul' x y := by
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    change
      mk (f (mk a b * mk c d).re) (f (mk a b * mk c d).im) =
        mk (f a) (f b) * mk (f c) (f d)
    rw [mk_mul_mk, mk_mul_mk]
    ext <;> simp [map_ofNat] <;> ring

@[simp]
theorem coeffMap_mk
    {R S : Type*}
    [CommRing R]
    [CommRing S]
    (f : R →+* S)
    (a b : R) :
    coeffMap f (mk a b) = mk (f a) (f b) :=
  rfl

@[simp]
theorem coeffMap_eta
    {R S : Type*}
    [CommRing R]
    [CommRing S]
    (f : R →+* S) :
    coeffMap f (eta : Coeff R) = (eta : Coeff S) := by
  ext <;> simp [coeffMap, eta]

@[simp]
theorem coeffMap_conj
    {R S : Type*}
    [CommRing R]
    [CommRing S]
    (f : R →+* S)
    (x : Coeff R) :
    coeffMap f (conj x) = conj (coeffMap f x) := by
  rcases x with ⟨a, b⟩
  change
    coeffMap f (conj (mk a b)) =
      conj (coeffMap f (mk a b))
  rw [conj_mk, coeffMap_mk, coeffMap_mk, conj_mk]
  ext <;> simp [map_ofNat]

/-- Scalar norms commute with coefficient reduction. -/
theorem coeffMap_norm
    {R S : Type*}
    [CommRing R]
    [CommRing S]
    (f : R →+* S)
    (x : Coeff R) :
    norm (coeffMap f x) = f (norm x) := by
  rcases x with ⟨a, b⟩
  change norm (coeffMap f (mk a b)) = f (norm (mk a b))
  rw [coeffMap_mk, norm_mk, norm_mk]
  simp [map_ofNat]

/-- The scalar modulus at precision `n`. -/
def modulus (p n : ℕ) : ℕ :=
  p ^ (n + 1)

/-- The level-`n` modular Hat coefficient ring. -/
abbrev Precision (p n : ℕ) :=
  Coeff (ZMod (modulus p n))

/-- Divisibility of moduli along increasing precision. -/
theorem modulus_dvd
    (p : ℕ)
    {inner outer : ℕ}
    (hio : inner ≤ outer) :
    modulus p inner ∣ modulus p outer := by
  exact pow_dvd_pow p (Nat.add_le_add_right hio 1)

/-- Scalar modular reduction from greater to lesser precision. -/
def scalarReduce
    (p : ℕ)
    {inner outer : ℕ}
    (hio : inner ≤ outer) :
    ZMod (modulus p outer) →+* ZMod (modulus p inner) :=
  ZMod.castHom (modulus_dvd p hio) _

/-- Scalar reduction at equal precision is the identity. -/
theorem scalarReduce_refl
    (p depth : ℕ)
    (x : ZMod (modulus p depth)) :
    scalarReduce p (le_refl depth) x = x := by
  simpa [scalarReduce, ZMod.castHom_apply] using
    ZMod.cast_id (modulus p depth) x

/-- Scalar modular reductions compose. -/
theorem scalarReduce_trans
    (p : ℕ)
    {inner middle outer : ℕ}
    (him : inner ≤ middle)
    (hmo : middle ≤ outer)
    (x : ZMod (modulus p outer)) :
    scalarReduce p him (scalarReduce p hmo x) =
      scalarReduce p (him.trans hmo) x := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  simp [scalarReduce]

/-- Coordinatewise EEP reduction from greater to lesser precision. -/
def reduce
    (p : ℕ)
    {inner outer : ℕ}
    (hio : inner ≤ outer) :
    Precision p outer →+* Precision p inner :=
  coeffMap (scalarReduce p hio)

@[simp]
theorem reduce_mk
    (p : ℕ)
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (a b : ZMod (modulus p outer)) :
    reduce p hio (mk a b) =
      mk (scalarReduce p hio a) (scalarReduce p hio b) :=
  rfl

/-- Reduction at the same precision is the identity. -/
theorem reduce_refl
    (p depth : ℕ)
    (x : Precision p depth) :
    reduce p (le_refl depth) x = x := by
  ext
  · exact scalarReduce_refl p depth x.re
  · exact scalarReduce_refl p depth x.im

/-- Modular reductions compose exactly. -/
theorem reduce_trans
    (p : ℕ)
    {inner middle outer : ℕ}
    (him : inner ≤ middle)
    (hmo : middle ≤ outer)
    (x : Precision p outer) :
    reduce p him (reduce p hmo x) =
      reduce p (him.trans hmo) x := by
  ext
  · exact scalarReduce_trans p him hmo x.re
  · exact scalarReduce_trans p him hmo x.im

/-- Every lower-precision Hat value lifts to every greater precision. -/
theorem reduce_surjective
    (p : ℕ)
    {inner outer : ℕ}
    (hio : inner ≤ outer) :
    Function.Surjective (reduce p hio) := by
  intro x
  obtain ⟨a, ha⟩ :=
    ZMod.castHom_surjective (modulus_dvd p hio) x.re
  obtain ⟨b, hb⟩ :=
    ZMod.castHom_surjective (modulus_dvd p hio) x.im
  refine ⟨mk a b, ?_⟩
  ext
  · exact ha
  · exact hb

/-- Reduction preserves conjugation. -/
theorem reduce_conj
    (p : ℕ)
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (x : Precision p outer) :
    reduce p hio (conj x) = conj (reduce p hio x) :=
  coeffMap_conj (scalarReduce p hio) x

/-- Reduction preserves inflation. -/
theorem reduce_eta_mul
    (p : ℕ)
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (x : Precision p outer) :
    reduce p hio ((eta : Precision p outer) * x) =
      (eta : Precision p inner) * reduce p hio x := by
  rw [map_mul]
  change
    coeffMap (scalarReduce p hio) (eta : Precision p outer) *
        reduce p hio x =
      (eta : Precision p inner) * reduce p hio x
  rw [coeffMap_eta]

/-- Reduction preserves the exact deflation unit. -/
theorem reduce_etaInv_mul
    (p : ℕ)
    {inner outer : ℕ}
    (hio : inner ≤ outer)
    (x : Precision p outer) :
    reduce p hio ((etaInv : Precision p outer) * x) =
      (etaInv : Precision p inner) * reduce p hio x := by
  rw [map_mul]
  congr 1
  change
    coeffMap (scalarReduce p hio) (etaInv : Precision p outer) =
      (etaInv : Precision p inner)
  change
    coeffMap (scalarReduce p hio)
        ((3 : Precision p outer) - eta) =
      (3 : Precision p inner) - eta
  rw [map_sub, map_ofNat, coeffMap_eta]

/--
A p-adic Einstein coefficient is a compatible value at every modular
precision.
-/
structure PadicState (p : ℕ) where
  residue : (depth : ℕ) → Precision p depth
  compatible :
    ∀ {inner outer : ℕ} (hio : inner ≤ outer),
      reduce p hio (residue outer) = residue inner

namespace PadicState

@[ext]
theorem ext
    {p : ℕ}
    {x y : PadicState p}
    (h : x.residue = y.residue) :
    x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Zero at every modular precision. -/
def zero (p : ℕ) : PadicState p where
  residue _ := 0
  compatible _ := map_zero _

/-- One at every modular precision. -/
def one (p : ℕ) : PadicState p where
  residue _ := 1
  compatible _ := map_one _

/-- The coherent Hat inflation coordinate. -/
def etaState (p : ℕ) : PadicState p where
  residue _ := eta
  compatible hio := coeffMap_eta (scalarReduce p hio)

/-- Pointwise addition of coherent modular refinements. -/
def add {p : ℕ} (x y : PadicState p) : PadicState p where
  residue depth := x.residue depth + y.residue depth
  compatible hio := by
    rw [map_add, x.compatible hio, y.compatible hio]

/-- Pointwise multiplication of coherent modular refinements. -/
def mul {p : ℕ} (x y : PadicState p) : PadicState p where
  residue depth := x.residue depth * y.residue depth
  compatible hio := by
    rw [map_mul, x.compatible hio, y.compatible hio]

/-- Pointwise additive inverse. -/
def neg {p : ℕ} (x : PadicState p) : PadicState p where
  residue depth := -x.residue depth
  compatible hio := by
    rw [map_neg, x.compatible hio]

/-- Pointwise Hat conjugation. -/
def conjugate {p : ℕ} (x : PadicState p) : PadicState p where
  residue depth := conj (x.residue depth)
  compatible hio := by
    rw [reduce_conj, x.compatible hio]

/-- Pointwise exact inflation. -/
def inflate {p : ℕ} (x : PadicState p) : PadicState p :=
  mul (etaState p) x

/-- Pointwise exact deflation. -/
def deflate {p : ℕ} (x : PadicState p) : PadicState p where
  residue depth := etaInv * x.residue depth
  compatible hio := by
    rw [reduce_etaInv_mul, x.compatible hio]

@[simp]
theorem residue_add
    {p : ℕ}
    (x y : PadicState p)
    (depth : ℕ) :
    (add x y).residue depth =
      x.residue depth + y.residue depth :=
  rfl

@[simp]
theorem residue_mul
    {p : ℕ}
    (x y : PadicState p)
    (depth : ℕ) :
    (mul x y).residue depth =
      x.residue depth * y.residue depth :=
  rfl

/-- Inflation followed by deflation is the identity at every precision. -/
theorem deflate_inflate
    {p : ℕ}
    (x : PadicState p) :
    deflate (inflate x) = x := by
  apply ext
  funext depth
  change etaInv * (eta * x.residue depth) = x.residue depth
  rw [← mul_assoc, etaInv_mul_eta, one_mul]

/-- Deflation followed by inflation is the identity at every precision. -/
theorem inflate_deflate
    {p : ℕ}
    (x : PadicState p) :
    inflate (deflate x) = x := by
  apply ext
  funext depth
  change eta * (etaInv * x.residue depth) = x.residue depth
  rw [← mul_assoc, eta_mul_etaInv, one_mul]

end PadicState

/--
The modular Hat values themselves form a concrete Euler patch system: every
coefficient is legal, and projection is modular reduction.
-/
def padicPatchSystem (p : ℕ) : EulerPatchSystem where
  Patch depth := Precision p depth
  Legal := fun _ => True
  project hio := reduce p hio
  project_refl x := reduce_refl p _ x
  project_trans him hmo x := reduce_trans p him hmo x
  project_legal _ _ _ := trivial

/-- Read the coefficient carried by one legal modular patch. -/
def padicPatchValue
    (p depth : ℕ)
    (x : (padicPatchSystem p).LegalPatch depth) :
    Precision p depth :=
  x.1

/-- Regard any modular coefficient as a legal modular patch. -/
def padicPatchOfValue
    (p depth : ℕ)
    (x : Precision p depth) :
    (padicPatchSystem p).LegalPatch depth :=
  ⟨x, trivial⟩

/-- The modular tower carries native scale-indexed multiplication. -/
def padicScaleArithmetic
    (p : ℕ) :
    ScaleIndexedEEPArithmetic (padicPatchSystem p) where
  Value depth := Precision p depth
  op := fun depth
      (a b : Precision p depth) =>
    a * b
  semanticProject hio := reduce p hio
  semanticProject_refl a := reduce_refl p _ a
  semanticProject_trans him hmo a := reduce_trans p him hmo a
  op_project hio a b := map_mul (reduce p hio) a b
  value depth patch := padicPatchValue p depth patch
  value_project hio p := rfl
  fold := fun depth
      (left right : (padicPatchSystem p).LegalPatch depth) =>
    padicPatchOfValue p depth
      (padicPatchValue p depth left *
        padicPatchValue p depth right)
  fold_project hio left right := by
    apply Subtype.ext
    exact
      map_mul (reduce p hio)
        (padicPatchValue p _ left)
        (padicPatchValue p _ right)
  value_fold _ _ _ := rfl
  represents _ a := ⟨⟨a, trivial⟩, rfl⟩

/-- A p-adic state is exactly a branch of the modular patch tower. -/
def padicStateEquivBranch
    (p : ℕ) :
    PadicState p ≃ (padicPatchSystem p).Branch where
  toFun x :=
    { patch := fun depth => ⟨x.residue depth, trivial⟩
      projective := fun hio => by
        apply Subtype.ext
        exact x.compatible hio }
  invFun branch :=
    { residue := fun depth => (branch.patch depth).1
      compatible := fun hio =>
        congrArg Subtype.val (branch.projective hio) }
  left_inv x := by
    apply PadicState.ext
    rfl
  right_inv branch := by
    cases branch
    rfl

end Hat
end EEPRH
