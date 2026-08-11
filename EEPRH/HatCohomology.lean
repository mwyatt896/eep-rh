import EEPRH.HatQuadratic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# The rank-four Hat carrier and cup pairing

This file ports the explicit Anderson--Putnam cohomology formulas used by the
EEP construction.  The carrier is a four-coordinate module, Hat inflation is
the published integral substitution matrix, and `beta` is the quadratic
Hat-valued cup-form pencil.

The principal theorem is `beta_physical`: on the two physical polarization
lines the cup pairing is exactly `δab`.  `cupFold_eq_mul` then proves that
normalization by the public cross-unit returns ordinary multiplication without
leaving the fixed carrier.
-/

namespace EEPRH
namespace Hat

open scoped QuadraticAlgebra

/-- The concrete rank-four Hat `H¹` carrier. -/
abbrev H1 (R : Type*) := Fin 4 → R

@[simp]
theorem h1_smul_apply
    {R : Type*} [CommRing R]
    (r : R)
    (x : H1 R)
    (i : Fin 4) :
    (r • x) i = r * x i :=
  rfl

@[simp]
theorem h1_smul_head
    {R : Type*} [CommRing R]
    (r : R)
    (x : H1 R) :
    Matrix.vecHead (r • x) = r * x 0 :=
  rfl

@[simp]
theorem h1_smul_second
    {R : Type*} [CommRing R]
    (r : R)
    (x : H1 R) :
    Matrix.vecHead (Matrix.vecTail (r • x)) = r * x 1 :=
  rfl

@[simp]
theorem h1_smul_third
    {R : Type*} [CommRing R]
    (r : R)
    (x : H1 R) :
    Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (r • x))) =
      r * x 2 :=
  rfl

@[simp]
theorem h1_smul_fourth
    {R : Type*} [CommRing R]
    (r : R)
    (x : H1 R) :
    Matrix.vecHead
        (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (r • x)))) =
      r * x 3 :=
  rfl

/-- Integral Hat substitution on the rank-four carrier. -/
def subst
    {R : Type*} [CommRing R]
    (x : H1 R) :
    H1 R :=
  ![
    2 * x 0 + x 1 - 2 * x 2,
    -x 0 + 3 * x 1 - 2 * x 3,
    -x 0 + x 1 + x 2 - x 3,
    -x 0 + x 2
  ]

/-- The first integral cup matrix, written as its bilinear form. -/
def j0
    {R : Type*} [CommRing R]
    (x y : H1 R) :
    R :=
  x 0 * (y 1 - y 3) +
    x 1 * (-y 0 + y 2) -
      x 2 * y 1 +
        x 3 * y 0

/-- The second integral cup matrix, written as its bilinear form. -/
def j1
    {R : Type*} [CommRing R]
    (x y : H1 R) :
    R :=
  x 0 * (y 2 - y 3) +
    x 1 * y 3 +
      x 2 * (-y 0 - 2 * y 3) +
        x 3 * (y 0 - y 1 + 2 * y 2)

/-- The exact `O_H`-valued Hat cup pairing. -/
def beta
    {R : Type*} [CommRing R]
    (x y : H1 R) :
    Coeff R :=
  mk (j0 x y - 3 * j1 x y) (j1 x y)

/-- Physical position cocycle `v`. -/
def position
    {R : Type*} [CommRing R] :
    H1 R :=
  ![0, 0, 1, 2]

/-- Divided-return cocycle `d`. -/
def dividedReturn
    {R : Type*} [CommRing R] :
    H1 R :=
  ![2, -2, -1, -1]

/-- The substitution matrix satisfies its Hat polynomial. -/
theorem subst_quadratic
    {R : Type*} [CommRing R]
    (x : H1 R) :
    subst (subst x) = 3 • subst x - x := by
  funext i
  fin_cases i <;> simp [subst] <;> ring

@[simp]
theorem j0_add_left
    {R : Type*} [CommRing R]
    (x y z : H1 R) :
    j0 (x + y) z = j0 x z + j0 y z := by
  simp [j0]
  ring

@[simp]
theorem j1_add_left
    {R : Type*} [CommRing R]
    (x y z : H1 R) :
    j1 (x + y) z = j1 x z + j1 y z := by
  simp [j1]
  ring

@[simp]
theorem j0_add_right
    {R : Type*} [CommRing R]
    (x y z : H1 R) :
    j0 x (y + z) = j0 x y + j0 x z := by
  simp [j0]
  ring

@[simp]
theorem j1_add_right
    {R : Type*} [CommRing R]
    (x y z : H1 R) :
    j1 x (y + z) = j1 x y + j1 x z := by
  simp [j1]
  ring

@[simp]
theorem beta_add_left
    {R : Type*} [CommRing R]
    (x y z : H1 R) :
    beta (x + y) z = beta x z + beta y z := by
  ext <;> simp [beta] <;> ring

@[simp]
theorem beta_add_right
    {R : Type*} [CommRing R]
    (x y z : H1 R) :
    beta x (y + z) = beta x y + beta x z := by
  ext <;> simp [beta] <;> ring

@[simp]
theorem beta_smul_left
    {R : Type*} [CommRing R]
    (r : R)
    (x y : H1 R) :
    beta (r • x) y =
      QuadraticAlgebra.C r * beta x y := by
  ext <;> simp [beta, j0, j1] <;> ring

@[simp]
theorem beta_smul_right
    {R : Type*} [CommRing R]
    (r : R)
    (x y : H1 R) :
    beta x (r • y) =
      QuadraticAlgebra.C r * beta x y := by
  ext <;> simp [beta, j0, j1] <;> ring

/-- The Hat cup form is alternating. -/
@[simp]
theorem beta_self
    {R : Type*} [CommRing R]
    (x : H1 R) :
    beta x x = 0 := by
  ext <;> simp [beta, j0, j1] <;> ring

/-- The Hat cup form is skew-symmetric. -/
theorem beta_swap
    {R : Type*} [CommRing R]
    (x y : H1 R) :
    beta x y = -beta y x := by
  ext <;> simp [beta, j0, j1] <;> ring

/-- The concrete Hat cup pairing is nondegenerate in its first input. -/
theorem beta_nondegenerate_left
    {K : Type*} [Field K]
    (x : H1 K)
    (h : ∀ y : H1 K, beta x y = 0) :
    x = 0 := by
  let e0 : H1 K := ![1, 0, 0, 0]
  let e1 : H1 K := ![0, 1, 0, 0]
  let e2 : H1 K := ![0, 0, 1, 0]
  have h0i : -x 2 + x 3 = 0 := by
    simpa [e0, beta, j0, j1] using
      congrArg QuadraticAlgebra.im (h e0)
  have h1i : -x 3 = 0 := by
    simpa [e1, beta, j0, j1] using
      congrArg QuadraticAlgebra.im (h e1)
  have h2i : x 0 + x 3 * 2 = 0 := by
    simpa [e2, beta, j0, j1] using
      congrArg QuadraticAlgebra.im (h e2)
  have h2r : x 1 - 3 * (x 0 + x 3 * 2) = 0 := by
    simpa [e2, beta, j0, j1] using
      congrArg QuadraticAlgebra.re (h e2)
  funext i
  fin_cases i
  · change x 0 = 0
    linear_combination h2i + 2 * h1i
  · change x 1 = 0
    linear_combination h2r + 3 * h2i
  · change x 2 = 0
    linear_combination -h0i - h1i
  · change x 3 = 0
    linear_combination -h1i

/-- Substitution in the left input multiplies the cup value by `η`. -/
theorem beta_subst_left
    {R : Type*} [CommRing R]
    (x y : H1 R) :
    beta (subst x) y = (eta : Coeff R) * beta x y := by
  ext <;> simp [beta, j0, j1, subst, eta] <;> ring

/-- Substitution in the right input multiplies the cup value by `η`. -/
theorem beta_subst_right
    {R : Type*} [CommRing R]
    (x y : H1 R) :
    beta x (subst y) = (eta : Coeff R) * beta x y := by
  ext <;> simp [beta, j0, j1, subst, eta] <;> ring

/-- Inflation in both inputs multiplies the pairing by `η²`. -/
theorem beta_subst_both
    {R : Type*} [CommRing R]
    (x y : H1 R) :
    beta (subst x) (subst y) =
      (eta : Coeff R) ^ 2 * beta x y := by
  rw [beta_subst_left, beta_subst_right]
  ring

/--
The `O_H` scalar action on `H¹`, with `η` represented by Hat substitution.
-/
def hatAct
    {R : Type*} [CommRing R]
    (a : Coeff R)
    (x : H1 R) :
    H1 R :=
  a.re • x + a.im • subst x

/-- The Hat action is compatible with coefficient multiplication. -/
theorem hatAct_mul
    {R : Type*} [CommRing R]
    (a b : Coeff R)
    (x : H1 R) :
    hatAct (a * b) x = hatAct a (hatAct b x) := by
  funext i
  fin_cases i <;>
    simp [hatAct, subst, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, h1_smul_apply] <;>
    ring

/-- The pairing is `O_H`-linear in the first input. -/
theorem beta_hatAct_left
    {R : Type*} [CommRing R]
    (a : Coeff R)
    (x y : H1 R) :
    beta (hatAct a x) y = a * beta x y := by
  cases a with
  | mk ar ai =>
      ext <;>
        simp [hatAct, beta, j0, j1, subst,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
        ring

/-- The pairing is `O_H`-linear in the second input. -/
theorem beta_hatAct_right
    {R : Type*} [CommRing R]
    (a : Coeff R)
    (x y : H1 R) :
    beta x (hatAct a y) = a * beta x y := by
  cases a with
  | mk ar ai =>
      ext <;>
        simp [hatAct, beta, j0, j1, subst,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
        ring

/-- Embed one coefficient on the physical `K` line. -/
def encode
    {R : Type*} [CommRing R]
    (a : Coeff R) :
    H1 R :=
  hatAct a position

/-- Embed one coefficient on the divided-return `J` line. -/
def jEmbed
    {R : Type*} [CommRing R]
    (a : Coeff R) :
    H1 R :=
  hatAct a dividedReturn

/--
The public physical channel `D`.

In the ordered Hat basis `[v,Sv,d,Sd]` it is the `O_H`-linear map
`v ↦ d`, `Sv ↦ Sd`, `d ↦ 0`, `Sd ↦ 0`.  The displayed coordinates are
the exact matrix obtained from that basis; denominators divide ten.
-/
def physicalChannel
    {K : Type*} [Field K]
    (x : H1 K) :
    H1 K :=
  let q : K := (10 : K)⁻¹
  ![
    q * (-2 * x 0 - 8 * x 1 + 4 * x 2 + 8 * x 3),
    q * (6 * x 0 + 14 * x 1 - 12 * x 2 - 4 * x 3),
    q * (5 * x 0 + 10 * x 1 - 10 * x 2),
    q * (3 * x 0 + 7 * x 1 - 6 * x 2 - 2 * x 3)
  ]

/-- The public channel sends the entire physical `K` line to the `J` line. -/
theorem physicalChannel_encode
    {K : Type*} [Field K]
    (h10 : (10 : K) ≠ 0)
    (a : Coeff K) :
    physicalChannel (encode a) = jEmbed a := by
  cases a with
  | mk ar ai =>
      funext i
      fin_cases i <;>
        simp [physicalChannel, encode, jEmbed, hatAct, position,
          dividedReturn, subst, h10] <;>
        field_simp <;>
        ring

/-- The complementary physical `J` line is killed by the public channel. -/
theorem physicalChannel_jEmbed
    {K : Type*} [Field K]
    (h10 : (10 : K) ≠ 0)
    (a : Coeff K) :
    physicalChannel (jEmbed a) = 0 := by
  cases a with
  | mk ar ai =>
      funext i
      fin_cases i <;>
        simp [physicalChannel, jEmbed, hatAct, dividedReturn, subst, h10] <;>
        field_simp <;>
        ring

/-- The channel is covariant under one Hat substitution step. -/
theorem physicalChannel_subst
    {K : Type*} [Field K]
    (h10 : (10 : K) ≠ 0)
    (x : H1 K) :
    physicalChannel (subst x) = subst (physicalChannel x) := by
  funext i
  fin_cases i <;>
    simp [physicalChannel, subst, h10] <;>
    field_simp <;>
    ring

/-- The physical Hat cross-pairing is exactly `δ=-6+4η`. -/
@[simp]
theorem beta_position_dividedReturn
    {R : Type*} [CommRing R] :
    beta (position : H1 R) dividedReturn = delta := by
  ext <;>
    simp [beta, j0, j1, position, dividedReturn, delta, mk] <;>
    norm_num

/-- The two physical polarization lines multiply through the cup pairing. -/
theorem beta_physical
    {R : Type*} [CommRing R]
    (a b : Coeff R) :
    beta (encode a) (jEmbed b) = a * b * delta := by
  rw [encode, jEmbed, beta_hatAct_left, beta_hatAct_right,
    beta_position_dividedReturn]
  ring

/--
The paper's channel spelling of physical multiplication:
`β(ι(a),Dι(b)) = abδ`.
-/
theorem beta_channel_physical
    {K : Type*} [Field K]
    (h10 : (10 : K) ≠ 0)
    (a b : Coeff K) :
    beta (encode a) (physicalChannel (encode b)) =
      a * b * delta := by
  rw [physicalChannel_encode h10, beta_physical]

/-- The public cross-unit is nonzero whenever `20` is nonzero. -/
theorem delta_ne_zero
    {K : Type*} [Field K]
    (h20 : (20 : K) ≠ 0) :
    (delta : Coeff K) ≠ 0 := by
  intro h
  have hnorm : (-20 : K) = 0 := by
    rw [← norm_delta_general, h]
    simp [norm]
  exact h20 (by simpa using neg_eq_zero.mp hnorm)

/-- The physical cross-unit is nonzero at every admitted odd prime. -/
theorem delta_ne_zero_of_mod_five
    (p : ℕ)
    [Fact p.Prime]
    (hne : p ≠ 2)
    (hmod : p % 5 = 2 ∨ p % 5 = 3) :
    (delta : Coeff (ZMod p)) ≠ 0 :=
  delta_ne_zero (twenty_ne_zero_of_mod_five p hne hmod)

/-- Explicit inverse of the physical cross-unit over the base field. -/
def deltaInv
    {K : Type*} [Field K] :
    Coeff K :=
  mk ((-20 : K)⁻¹ * 6) ((-20 : K)⁻¹ * (-4))

@[simp]
theorem deltaInv_mul_delta
    {K : Type*} [Field K]
    (h20 : (20 : K) ≠ 0) :
    (deltaInv : Coeff K) * delta = 1 := by
  have hn20 : (-20 : K) ≠ 0 := by
    simpa using h20
  ext <;>
    simp [deltaInv, delta, mk_mul_mk, hn20] <;>
    field_simp <;>
    ring

/--
Transparent normalized cup multiplication.  This is the exact clear
same-carrier operation from the EEP paper.
-/
def cupProduct
    {K : Type*} [Field K]
    (a b : Coeff K) :
    Coeff K :=
  deltaInv * beta (encode a) (jEmbed b)

/-- Normalized cup multiplication is ordinary coefficient multiplication. -/
theorem cupProduct_eq_mul
    {K : Type*} [Field K]
    (h20 : (20 : K) ≠ 0)
    (a b : Coeff K) :
    cupProduct a b = a * b := by
  rw [cupProduct, beta_physical]
  calc
    deltaInv * (a * b * delta) =
        (deltaInv * delta) * (a * b) := by
          ring
    _ = a * b := by
      rw [deltaInv_mul_delta h20, one_mul]

/-- One element of the fixed physical `K` carrier. -/
@[ext]
structure KCarrier
    (K : Type*) [Field K] where
  coeff : Coeff K

namespace KCarrier

variable {K : Type*} [Field K]

/-- The four Hat coordinates of one carrier value. -/
def coordinates (x : KCarrier K) : H1 K :=
  encode x.coeff

/-- Addition remains in the same physical carrier. -/
def add (x y : KCarrier K) : KCarrier K :=
  ⟨x.coeff + y.coeff⟩

/-- Cup/Fold multiplication remains in the same physical carrier. -/
def fold (x y : KCarrier K) : KCarrier K :=
  ⟨cupProduct x.coeff y.coeff⟩

/-- One exact Hat inflation step on the same carrier. -/
def inflate (x : KCarrier K) : KCarrier K :=
  ⟨eta * x.coeff⟩

/-- One exact Hat deflation step on the same carrier. -/
def deflate (x : KCarrier K) : KCarrier K :=
  ⟨etaInv * x.coeff⟩

/-- Quadratic conjugation on the same carrier. -/
def conjugate (x : KCarrier K) : KCarrier K :=
  ⟨conj x.coeff⟩

@[simp]
theorem add_coeff
    (x y : KCarrier K) :
    (add x y).coeff = x.coeff + y.coeff :=
  rfl

/-- The fixed-carrier Fold computes multiplication exactly. -/
theorem fold_coeff
    (h20 : (20 : K) ≠ 0)
    (x y : KCarrier K) :
    (fold x y).coeff = x.coeff * y.coeff :=
  cupProduct_eq_mul h20 x.coeff y.coeff

/-- Coordinate-level statement of exact same-carrier closure. -/
theorem fold_coordinates
    (h20 : (20 : K) ≠ 0)
    (x y : KCarrier K) :
    coordinates (fold x y) =
      encode (x.coeff * y.coeff) := by
  simp [coordinates, fold, cupProduct_eq_mul h20]

/-- Inflation followed by deflation returns the original carrier value. -/
@[simp]
theorem deflate_inflate
    (x : KCarrier K) :
    deflate (inflate x) = x := by
  cases x with
  | mk a =>
      apply KCarrier.ext
      change etaInv * (eta * a) = a
      rw [← mul_assoc, etaInv_mul_eta, one_mul]

/-- Deflation followed by inflation returns the original carrier value. -/
@[simp]
theorem inflate_deflate
    (x : KCarrier K) :
    inflate (deflate x) = x := by
  cases x with
  | mk a =>
      apply KCarrier.ext
      change eta * (etaInv * a) = a
      rw [← mul_assoc, eta_mul_etaInv, one_mul]

/-- Inflation is multiplication by `η` in four physical coordinates. -/
theorem inflate_coordinates
    (x : KCarrier K) :
    coordinates (inflate x) = subst (coordinates x) := by
  cases x with
  | mk a =>
      funext i
      fin_cases i <;>
        simp [coordinates, inflate, encode, hatAct, subst,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
        ring

end KCarrier

end Hat
end EEPRH
