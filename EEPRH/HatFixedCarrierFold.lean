import EEPRH.HatHeisenberg
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The fixed-carrier matrix Fold

This file formalizes the explicit `3 × 3` EEP commutator identity used in the
fixed-carrier Fold report.  It is independent of any hiding assumption:

`[I-xE₁₂, I-yE₂₃] = I+xyE₁₃`.

The public Hat adapters `g` and `h` convert a common `K` carrier into the two
typed unipotent ports, and diagonal scale conjugation moves the result along
the inflation clock.  Every input and output is one matrix of the same fixed
dimension.
-/

namespace EEPRH
namespace Hat
namespace FixedCarrier

abbrev M3 (A : Type*) [CommRing A] :=
  Matrix (Fin 3) (Fin 3) A

/--
Explicit multiplication on the fixed `3 × 3` carrier.  Naming this operation
separately keeps the finite coordinate calculation visible to Lean; the bridge
to ordinary matrix multiplication is proved immediately below.
-/
def mul3
    {A : Type*} [CommRing A]
    (X Y : M3 A) :
    M3 A :=
  fun i j =>
    X i 0 * Y 0 j + X i 1 * Y 1 j + X i 2 * Y 2 j

/-- The fixed-carrier identity matrix. -/
def id3
    {A : Type*} [CommRing A] :
    M3 A :=
  ![
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 1]
  ]

/-- The common `K(x)=I+xE₁₃` carrier. -/
def K
    {A : Type*} [CommRing A]
    (x : A) :
    M3 A :=
  ![
    ![1, 0, x],
    ![0, 1, 0],
    ![0, 0, 1]
  ]

/-- The first public Hat adapter. -/
def g
    {A : Type*} [CommRing A] :
    M3 A :=
  ![
    ![-1, 0, 0],
    ![0, 0, 1],
    ![0, 1, 0]
  ]

/-- The second public Hat adapter. -/
def h
    {A : Type*} [CommRing A] :
    M3 A :=
  ![
    ![0, 1, 0],
    ![1, 0, 0],
    ![0, 0, -1]
  ]

/-- First typed unipotent port. -/
def xPort
    {A : Type*} [CommRing A]
    (x : A) :
    M3 A :=
  ![
    ![1, -x, 0],
    ![0, 1, 0],
    ![0, 0, 1]
  ]

/-- Its explicit inverse. -/
def xPortInv
    {A : Type*} [CommRing A]
    (x : A) :
    M3 A :=
  ![
    ![1, x, 0],
    ![0, 1, 0],
    ![0, 0, 1]
  ]

/-- Second typed unipotent port. -/
def yPort
    {A : Type*} [CommRing A]
    (y : A) :
    M3 A :=
  ![
    ![1, 0, 0],
    ![0, 1, -y],
    ![0, 0, 1]
  ]

/-- Its explicit inverse. -/
def yPortInv
    {A : Type*} [CommRing A]
    (y : A) :
    M3 A :=
  ![
    ![1, 0, 0],
    ![0, 1, y],
    ![0, 0, 1]
  ]

/-- The algebra-word commutator of the two typed ports. -/
def portCommutator
    {A : Type*} [CommRing A]
    (x y : A) :
    M3 A :=
  mul3 (mul3 (mul3 (xPort x) (yPort y)) (xPortInv x)) (yPortInv y)

private theorem matrix3_ext
    {A : Type*} [CommRing A]
    {X Y : M3 A}
    (hxy : ∀ i j, X i j = Y i j) :
    X = Y :=
  Matrix.ext fun i j => hxy i j

@[simp]
theorem mul_apply3
    {A : Type*} [CommRing A]
    (X Y : M3 A)
    (i j : Fin 3) :
    (X * Y) i j =
      X i 0 * Y 0 j + X i 1 * Y 1 j + X i 2 * Y 2 j := by
  rw [Matrix.mul_apply]
  simp [Fin.sum_univ_succ]
  ring

/-- The explicit finite multiplication is ordinary matrix multiplication. -/
theorem mul3_eq_mul
    {A : Type*} [CommRing A]
    (X Y : M3 A) :
    mul3 X Y = X * Y := by
  apply matrix3_ext
  intro i j
  simp [mul3, mul_apply3]

/-- Both public adapters are involutions. -/
theorem g_squared
    {A : Type*} [CommRing A] :
    mul3 (g : M3 A) g = id3 := by
  apply matrix3_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [g, id3, mul3]

theorem h_squared
    {A : Type*} [CommRing A] :
    mul3 (h : M3 A) h = id3 := by
  apply matrix3_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [h, id3, mul3]

/-- Conjugation by `g` produces the first typed port. -/
theorem g_adapts_K
    {A : Type*} [CommRing A]
    (x : A) :
    mul3 (mul3 (g : M3 A) (K x)) g = xPort x := by
  apply matrix3_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [g, K, xPort, mul3] <;>
    ring

/-- Conjugation by `h` produces the second typed port. -/
theorem h_adapts_K
    {A : Type*} [CommRing A]
    (y : A) :
    mul3 (mul3 (h : M3 A) (K y)) h = yPort y := by
  apply matrix3_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [h, K, yPort, mul3] <;>
    ring

/-- The exact fixed-carrier EEP commutator identity. -/
theorem portCommutator_eq_K_mul
    {A : Type*} [CommRing A]
    (x y : A) :
    portCommutator x y = K (x * y) := by
  apply matrix3_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [portCommutator, xPort, yPort, xPortInv, yPortInv,
      K, mul3] <;>
    ring

/-- Diagonal scale adapter. -/
def scale
    {A : Type*} [CommRing A]
    (r rinv : A) :
    M3 A :=
  ![
    ![r, 0, 0],
    ![0, rinv, 0],
    ![0, 0, 1]
  ]

/-- Explicit inverse diagonal scale adapter. -/
def scaleInv
    {A : Type*} [CommRing A]
    (r rinv : A) :
    M3 A :=
  ![
    ![rinv, 0, 0],
    ![0, r, 0],
    ![0, 0, 1]
  ]

/-- Public fixed-carrier Fold with an output inflation shift. -/
def fold
    {A : Type*} [CommRing A]
    (r rinv x y : A) :
    M3 A :=
  mul3 (mul3 (scale r rinv) (portCommutator x y)) (scaleInv r rinv)

/-- Scale conjugation moves the multiplication result to `K(rxy)`. -/
theorem fold_eq_K
    {A : Type*} [CommRing A]
    (r rinv x y : A)
    (hr : r * rinv = 1) :
    fold r rinv x y = K (r * x * y) := by
  have hri : rinv * r = 1 := by
    simpa [mul_comm] using hr
  rw [fold, portCommutator_eq_K_mul]
  apply matrix3_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [scale, scaleInv, K, mul3, hr, hri] <;>
    ring

/--
Hat inflation specialization: phase-`s` and phase-`t` inputs Fold to phase
`r+s+t`, still in the same `3 × 3` carrier.
-/
theorem hat_phase_fold
    {F : Type*} [Field F]
    (r s t : ℕ)
    (a b : Coeff F) :
    fold ((eta : Coeff F) ^ r) (etaInv ^ r)
        ((eta : Coeff F) ^ s * a)
        ((eta : Coeff F) ^ t * b) =
      K ((eta : Coeff F) ^ (r + s + t) * (a * b)) := by
  have hunit :
      (eta : Coeff F) ^ r * etaInv ^ r = 1 := by
    rw [← mul_pow, eta_mul_etaInv, one_pow]
  rw [fold_eq_K _ _ _ _ hunit]
  congr 1
  rw [pow_add, pow_add]
  ring

end FixedCarrier
end Hat
end EEPRH
