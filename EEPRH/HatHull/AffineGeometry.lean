import EEPRH.HatHull.Geometry
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-!
# Exact affine realization of the Hat source geometry

The combinatorial hierarchy in `SourceData` names the four `H/T/P/F`
metatiles and their child slots.  This file supplies the metric layer used by
the published construction.  All coordinates and affine maps are evaluated
in the exact field `ℚ(√3)`; no floating-point comparison or tolerance enters
the definitions.

The physical embedding of the official axial Hat vertex `(x,y)` is

`((2*x+y)/2, √3*y/2)`.

The four source metatile outlines and their physical Hat-leaf placements are
the exact arithmetic port of the initial data in the official Hat visualizer.
In particular, the `H` metatile contains three direct leaves and one reflected
leaf, while `T/P/F` contain only direct leaves.
-/

namespace EEPRH
namespace HatHull

open scoped QuadraticAlgebra
open MetaTile

/-- The exact quadratic coordinate field used by the Hat geometry. -/
abbrev Root3 := QuadraticAlgebra ℚ (3 : ℚ) (0 : ℚ)

/--
`3` is not a square in `ℚ`, hence the quadratic algebra adjoining a root of
`X² - 3` is a field.
-/
instance root3Irreducible :
    Fact (∀ r : ℚ, r ^ 2 ≠ (3 : ℚ) + 0 * r) := by
  constructor
  intro r hr
  have hsquare : IsSquare (3 : ℚ) :=
    ⟨r, by simpa [pow_two] using hr.symm⟩
  norm_num at hsquare

/-- Exact scalar `a + b√3`. -/
def qroot (a b : ℚ) : Root3 :=
  ⟨a, b⟩

/-- The distinguished positive-formal root satisfying `√3² = 3`. -/
def sqrt3 : Root3 :=
  QuadraticAlgebra.omega

@[simp]
theorem qroot_re (a b : ℚ) :
    (qroot a b).re = a :=
  rfl

@[simp]
theorem qroot_im (a b : ℚ) :
    (qroot a b).im = b :=
  rfl

@[simp]
theorem sqrt3_re :
    sqrt3.re = 0 :=
  rfl

@[simp]
theorem sqrt3_im :
    sqrt3.im = 1 :=
  rfl

theorem sqrt3_sq :
    sqrt3 * sqrt3 = (3 : Root3) := by
  ext <;> norm_num [sqrt3, qroot]

@[simp]
theorem qroot_mul (a b c d : ℚ) :
    qroot a b * qroot c d =
      qroot (a * c + 3 * b * d) (a * d + b * c) := by
  ext <;> simp [qroot]

@[simp]
theorem qroot_sub (a b c d : ℚ) :
    qroot a b - qroot c d =
      qroot (a - c) (b - d) := by
  rfl

/-- An exact point in the physical Hat plane. -/
structure ExactPoint where
  x : Root3
  y : Root3
  deriving DecidableEq

namespace ExactPoint

instance : Add ExactPoint :=
  ⟨fun p q => ⟨p.x + q.x, p.y + q.y⟩⟩

instance : Sub ExactPoint :=
  ⟨fun p q => ⟨p.x - q.x, p.y - q.y⟩⟩

instance : Neg ExactPoint :=
  ⟨fun p => ⟨-p.x, -p.y⟩⟩

instance : Zero ExactPoint :=
  ⟨⟨0, 0⟩⟩

@[simp]
theorem zero_x :
    (0 : ExactPoint).x = 0 :=
  rfl

@[simp]
theorem zero_y :
    (0 : ExactPoint).y = 0 :=
  rfl

@[ext]
theorem ext {p q : ExactPoint}
    (hx : p.x = q.x) (hy : p.y = q.y) :
    p = q := by
  cases p
  cases q
  simp_all

@[simp]
theorem add_x (p q : ExactPoint) :
    (p + q).x = p.x + q.x :=
  rfl

@[simp]
theorem add_y (p q : ExactPoint) :
    (p + q).y = p.y + q.y :=
  rfl

@[simp]
theorem sub_x (p q : ExactPoint) :
    (p - q).x = p.x - q.x :=
  rfl

@[simp]
theorem sub_y (p q : ExactPoint) :
    (p - q).y = p.y - q.y :=
  rfl

end ExactPoint

/-- The top two rows of an affine `3 × 3` matrix. -/
structure ExactAffine where
  a : Root3
  b : Root3
  c : Root3
  d : Root3
  e : Root3
  f : Root3
  deriving DecidableEq

namespace ExactAffine

@[ext]
theorem ext {A B : ExactAffine}
    (ha : A.a = B.a)
    (hb : A.b = B.b)
    (hc : A.c = B.c)
    (hd : A.d = B.d)
    (he : A.e = B.e)
    (hf : A.f = B.f) :
    A = B := by
  cases A
  cases B
  simp_all

/-- Identity affine transformation. -/
def identity : ExactAffine :=
  ⟨1, 0, 0, 0, 1, 0⟩

/-- Translation by an exact point. -/
def translation (x y : Root3) : ExactAffine :=
  ⟨1, 0, x, 0, 1, y⟩

/-- Uniform scaling. -/
def scale (value : Root3) : ExactAffine :=
  ⟨value, 0, 0, 0, value, 0⟩

/-- Exact counterclockwise rotation by sixty degrees. -/
def rotate60 : ExactAffine :=
  ⟨qroot (1 / 2) 0, qroot 0 (-1 / 2), 0,
    qroot 0 (1 / 2), qroot (1 / 2) 0, 0⟩

/-- Exact clockwise rotation by sixty degrees. -/
def rotateNeg60 : ExactAffine :=
  ⟨qroot (1 / 2) 0, qroot 0 (1 / 2), 0,
    qroot 0 (-1 / 2), qroot (1 / 2) 0, 0⟩

/-- Exact clockwise rotation by one hundred twenty degrees. -/
def rotateNeg120 : ExactAffine :=
  ⟨qroot (-1 / 2) 0, qroot 0 (1 / 2), 0,
    qroot 0 (-1 / 2), qroot (-1 / 2) 0, 0⟩

/-- Apply an affine map to a point. -/
def apply (A : ExactAffine) (p : ExactPoint) : ExactPoint :=
  ⟨A.a * p.x + A.b * p.y + A.c,
    A.d * p.x + A.e * p.y + A.f⟩

/-- Composition in the convention `compose A B = A ∘ B`. -/
def compose (A B : ExactAffine) : ExactAffine :=
  ⟨A.a * B.a + A.b * B.d,
    A.a * B.b + A.b * B.e,
    A.a * B.c + A.b * B.f + A.c,
    A.d * B.a + A.e * B.d,
    A.d * B.b + A.e * B.e,
    A.d * B.c + A.e * B.f + A.f⟩

/-- Linear determinant of an affine map. -/
def determinant (A : ExactAffine) : Root3 :=
  A.a * A.e - A.b * A.d

/-- Exact affine inverse.  It is only used under a nonzero determinant. -/
def inverse (A : ExactAffine) : ExactAffine :=
  let det := determinant A
  ⟨A.e / det,
    -A.b / det,
    (A.b * A.f - A.c * A.e) / det,
    -A.d / det,
    A.a / det,
    (A.c * A.d - A.a * A.f) / det⟩

@[simp]
theorem apply_identity (p : ExactPoint) :
    apply identity p = p := by
  ext <;> simp [apply, identity]

@[simp]
theorem apply_compose (A B : ExactAffine) (p : ExactPoint) :
    apply (compose A B) p = apply A (apply B p) := by
  ext <;> simp [apply, compose] <;> ring

/-- Conjugate a linear map by translation so that it fixes `point`. -/
def about (point : ExactPoint) (linear : ExactAffine) : ExactAffine :=
  compose (translation point.x point.y)
    (compose linear (translation (-point.x) (-point.y)))

@[simp]
theorem apply_about_fixed (point : ExactPoint) (linear : ExactAffine)
    (hlinear : apply linear 0 = 0) :
    apply (about point linear) point = point := by
  have hc : linear.c = 0 := by
    have := congrArg ExactPoint.x hlinear
    simpa [apply] using this
  have hf : linear.f = 0 := by
    have := congrArg ExactPoint.y hlinear
    simpa [apply] using this
  unfold about
  rw [apply_compose, apply_compose]
  ext <;> simp [apply, translation, hc, hf]

end ExactAffine

/-- Physical realization of one official axial-lattice point. -/
def physicalPoint (point : HexPoint) : ExactPoint :=
  ⟨qroot ((2 * point.1 + point.2 : ℤ) / 2 : ℚ) 0,
    qroot 0 ((point.2 : ℚ) / 2)⟩

/-- The exact thirteen physical vertices of the Hat. -/
def hatPhysicalVertex (index : Fin 13) : ExactPoint :=
  physicalPoint (hatHexVertex index)

/-- Physical realization does not identify distinct axial points. -/
theorem physicalPoint_injective :
    Function.Injective physicalPoint := by
  intro left right h
  have hy : left.2 = right.2 := by
    have him := congrArg (fun point => point.y.im) h
    change (left.2 : ℚ) / 2 = (right.2 : ℚ) / 2 at him
    have hyq : (left.2 : ℚ) = (right.2 : ℚ) := by
      linarith
    exact_mod_cast hyq
  have hx : left.1 = right.1 := by
    have hre := congrArg (fun point => point.x.re) h
    change ((2 * left.1 + left.2 : ℤ) : ℚ) / 2 =
      ((2 * right.1 + right.2 : ℤ) : ℚ) / 2 at hre
    have hxq : (left.1 : ℚ) = (right.1 : ℚ) := by
      norm_num [hy] at hre ⊢
      linarith
    exact_mod_cast hxq
  exact Prod.ext hx hy

/-- The exact physical Hat boundary retains all thirteen vertices. -/
theorem hatPhysicalVertex_injective :
    Function.Injective hatPhysicalVertex :=
  physicalPoint_injective.comp hatHexVertex_injective

/-- Number of boundary vertices in each initial metatile outline. -/
def initialBoundarySize : MetaTile → ℕ
  | H => 6
  | T => 3
  | P => 4
  | F => 5

/-- Typed boundary vertex of an initial metatile. -/
abbrev InitialBoundarySlot (parent : MetaTile) :=
  Fin (initialBoundarySize parent)

/-- Exact initial metatile outlines from the published construction. -/
def initialOutline :
    (parent : MetaTile) → InitialBoundarySlot parent → ExactPoint
  | H =>
      ![⟨0, 0⟩,
        ⟨4, 0⟩,
        ⟨qroot (9 / 2) 0, qroot 0 (1 / 2)⟩,
        ⟨qroot (5 / 2) 0, qroot 0 (5 / 2)⟩,
        ⟨qroot (3 / 2) 0, qroot 0 (5 / 2)⟩,
        ⟨qroot (-1 / 2) 0, qroot 0 (1 / 2)⟩]
  | T =>
      ![⟨0, 0⟩,
        ⟨3, 0⟩,
        ⟨qroot (3 / 2) 0, qroot 0 (3 / 2)⟩]
  | P =>
      ![⟨0, 0⟩,
        ⟨4, 0⟩,
        ⟨3, sqrt3⟩,
        ⟨-1, sqrt3⟩]
  | F =>
      ![⟨0, 0⟩,
        ⟨3, 0⟩,
        ⟨qroot (7 / 2) 0, qroot 0 (1 / 2)⟩,
        ⟨3, sqrt3⟩,
        ⟨-1, sqrt3⟩]

/-- Typed physical Hat leaf in an initial metatile. -/
abbrev InitialLeafSlot (parent : MetaTile) :=
  Fin (baseHatCount parent)

/-- Exact transform placing a physical Hat leaf in an initial metatile. -/
def initialLeafTransform :
    (parent : MetaTile) → InitialLeafSlot parent → ExactAffine
  | H, slot =>
      match slot.val with
      | 0 =>
          ⟨qroot (-1 / 4) 0, qroot 0 (1 / 4), 1,
            qroot 0 (-1 / 4), qroot (-1 / 4) 0, sqrt3⟩
      | 1 =>
          ⟨qroot (-1 / 4) 0, qroot 0 (1 / 4), 4,
            qroot 0 (-1 / 4), qroot (-1 / 4) 0, sqrt3⟩
      | 2 =>
          ⟨qroot (-1 / 4) 0, qroot 0 (-1 / 4), qroot (5 / 2) 0,
            qroot 0 (1 / 4), qroot (-1 / 4) 0, qroot 0 (3 / 2)⟩
      | _ =>
          ⟨qroot (-1 / 4) 0, qroot 0 (1 / 4), qroot (5 / 2) 0,
            qroot 0 (1 / 4), qroot (1 / 4) 0, qroot 0 (1 / 2)⟩
  | T, _ =>
      ⟨qroot (1 / 2) 0, 0, qroot (1 / 2) 0,
        0, qroot (1 / 2) 0, qroot 0 (1 / 2)⟩
  | P, slot =>
      match slot.val with
      | 0 =>
          ⟨qroot (1 / 2) 0, 0, qroot (3 / 2) 0,
            0, qroot (1 / 2) 0, qroot 0 (1 / 2)⟩
      | _ =>
          ⟨qroot (1 / 4) 0, qroot 0 (1 / 4), 0,
            qroot 0 (-1 / 4), qroot (1 / 4) 0, sqrt3⟩
  | F, slot =>
      match slot.val with
      | 0 =>
          ⟨qroot (1 / 2) 0, 0, qroot (3 / 2) 0,
            0, qroot (1 / 2) 0, qroot 0 (1 / 2)⟩
      | _ =>
          ⟨qroot (1 / 4) 0, qroot 0 (1 / 4), 0,
            qroot 0 (-1 / 4), qroot (1 / 4) 0, sqrt3⟩

/-- Exactly one initial Hat leaf is reflected: the fourth leaf of `H`. -/
def initialLeafReflected :
    (parent : MetaTile) → InitialLeafSlot parent → Bool
  | H, slot => slot.val == 3
  | T, _ => false
  | P, _ => false
  | F, _ => false

/--
The determinant records chirality exactly: every direct initial Hat is scaled
by determinant `1/4`, and the unique reflected Hat by determinant `-1/4`.
-/
private theorem initialLeaf_determinant_H
    (slot : InitialLeafSlot H) :
    (initialLeafTransform H slot).determinant =
      if initialLeafReflected H slot
      then qroot (-1 / 4) 0
      else qroot (1 / 4) 0 := by
  fin_cases slot <;>
    apply QuadraticAlgebra.ext <;>
    norm_num [initialLeafTransform, initialLeafReflected,
      Matrix.cons_val_zero', Matrix.cons_val_succ',
      ExactAffine.determinant, qroot, sqrt3]

private theorem initialLeaf_determinant_T
    (slot : InitialLeafSlot T) :
    (initialLeafTransform T slot).determinant =
      if initialLeafReflected T slot
      then qroot (-1 / 4) 0
      else qroot (1 / 4) 0 := by
  fin_cases slot <;>
    apply QuadraticAlgebra.ext <;>
    norm_num [initialLeafTransform, initialLeafReflected,
      Matrix.cons_val_zero', Matrix.cons_val_succ',
      ExactAffine.determinant, qroot, sqrt3]

private theorem initialLeaf_determinant_P
    (slot : InitialLeafSlot P) :
    (initialLeafTransform P slot).determinant =
      if initialLeafReflected P slot
      then qroot (-1 / 4) 0
      else qroot (1 / 4) 0 := by
  fin_cases slot <;>
    apply QuadraticAlgebra.ext <;>
    norm_num [initialLeafTransform, initialLeafReflected,
      Matrix.cons_val_zero', Matrix.cons_val_succ',
      ExactAffine.determinant, qroot, sqrt3]

private theorem initialLeaf_determinant_F
    (slot : InitialLeafSlot F) :
    (initialLeafTransform F slot).determinant =
      if initialLeafReflected F slot
      then qroot (-1 / 4) 0
      else qroot (1 / 4) 0 := by
  fin_cases slot <;>
    apply QuadraticAlgebra.ext <;>
    norm_num [initialLeafTransform, initialLeafReflected,
      Matrix.cons_val_zero', Matrix.cons_val_succ',
      ExactAffine.determinant, qroot, sqrt3]

theorem initialLeaf_determinant (parent : MetaTile)
    (slot : InitialLeafSlot parent) :
    (initialLeafTransform parent slot).determinant =
      if initialLeafReflected parent slot
      then qroot (-1 / 4) 0
      else qroot (1 / 4) 0 := by
  cases parent with
  | H => exact initialLeaf_determinant_H slot
  | T => exact initialLeaf_determinant_T slot
  | P => exact initialLeaf_determinant_P slot
  | F => exact initialLeaf_determinant_F slot

/-- Every initial physical Hat placement is nonsingular. -/
theorem initialLeaf_nonsingular (parent : MetaTile)
    (slot : InitialLeafSlot parent) :
    (initialLeafTransform parent slot).determinant ≠ 0 := by
  rw [initialLeaf_determinant]
  split <;> intro h <;>
    have := congrArg QuadraticAlgebra.re h <;>
    norm_num [qroot] at this

/-- Initial geometric handedness agrees with the source chirality counts. -/
theorem initial_reflected_count :
    (List.ofFn (initialLeafReflected H)).count true = 1 ∧
    (List.ofFn (initialLeafReflected T)).count true = 0 ∧
    (List.ofFn (initialLeafReflected P)).count true = 0 ∧
    (List.ofFn (initialLeafReflected F)).count true = 0 := by
  decide

end HatHull
end EEPRH
