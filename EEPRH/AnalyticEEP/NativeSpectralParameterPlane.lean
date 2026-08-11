import EEPRH.HatQuadratic

/-!
# The native EEP spectral-parameter plane

This module adjoins a phase direction directly to the real Hat coefficient
algebra.  It does **not** pass through Mathlib's complex-number API.  The
carrier is the quadratic extension

`(Hat.Coeff ℝ)[ι] / (ι² + 1)`.

Thus one parameter has the intrinsic four-real-coordinate normal form

`(a + bη) + (c + dη)ι`,

where `η² - 3η + 1 = 0` is the Hat inflation relation and `ι² = -1` is the
phase relation.  The two involutions are kept separate:

* phase conjugation sends `ι` to `-ι` and fixes every Hat coefficient;
* Hat chirality conjugation sends `η` to `3 - η` and fixes the phase unit.

They commute.  Native Fold is multiplication in this iterated quadratic
algebra, while inflation and deflation act through the embedded Hat units
`η` and `η⁻¹`.

Everything below is executable algebra.  In particular, this file imports
neither Mathlib's `Complex` API nor any Gamma, zeta, Xi, analytic-continuation,
or Riemann-hypothesis realization.  It supplies a native EEP parameter plane
only; those analytic constructions remain separate obligations.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeSpectralParameterPlane

open scoped QuadraticAlgebra

noncomputable section

/-! ## Carrier and coordinates -/

/--
The intrinsic phase extension of the real Hat coefficient carrier.

The outer relation is `ι² = -1`; its coefficient ring already carries the
independent Hat relation `η² - 3η + 1 = 0`.
-/
abbrev ParameterPlane :=
  QuadraticAlgebra (Hat.Coeff ℝ) (-1 : Hat.Coeff ℝ) 0

/-- The native phase unit `ι`. -/
def phaseUnit : ParameterPlane :=
  QuadraticAlgebra.omega

/-- Embed a real Hat/EEP coefficient as a phase-independent parameter. -/
def hatEmbed (value : Hat.Coeff ℝ) : ParameterPlane :=
  algebraMap (Hat.Coeff ℝ) ParameterPlane value

/-- The Hat embedding bundled as a ring homomorphism. -/
def hatEmbedHom : Hat.Coeff ℝ →+* ParameterPlane :=
  algebraMap (Hat.Coeff ℝ) ParameterPlane

/--
Four-real-coordinate constructor:

`mk4 a b c d = (a + bη) + (c + dη)ι`.
-/
def mk4 (a b c d : ℝ) : ParameterPlane :=
  ⟨Hat.mk a b, Hat.mk c d⟩

/-- Scalar coordinate in the phase-independent Hat component. -/
def coord00 (parameter : ParameterPlane) : ℝ :=
  parameter.re.re

/-- Hat-inflation coordinate in the phase-independent component. -/
def coord01 (parameter : ParameterPlane) : ℝ :=
  parameter.re.im

/-- Scalar coordinate in the phase component. -/
def coord10 (parameter : ParameterPlane) : ℝ :=
  parameter.im.re

/-- Hat-inflation coordinate in the phase component. -/
def coord11 (parameter : ParameterPlane) : ℝ :=
  parameter.im.im

@[simp]
theorem mk4_re (a b c d : ℝ) :
    (mk4 a b c d).re = Hat.mk a b :=
  rfl

@[simp]
theorem mk4_im (a b c d : ℝ) :
    (mk4 a b c d).im = Hat.mk c d :=
  rfl

@[simp]
theorem coord00_mk4 (a b c d : ℝ) :
    coord00 (mk4 a b c d) = a :=
  rfl

@[simp]
theorem coord01_mk4 (a b c d : ℝ) :
    coord01 (mk4 a b c d) = b :=
  rfl

@[simp]
theorem coord10_mk4 (a b c d : ℝ) :
    coord10 (mk4 a b c d) = c :=
  rfl

@[simp]
theorem coord11_mk4 (a b c d : ℝ) :
    coord11 (mk4 a b c d) = d :=
  rfl

/-- Every native parameter has a canonical four-real-coordinate normal form. -/
theorem eq_mk4_coordinates (parameter : ParameterPlane) :
    parameter =
      mk4
        (coord00 parameter)
        (coord01 parameter)
        (coord10 parameter)
        (coord11 parameter) := by
  rfl

/-- Equality is exactly equality of the four intrinsic real coordinates. -/
theorem ext4
    {left right : ParameterPlane}
    (h00 : coord00 left = coord00 right)
    (h01 : coord01 left = coord01 right)
    (h10 : coord10 left = coord10 right)
    (h11 : coord11 left = coord11 right) :
    left = right := by
  apply QuadraticAlgebra.ext
  · exact QuadraticAlgebra.ext h00 h01
  · exact QuadraticAlgebra.ext h10 h11

@[simp]
theorem hatEmbed_re (value : Hat.Coeff ℝ) :
    (hatEmbed value).re = value := by
  simp [hatEmbed]

@[simp]
theorem hatEmbed_im (value : Hat.Coeff ℝ) :
    (hatEmbed value).im = 0 := by
  simp [hatEmbed]

@[simp]
theorem hatEmbed_mk (a b : ℝ) :
    hatEmbed (Hat.mk a b) = mk4 a b 0 0 := by
  ext <;> simp [hatEmbed, mk4]

/-- The native Hat carrier embeds faithfully in the parameter plane. -/
theorem hatEmbed_injective :
    Function.Injective hatEmbed := by
  intro left right heq
  exact
    (congrArg QuadraticAlgebra.re heq : left = right)

/-! ## Phase relation and native Fold -/

@[simp]
theorem phaseUnit_re :
    phaseUnit.re = 0 :=
  rfl

@[simp]
theorem phaseUnit_im :
    phaseUnit.im = 1 :=
  rfl

/-- The phase direction is intrinsic and satisfies `ι² = -1`. -/
theorem phaseUnit_sq :
    phaseUnit * phaseUnit = (-1 : ParameterPlane) := by
  ext <;> simp [phaseUnit]

/-- Native fixed-carrier Fold on the spectral parameter plane. -/
def fold
    (left right : ParameterPlane) :
    ParameterPlane :=
  left * right

@[simp]
theorem fold_zero_left (parameter : ParameterPlane) :
    fold 0 parameter = 0 := by
  simp [fold]

@[simp]
theorem fold_zero_right (parameter : ParameterPlane) :
    fold parameter 0 = 0 := by
  simp [fold]

@[simp]
theorem fold_one_left (parameter : ParameterPlane) :
    fold 1 parameter = parameter := by
  simp [fold]

@[simp]
theorem fold_one_right (parameter : ParameterPlane) :
    fold parameter 1 = parameter := by
  simp [fold]

theorem fold_assoc
    (first second third : ParameterPlane) :
    fold (fold first second) third =
      fold first (fold second third) := by
  simp [fold, mul_assoc]

theorem fold_comm
    (left right : ParameterPlane) :
    fold left right = fold right left := by
  simp [fold, mul_comm]

/-- Addition in canonical four-real-coordinate form. -/
theorem mk4_add_mk4
    (a b c d e f g h : ℝ) :
    mk4 a b c d + mk4 e f g h =
      mk4 (a + e) (b + f) (c + g) (d + h) := by
  ext <;> simp [mk4]

/--
The complete native Fold law in four real coordinates.  It simultaneously
uses `ι² = -1` and `η² = -1 + 3η`.
-/
theorem fold_mk4_mk4
    (a b c d e f g h : ℝ) :
    fold (mk4 a b c d) (mk4 e f g h) =
      mk4
        (a * e - b * f - c * g + d * h)
        (a * f + b * e + 3 * b * f -
          c * h - d * g - 3 * d * h)
        (a * g - b * h + c * e - d * f)
        (a * h + b * g + 3 * b * h +
          c * f + d * e + 3 * d * f) := by
  ext <;> simp [fold, mk4, Hat.mk_mul_mk] <;> ring

/-- The Hat embedding preserves native Fold exactly. -/
@[simp]
theorem hatEmbed_fold
    (left right : Hat.Coeff ℝ) :
    hatEmbed (left * right) =
      fold (hatEmbed left) (hatEmbed right) := by
  simp [hatEmbed, fold]

/-! ## Independent phase and chirality involutions -/

/-- Phase conjugation fixes Hat coefficients and sends `ι` to `-ι`. -/
def phaseConj (parameter : ParameterPlane) : ParameterPlane :=
  star parameter

/--
Hat chirality conjugation acts coefficientwise and fixes the phase
direction.
-/
def chiralityConj (parameter : ParameterPlane) : ParameterPlane :=
  ⟨Hat.conj parameter.re, Hat.conj parameter.im⟩

@[simp]
theorem phaseConj_mk4
    (a b c d : ℝ) :
    phaseConj (mk4 a b c d) =
      mk4 a b (-c) (-d) := by
  ext <;> simp [phaseConj, mk4]

@[simp]
theorem chiralityConj_mk4
    (a b c d : ℝ) :
    chiralityConj (mk4 a b c d) =
      mk4 (a + 3 * b) (-b) (c + 3 * d) (-d) := by
  rfl

@[simp]
theorem phaseConj_phaseConj
    (parameter : ParameterPlane) :
    phaseConj (phaseConj parameter) = parameter := by
  exact star_star parameter

@[simp]
theorem chiralityConj_chiralityConj
    (parameter : ParameterPlane) :
    chiralityConj (chiralityConj parameter) = parameter := by
  ext <;> simp [chiralityConj, Hat.conj_conj]

/-- Phase and Hat chirality are genuinely independent commuting involutions. -/
theorem phaseConj_chiralityConj
    (parameter : ParameterPlane) :
    phaseConj (chiralityConj parameter) =
      chiralityConj (phaseConj parameter) := by
  rw [eq_mk4_coordinates parameter]
  simp
  congr 1
  ring

@[simp]
theorem phaseConj_add
    (left right : ParameterPlane) :
    phaseConj (left + right) =
      phaseConj left + phaseConj right := by
  exact star_add left right

@[simp]
theorem phaseConj_fold
    (left right : ParameterPlane) :
    phaseConj (fold left right) =
      fold (phaseConj left) (phaseConj right) := by
  exact map_mul (starRingEnd ParameterPlane) left right

@[simp]
theorem chiralityConj_add
    (left right : ParameterPlane) :
    chiralityConj (left + right) =
      chiralityConj left + chiralityConj right := by
  ext <;> simp [chiralityConj, Hat.conj_add]

@[simp]
theorem chiralityConj_fold
    (left right : ParameterPlane) :
    chiralityConj (fold left right) =
      fold (chiralityConj left) (chiralityConj right) := by
  rw [eq_mk4_coordinates left, eq_mk4_coordinates right]
  simp only [fold_mk4_mk4, chiralityConj_mk4]
  congr 1 <;> ring

@[simp]
theorem phaseConj_hatEmbed
    (value : Hat.Coeff ℝ) :
    phaseConj (hatEmbed value) = hatEmbed value := by
  ext <;> simp [phaseConj, hatEmbed]

@[simp]
theorem chiralityConj_hatEmbed
    (value : Hat.Coeff ℝ) :
    chiralityConj (hatEmbed value) =
      hatEmbed (Hat.conj value) := by
  apply QuadraticAlgebra.ext
  · simp [chiralityConj, hatEmbed]
  · change Hat.conj (0 : Hat.Coeff ℝ) = 0
    exact star_zero (Hat.Coeff ℝ)

/-! ## Native phase norm -/

/--
The outer quadratic norm.  Because `ι² = -1`, this is the Hat-valued sum
`A² + B²` for `A + Bι`.
-/
def phaseNorm : ParameterPlane →* Hat.Coeff ℝ :=
  QuadraticAlgebra.norm

theorem phaseNorm_def
    (parameter : ParameterPlane) :
    phaseNorm parameter =
      parameter.re * parameter.re +
        parameter.im * parameter.im := by
  simp [phaseNorm, QuadraticAlgebra.norm_def]

@[simp]
theorem phaseNorm_mk4
    (a b c d : ℝ) :
    phaseNorm (mk4 a b c d) =
      Hat.mk
        (a * a - b * b + c * c - d * d)
        (2 * a * b + 3 * b * b +
          2 * c * d + 3 * d * d) := by
  ext <;> simp [phaseNorm_def, mk4, Hat.mk_mul_mk] <;> ring

@[simp]
theorem phaseNorm_fold
    (left right : ParameterPlane) :
    phaseNorm (fold left right) =
      phaseNorm left * phaseNorm right := by
  exact map_mul phaseNorm left right

@[simp]
theorem phaseNorm_phaseConj
    (parameter : ParameterPlane) :
    phaseNorm (phaseConj parameter) =
      phaseNorm parameter := by
  simp [phaseNorm_def, phaseConj]

@[simp]
theorem phaseNorm_chiralityConj
    (parameter : ParameterPlane) :
    phaseNorm (chiralityConj parameter) =
      Hat.conj (phaseNorm parameter) := by
  simp [phaseNorm_def, chiralityConj, Hat.conj_add, Hat.conj_mul]

/-- Multiplication by phase conjugation lands back in the embedded Hat line. -/
theorem fold_phaseConj_eq_hatEmbed_phaseNorm
    (parameter : ParameterPlane) :
    fold parameter (phaseConj parameter) =
      hatEmbed (phaseNorm parameter) := by
  symm
  exact QuadraticAlgebra.algebraMap_norm_eq_mul_star parameter

/-! ## Inflation and deflation -/

/-- Hat inflation acts on both phase polarizations through embedded `η`. -/
def inflate (parameter : ParameterPlane) : ParameterPlane :=
  fold (hatEmbed Hat.eta) parameter

/-- Hat deflation acts on both phase polarizations through embedded `η⁻¹`. -/
def deflate (parameter : ParameterPlane) : ParameterPlane :=
  fold (hatEmbed Hat.etaInv) parameter

@[simp]
theorem inflate_mk4
    (a b c d : ℝ) :
    inflate (mk4 a b c d) =
      mk4 (-b) (a + 3 * b) (-d) (c + 3 * d) := by
  ext <;> simp [inflate, fold, hatEmbed, mk4]

@[simp]
theorem deflate_mk4
    (a b c d : ℝ) :
    deflate (mk4 a b c d) =
      mk4 (3 * a + b) (-a) (3 * c + d) (-c) := by
  ext <;> simp [deflate, fold, hatEmbed, mk4, Hat.etaInv,
    Hat.eta]

@[simp]
theorem deflate_inflate
    (parameter : ParameterPlane) :
    deflate (inflate parameter) = parameter := by
  change
    hatEmbed Hat.etaInv *
        (hatEmbed Hat.eta * parameter) =
      parameter
  have hunit :
      hatEmbed Hat.etaInv * hatEmbed Hat.eta = 1 := by
    change
      hatEmbedHom Hat.etaInv * hatEmbedHom Hat.eta = 1
    rw [← map_mul, Hat.etaInv_mul_eta, map_one]
  rw [← mul_assoc, hunit, one_mul]

@[simp]
theorem inflate_deflate
    (parameter : ParameterPlane) :
    inflate (deflate parameter) = parameter := by
  change
    hatEmbed Hat.eta *
        (hatEmbed Hat.etaInv * parameter) =
      parameter
  have hunit :
      hatEmbed Hat.eta * hatEmbed Hat.etaInv = 1 := by
    change
      hatEmbedHom Hat.eta * hatEmbedHom Hat.etaInv = 1
    rw [← map_mul, Hat.eta_mul_etaInv, map_one]
  rw [← mul_assoc, hunit, one_mul]

theorem inflate_fold_left
    (left right : ParameterPlane) :
    inflate (fold left right) =
      fold (inflate left) right := by
  simp [inflate, fold, mul_assoc]

theorem inflate_fold_right
    (left right : ParameterPlane) :
    inflate (fold left right) =
      fold left (inflate right) := by
  simp [inflate, fold, mul_assoc, mul_comm]

theorem deflate_fold_left
    (left right : ParameterPlane) :
    deflate (fold left right) =
      fold (deflate left) right := by
  simp [deflate, fold, mul_assoc]

theorem deflate_fold_right
    (left right : ParameterPlane) :
    deflate (fold left right) =
      fold left (deflate right) := by
  simp [deflate, fold, mul_assoc, mul_comm]

/-- Phase conjugation preserves the Hat scale direction. -/
@[simp]
theorem phaseConj_inflate
    (parameter : ParameterPlane) :
    phaseConj (inflate parameter) =
      inflate (phaseConj parameter) := by
  simp [inflate]

/-- Phase conjugation also preserves deflation. -/
@[simp]
theorem phaseConj_deflate
    (parameter : ParameterPlane) :
    phaseConj (deflate parameter) =
      deflate (phaseConj parameter) := by
  simp [deflate]

/-- Hat chirality exchanges the two native scale directions. -/
@[simp]
theorem chiralityConj_inflate
    (parameter : ParameterPlane) :
    chiralityConj (inflate parameter) =
      deflate (chiralityConj parameter) := by
  rw [inflate, chiralityConj_fold, chiralityConj_hatEmbed,
    Hat.conj_eta]
  rfl

/-- Hat chirality sends deflation back to inflation. -/
@[simp]
theorem chiralityConj_deflate
    (parameter : ParameterPlane) :
    chiralityConj (deflate parameter) =
      inflate (chiralityConj parameter) := by
  rw [deflate, chiralityConj_fold, chiralityConj_hatEmbed,
    Hat.conj_etaInv]
  rfl

/-!
## Exact boundary

The construction above is an intrinsic algebraic parameter plane with
fixed-carrier Fold, two commuting conjugations, and invertible Hat scale
transport.  It does not assert convergence of an Euler product outside its
proved domain, analytic continuation, a functional equation, a spectral
determinant, a critical-line theorem, or the Riemann hypothesis.
-/

end

end NativeSpectralParameterPlane
end AnalyticEEP
end HatHull
end EEPRH
