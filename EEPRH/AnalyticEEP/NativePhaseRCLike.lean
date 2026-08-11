import EEPRH.AnalyticEEP.NativePhaseHolomorphy
import Mathlib.Analysis.RCLike.Basic

/-!
# The Euclidean EEP phase field is `RCLike`

`EuclideanPhase` is the native quadratic algebra `x + yι`, `ι² = -1`,
equipped with its Euclidean norm.  This file supplies Mathlib's structural
`RCLike` interface directly from those native coordinates.  It does not
identify the type with `ℂ`, nor transport any value through `ℂ`.

The instance unlocks scalar-generic analytic infrastructure—including
parameter differentiation under Bochner integrals—while keeping both
parameters and values in the EEP phase field.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePhaseRCLike

open scoped Topology QuadraticAlgebra ComplexConjugate
open NativePhaseHolomorphy

noncomputable section

/- Prefer the canonical `DenselyNormedField` projection below when generic
`RCLike` calculus asks for the underlying nontrivially normed field. -/
attribute [instance 800]
  euclideanPhaseNontriviallyNormedField

/--
Canonical self-module shortcut.  This keeps derivative elaboration on the
same scalar action selected by the field structure.
-/
instance (priority := 900) euclideanPhaseModuleBootstrap :
    Module EuclideanPhase EuclideanPhase :=
  Semiring.toModule

/--
Canonical native self normed-space shortcut.  Its elevated priority keeps
generic `RCLike` calculus on the ring's own scalar action instead of
re-synthesizing the extensionally equal inner-product-space action.
-/
instance (priority := 1100) euclideanPhaseNormedSpaceSelf :
    NormedSpace EuclideanPhase EuclideanPhase :=
  NormedField.toNormedSpace

/--
Final native self-module shortcut.  This is definitionally the module carried
by `euclideanPhaseNormedSpaceSelf`, so derivative statements elaborated
through either the ring or normed-space interface share one scalar action.
-/
instance (priority := 1200) euclideanPhaseModuleSelf :
    Module EuclideanPhase EuclideanPhase :=
  euclideanPhaseNormedSpaceSelf.toModule

/--
Canonical additive-group projection shared by normed-space and field
calculus signatures.
-/
instance (priority := 1200) euclideanPhaseAddCommGroupSelf :
    AddCommGroup EuclideanPhase :=
  euclideanPhaseNormedAddCommGroup.toAddCommGroup

/-! ## Native conjugation -/

/-- Native coordinate conjugation. -/
def euclideanConj
    (value : EuclideanPhase) :
    EuclideanPhase :=
  euclideanMk
    (euclideanRe value)
    (-euclideanIm value)

noncomputable instance euclideanPhaseStarRing :
    StarRing EuclideanPhase where
  star := euclideanConj
  star_involutive value := by
    rw [eq_euclideanMk_coordinates value]
    simp [euclideanConj]
  star_mul left right := by
    rw [eq_euclideanMk_coordinates left,
      eq_euclideanMk_coordinates right]
    simp only [euclideanConj, euclideanRe_mk,
      euclideanIm_mk, euclideanMk_mul]
    congr 1 <;> ring
  star_add left right := by
    rw [eq_euclideanMk_coordinates left,
      eq_euclideanMk_coordinates right]
    simp only [euclideanConj, euclideanRe_mk,
      euclideanIm_mk, euclideanMk_add]
    congr 1 <;> ring

@[simp]
theorem star_euclideanMk
    (x y : ℝ) :
    star (euclideanMk x y) =
      euclideanMk x (-y) :=
  rfl

@[simp]
theorem euclideanRe_star
    (value : EuclideanPhase) :
    euclideanRe (star value) =
      euclideanRe value := by
  rw [eq_euclideanMk_coordinates value]
  rfl

@[simp]
theorem euclideanIm_star
    (value : EuclideanPhase) :
    euclideanIm (star value) =
      -euclideanIm value := by
  rw [eq_euclideanMk_coordinates value]
  rfl

/-! ## Dense norm and coordinate order -/

/--
The native norm has dense range because the real coordinate line is
isometric to the ordinary real line.
-/
noncomputable instance euclideanPhaseDenselyNormedField :
    DenselyNormedField EuclideanPhase where
  lt_norm_lt lower upper hlower hlowerUpper := by
    obtain ⟨x, hxLower, hxUpper⟩ :=
      exists_between hlowerUpper
    refine ⟨euclideanMk x 0, ?_, ?_⟩
    · rw [euclideanNorm_eq]
      have hxNonneg : 0 ≤ x :=
        (lt_of_le_of_lt hlower hxLower).le
      simpa [Real.sqrt_sq_eq_abs,
        abs_of_nonneg hxNonneg] using hxLower
    · rw [euclideanNorm_eq]
      have hxNonneg : 0 ≤ x :=
        (lt_of_le_of_lt hlower hxLower).le
      simpa [Real.sqrt_sq_eq_abs,
        abs_of_nonneg hxNonneg] using hxUpper

/--
The standard `RCLike` coordinate order: compare real coordinates and require
equal imaginary coordinates.
-/
def euclideanPhasePartialOrder :
    PartialOrder EuclideanPhase where
  le left right :=
    euclideanRe left ≤ euclideanRe right ∧
      euclideanIm left = euclideanIm right
  le_refl value :=
    ⟨le_rfl, rfl⟩
  le_trans left middle right hlm hmr :=
    ⟨hlm.1.trans hmr.1, hlm.2.trans hmr.2⟩
  le_antisymm left right hlr hrl := by
    apply euclideanToRaw.injective
    apply QuadraticAlgebra.ext
    · exact le_antisymm (α := ℝ) hlr.1 hrl.1
    · exact hlr.2

/-! ## Additive coordinate maps -/

/-- Real coordinate as an additive homomorphism. -/
def euclideanReAddMonoidHom :
    EuclideanPhase →+ ℝ where
  toFun := euclideanRe
  map_zero' := euclideanRe_zero
  map_add' := euclideanRe_add

/-- Imaginary coordinate as an additive homomorphism. -/
def euclideanImAddMonoidHom :
    EuclideanPhase →+ ℝ where
  toFun := euclideanIm
  map_zero' := euclideanIm_zero
  map_add' := euclideanIm_add

/-! ## Native `RCLike` instance -/

/--
The EEP Euclidean phase field satisfies the complete `RCLike` interface.
Every field is proved from native `x + yι` coordinate algebra.
-/
noncomputable instance euclideanPhaseRCLike :
    RCLike EuclideanPhase where
  re := euclideanReAddMonoidHom
  im := euclideanImAddMonoidHom
  I := euclideanI
  I_re_ax := by
    rfl
  I_mul_I_ax := by
    right
    rw [← pow_two]
    exact euclideanI_sq
  re_add_im_ax value := by
    change
      algebraMap ℝ EuclideanPhase
            (euclideanRe value) +
          algebraMap ℝ EuclideanPhase
              (euclideanIm value) *
            euclideanI =
        value
    rw [euclidean_algebraMap_real,
      euclidean_algebraMap_real]
    rw [eq_euclideanMk_coordinates value]
    simp only [euclideanI, euclideanMk_mul,
      euclideanMk_add, euclideanRe_mk,
      euclideanIm_mk]
    congr 1 <;> ring
  ofReal_re_ax value := by
    rw [euclidean_algebraMap_real]
    rfl
  ofReal_im_ax value := by
    rw [euclidean_algebraMap_real]
    rfl
  mul_re_ax := euclideanRe_mul
  mul_im_ax := euclideanIm_mul
  conj_re_ax := euclideanRe_star
  conj_im_ax := euclideanIm_star
  conj_I_ax := by
    change star euclideanI = -euclideanI
    simp [euclideanI]
  norm_sq_eq_def_ax value := by
    change
      ‖value‖ ^ 2 =
        euclideanRe value * euclideanRe value +
          euclideanIm value * euclideanIm value
    rw [euclideanNorm_eq]
    rw [Real.sq_sqrt]
    · ring
    · positivity
  mul_im_I_ax value := by
    change
      euclideanIm value *
          euclideanIm euclideanI =
        euclideanIm value
    simp [euclideanI]
  toPartialOrder := euclideanPhasePartialOrder
  le_iff_re_im := Iff.rfl
  toDecidableEq := Classical.decEq EuclideanPhase

/--
Final underlying nontrivially normed field chosen through the same dense
field carried by the native `RCLike` instance.
-/
instance (priority := 1200)
    euclideanPhaseNontriviallyNormedFieldRCLike :
    NontriviallyNormedField EuclideanPhase :=
  euclideanPhaseDenselyNormedField.toNontriviallyNormedField

/-! ## Interface normalization lemmas -/

@[simp]
theorem rclike_re_eq_euclideanRe
    (value : EuclideanPhase) :
    RCLike.re value = euclideanRe value :=
  rfl

@[simp]
theorem rclike_im_eq_euclideanIm
    (value : EuclideanPhase) :
    RCLike.im value = euclideanIm value :=
  rfl

@[simp]
theorem rclike_I_eq_euclideanI :
    (RCLike.I : EuclideanPhase) =
      euclideanI :=
  rfl

end

end NativePhaseRCLike
end AnalyticEEP
end HatHull
end EEPRH
