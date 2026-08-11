import EEPRH.AnalyticEEP.NativePhaseAnalyticity
import EEPRH.AnalyticEEP.NativePhaseRationalReservoir
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# A native holomorphic phase field for EEP spectral arithmetic

The convergence carrier `PhaseScalar` has the intrinsic algebra

`x + yι`, with `ι² = -1`,

and the complete `ℓ¹` norm `|x| + |y|`.  That norm is ideal for elementary
majorants, but it is not multiplicative and therefore cannot make
`PhaseScalar` a `NormedField`.

This file constructs the same native two-coordinate algebra with its
Euclidean norm.  The resulting `EuclideanPhase` is a complete normed field,
and the coordinate identity is proved to be both a ring equivalence and a
homeomorphism with `PhaseScalar`.  Consequently it is a legitimate native
scalar field for one-variable differentiability and holomorphy, without
defining any value in Mathlib's complex-number type.

We then construct the native exponential by its Banach-algebra power series,
prove it analytic over `EuclideanPhase`, and build entire inverse-power
kernels.  Their images in the existing convergence carrier are identified
exactly with the same native power-series exponential.  A final theorem
records the remaining bridge to the earlier trigonometric coordinate
formula: it is an equality internal to the two native phase presentations,
not a change to an external coordinate system.

No classical complex number, Gamma, zeta, Xi, analytic-continuation, or
Riemann-hypothesis API is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePhaseHolomorphy

open scoped Topology QuadraticAlgebra ENNReal
open NativeSpectralEulerHalfPlane
open NativeSpectralGammaEEP
open NativePhaseAnalyticity
open NativePhaseRationalReservoir

noncomputable section

/-! ## The Euclidean native phase field -/

/--
The native phase algebra equipped with the Euclidean `ℓ²` coordinate norm.
This is a distinct wrapper around the same raw quadratic algebra used by
`PhaseScalar`.
-/
def EuclideanPhase :=
  WithLp 2 RawPhase

/-- Forget the Euclidean wrapper. -/
def euclideanToRaw : EuclideanPhase ≃ RawPhase :=
  WithLp.equiv 2 RawPhase

/-- Coordinate identity from the Euclidean phase carrier to the existing
`ℓ¹` convergence carrier. -/
def euclideanToPhase : EuclideanPhase ≃ PhaseScalar :=
  euclideanToRaw.trans phaseToRaw.symm

noncomputable instance euclideanPhaseField :
    Field EuclideanPhase :=
  Equiv.field euclideanToPhase

/-- The coordinate identity bundled as a field/ring equivalence. -/
def euclideanPhaseRingEquiv :
    EuclideanPhase ≃+* PhaseScalar where
  toFun := euclideanToPhase
  invFun := euclideanToPhase.symm
  left_inv := euclideanToPhase.left_inv
  right_inv := euclideanToPhase.right_inv
  map_add' := by intros; rfl
  map_mul' := by intros; rfl

/-- Native Euclidean coordinate constructor `x + yι`. -/
def euclideanMk (x y : ℝ) : EuclideanPhase :=
  euclideanToRaw.symm ⟨x, y⟩

/-- Real coordinate of a Euclidean native phase. -/
def euclideanRe (value : EuclideanPhase) : ℝ :=
  (euclideanToRaw value).re

/-- Imaginary coordinate of a Euclidean native phase. -/
def euclideanIm (value : EuclideanPhase) : ℝ :=
  (euclideanToRaw value).im

@[simp]
theorem euclideanRe_mk (x y : ℝ) :
    euclideanRe (euclideanMk x y) = x :=
  rfl

@[simp]
theorem euclideanIm_mk (x y : ℝ) :
    euclideanIm (euclideanMk x y) = y :=
  rfl

@[simp]
theorem euclideanToPhase_mk (x y : ℝ) :
    euclideanToPhase (euclideanMk x y) =
      phaseMk x y :=
  rfl

@[simp]
theorem euclideanToPhase_symm_mk (x y : ℝ) :
    euclideanToPhase.symm (phaseMk x y) =
      euclideanMk x y :=
  rfl

/-- Every Euclidean phase has a unique coordinate normal form. -/
theorem eq_euclideanMk_coordinates
    (value : EuclideanPhase) :
    value =
      euclideanMk (euclideanRe value) (euclideanIm value) := by
  apply euclideanToRaw.injective
  rfl

@[simp]
theorem euclideanMk_zero :
    euclideanMk 0 0 = 0 := by
  apply euclideanToPhase.injective
  exact phaseMk_zero

@[simp]
theorem euclideanMk_one :
    euclideanMk 1 0 = 1 := by
  apply euclideanToPhase.injective
  exact phaseMk_one

@[simp]
theorem euclideanMk_add
    (a b c d : ℝ) :
    euclideanMk a b + euclideanMk c d =
      euclideanMk (a + c) (b + d) := by
  apply euclideanToPhase.injective
  change
    euclideanPhaseRingEquiv
        (euclideanMk a b + euclideanMk c d) =
      phaseMk (a + c) (b + d)
  rw [map_add]
  exact phaseMk_add a b c d

@[simp]
theorem euclideanMk_neg
    (a b : ℝ) :
    -euclideanMk a b =
      euclideanMk (-a) (-b) := by
  apply euclideanToPhase.injective
  change
    euclideanPhaseRingEquiv (-euclideanMk a b) =
      phaseMk (-a) (-b)
  rw [map_neg]
  exact phaseMk_neg a b

@[simp]
theorem euclideanMk_mul
    (a b c d : ℝ) :
    euclideanMk a b * euclideanMk c d =
      euclideanMk
        (a * c - b * d)
        (a * d + b * c) := by
  apply euclideanToPhase.injective
  change
    euclideanPhaseRingEquiv
        (euclideanMk a b * euclideanMk c d) =
      phaseMk
        (a * c - b * d)
        (a * d + b * c)
  rw [map_mul]
  exact phaseMk_mul a b c d

@[simp]
theorem euclideanRe_zero :
    euclideanRe 0 = 0 := by
  change phaseRe (euclideanToPhase 0) = 0
  change phaseRe (euclideanPhaseRingEquiv 0) = 0
  rw [map_zero]
  exact phaseRe_zero

@[simp]
theorem euclideanIm_zero :
    euclideanIm 0 = 0 := by
  change phaseIm (euclideanToPhase 0) = 0
  change phaseIm (euclideanPhaseRingEquiv 0) = 0
  rw [map_zero]
  exact phaseIm_zero

@[simp]
theorem euclideanRe_one :
    euclideanRe 1 = 1 := by
  change phaseRe (euclideanToPhase 1) = 1
  change phaseRe (euclideanPhaseRingEquiv 1) = 1
  rw [map_one]
  exact phaseRe_one

@[simp]
theorem euclideanIm_one :
    euclideanIm 1 = 0 := by
  change phaseIm (euclideanToPhase 1) = 0
  change phaseIm (euclideanPhaseRingEquiv 1) = 0
  rw [map_one]
  exact phaseIm_one

@[simp]
theorem euclideanRe_add
    (left right : EuclideanPhase) :
    euclideanRe (left + right) =
      euclideanRe left + euclideanRe right := by
  rw [eq_euclideanMk_coordinates left,
    eq_euclideanMk_coordinates right]
  simp

@[simp]
theorem euclideanIm_add
    (left right : EuclideanPhase) :
    euclideanIm (left + right) =
      euclideanIm left + euclideanIm right := by
  rw [eq_euclideanMk_coordinates left,
    eq_euclideanMk_coordinates right]
  simp

@[simp]
theorem euclideanRe_mul
    (left right : EuclideanPhase) :
    euclideanRe (left * right) =
      euclideanRe left * euclideanRe right -
        euclideanIm left * euclideanIm right := by
  rw [eq_euclideanMk_coordinates left,
    eq_euclideanMk_coordinates right]
  simp

@[simp]
theorem euclideanIm_mul
    (left right : EuclideanPhase) :
    euclideanIm (left * right) =
      euclideanRe left * euclideanIm right +
        euclideanIm left * euclideanRe right := by
  rw [eq_euclideanMk_coordinates left,
    eq_euclideanMk_coordinates right]
  simp

/-- Additive coordinate equivalence to the standard Euclidean real pair. -/
noncomputable def euclideanAddEquivPair :
    EuclideanPhase ≃+ WithLp 2 (ℝ × ℝ) :=
  euclideanPhaseRingEquiv.toAddEquiv |>.trans
    phaseRingEquiv.toAddEquiv |>.trans
    { toFun := fun value : RawPhase =>
        WithLp.toLp 2 (value.re, value.im)
      invFun := fun value =>
        ⟨(WithLp.ofLp value).1, (WithLp.ofLp value).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }

@[simp]
theorem euclideanAddEquivPair_fst
    (value : EuclideanPhase) :
    (euclideanAddEquivPair value).fst =
      euclideanRe value :=
  rfl

@[simp]
theorem euclideanAddEquivPair_snd
    (value : EuclideanPhase) :
    (euclideanAddEquivPair value).snd =
      euclideanIm value :=
  rfl

noncomputable instance euclideanPhaseNormedAddCommGroup :
    NormedAddCommGroup EuclideanPhase :=
  NormedAddCommGroup.induced
    EuclideanPhase
    (WithLp 2 (ℝ × ℝ))
    euclideanAddEquivPair
    euclideanAddEquivPair.injective

/-- The Euclidean native norm is exactly
`sqrt(re² + im²)`. -/
theorem euclideanNorm_eq
    (value : EuclideanPhase) :
    ‖value‖ =
      Real.sqrt
        (euclideanRe value ^ 2 +
          euclideanIm value ^ 2) := by
  change
    ‖euclideanAddEquivPair value‖ =
      Real.sqrt
        (euclideanRe value ^ 2 +
          euclideanIm value ^ 2)
  rw [WithLp.prod_norm_eq_of_L2]
  simp only [euclideanAddEquivPair_fst,
    euclideanAddEquivPair_snd, Real.norm_eq_abs,
    sq_abs]

/-- Multiplication is exactly norm-multiplicative in the Euclidean native
phase carrier. -/
theorem euclidean_norm_mul
    (left right : EuclideanPhase) :
    ‖left * right‖ = ‖left‖ * ‖right‖ := by
  rw [euclideanNorm_eq, euclideanNorm_eq,
    euclideanNorm_eq, euclideanRe_mul,
    euclideanIm_mul]
  have hleft :
      0 ≤
        euclideanRe left ^ 2 +
          euclideanIm left ^ 2 := by
    positivity
  rw [show
      (euclideanRe left * euclideanRe right -
            euclideanIm left * euclideanIm right) ^ 2 +
          (euclideanRe left * euclideanIm right +
            euclideanIm left * euclideanRe right) ^ 2 =
        (euclideanRe left ^ 2 +
            euclideanIm left ^ 2) *
          (euclideanRe right ^ 2 +
            euclideanIm right ^ 2) by
    ring]
  exact Real.sqrt_mul hleft _

/-- The Euclidean native phase is a genuine normed field. -/
noncomputable instance euclideanPhaseNormedField :
    NormedField EuclideanPhase where
  __ := euclideanPhaseField
  __ := euclideanPhaseNormedAddCommGroup.toMetricSpace
  dist_eq left right := by
    rw [dist_eq_norm, ← norm_neg]
    congr 1
    abel
  norm_mul := euclidean_norm_mul

/-- Characteristic zero is inherited from the real quadratic coordinate
algebra. -/
noncomputable instance phaseScalarCharZero :
    CharZero PhaseScalar :=
  phaseRingEquiv.toRingHom.charZero

noncomputable instance euclideanPhaseCharZero :
    CharZero EuclideanPhase :=
  euclideanPhaseRingEquiv.toRingHom.charZero

/-- The Euclidean native phase is complete because its two real coordinates
are complete. -/
noncomputable def euclideanIsometryEquivPair :
    EuclideanPhase ≃ᵢ WithLp 2 (ℝ × ℝ) where
  toEquiv := euclideanAddEquivPair
  isometry_toFun :=
    AddMonoidHomClass.isometry_of_norm
      euclideanAddEquivPair
      (fun _ => rfl)

noncomputable instance euclideanPhaseCompleteSpace :
    CompleteSpace EuclideanPhase :=
  completeSpace_congr
      euclideanIsometryEquivPair.isometry.isUniformEmbedding |>.mpr
    inferInstance

/-- The native Euclidean field has a genuinely nontrivial norm. -/
noncomputable instance euclideanPhaseNontriviallyNormedField :
    NontriviallyNormedField EuclideanPhase where
  __ := euclideanPhaseNormedField
  non_trivial := by
    refine ⟨euclideanMk 2 0, ?_⟩
    rw [euclideanNorm_eq]
    norm_num

/-! ## Real vector-space transport and topological equivalence -/

/-- Coordinatewise real scalar multiplication. -/
noncomputable instance euclideanPhaseSMulReal :
    SMul ℝ EuclideanPhase :=
  Equiv.smul ℝ euclideanToPhase

/-- The coordinatewise real action is a module structure. -/
noncomputable instance euclideanPhaseModuleReal :
    Module ℝ EuclideanPhase :=
  Equiv.module ℝ euclideanToPhase

noncomputable instance euclideanPhaseNormedSpaceReal :
    NormedSpace ℝ EuclideanPhase where
  norm_smul_le scalar value := by
    rw [eq_euclideanMk_coordinates value,
      euclideanNorm_eq, euclideanNorm_eq]
    change
      Real.sqrt
          ((scalar * euclideanRe value) ^ 2 +
            (scalar * euclideanIm value) ^ 2) ≤
        |scalar| *
          Real.sqrt
            (euclideanRe value ^ 2 +
              euclideanIm value ^ 2)
    rw [show
        (scalar * euclideanRe value) ^ 2 +
            (scalar * euclideanIm value) ^ 2 =
          scalar ^ 2 *
            (euclideanRe value ^ 2 +
              euclideanIm value ^ 2) by ring]
    rw [Real.sqrt_mul (sq_nonneg scalar)]
    rw [Real.sqrt_sq_eq_abs]

@[simp]
theorem euclidean_smul_mk
    (scalar x y : ℝ) :
    scalar • euclideanMk x y =
      euclideanMk (scalar * x) (scalar * y) := by
  apply euclideanToPhase.injective
  rfl

/-- The real coordinate line is the canonical central algebra inside the
native Euclidean phase field. -/
noncomputable instance euclideanPhaseAlgebraReal :
    Algebra ℝ EuclideanPhase :=
  Algebra.ofModule
    (fun scalar left right => by
      rw [eq_euclideanMk_coordinates left,
        eq_euclideanMk_coordinates right]
      simp only [euclidean_smul_mk,
        euclideanMk_mul]
      congr 1 <;> ring)
    (fun scalar left right => by
      rw [eq_euclideanMk_coordinates left,
        eq_euclideanMk_coordinates right]
      simp only [euclidean_smul_mk,
        euclideanMk_mul]
      congr 1 <;> ring)

noncomputable instance euclideanPhaseNormedAlgebraReal :
    NormedAlgebra ℝ EuclideanPhase where
  norm_smul_le := NormedSpace.norm_smul_le

@[simp]
theorem euclidean_algebraMap_real
    (value : ℝ) :
    algebraMap ℝ EuclideanPhase value =
      euclideanMk value 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  change
    value • euclideanMk 1 0 =
      euclideanMk value 0
  rw [euclidean_smul_mk]
  congr 1 <;> ring

/-- The coordinate identity as a real-linear equivalence. -/
noncomputable def euclideanPhaseLinearEquiv :
    EuclideanPhase ≃ₗ[ℝ] PhaseScalar where
  toFun := euclideanToPhase
  invFun := euclideanToPhase.symm
  left_inv := euclideanToPhase.left_inv
  right_inv := euclideanToPhase.right_inv
  map_add' := by intros; rfl
  map_smul' scalar value := by
    rw [eq_euclideanMk_coordinates value]
    rfl

/-- Euclidean norm is bounded above by the `ℓ¹` convergence norm after
transport. -/
theorem euclidean_norm_le_phase_norm
    (value : EuclideanPhase) :
    ‖value‖ ≤ ‖euclideanToPhase value‖ := by
  rw [euclideanNorm_eq, phaseNorm_eq]
  change
    Real.sqrt
        (euclideanRe value ^ 2 +
          euclideanIm value ^ 2) ≤
      |euclideanRe value| + |euclideanIm value|
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · calc
      euclideanRe value ^ 2 +
            euclideanIm value ^ 2 ≤
          euclideanRe value ^ 2 +
              2 * |euclideanRe value| *
                |euclideanIm value| +
            euclideanIm value ^ 2 := by
        nlinarith [
          mul_nonneg
            (abs_nonneg (euclideanRe value))
            (abs_nonneg (euclideanIm value))]
      _ =
          (|euclideanRe value| +
            |euclideanIm value|) ^ 2 := by
        rw [← sq_abs (euclideanRe value),
          ← sq_abs (euclideanIm value)]
        ring

/-- The `ℓ¹` convergence norm is bounded by twice the Euclidean norm after
transport. -/
theorem phase_norm_le_two_mul_euclidean_norm
    (value : EuclideanPhase) :
    ‖euclideanToPhase value‖ ≤ 2 * ‖value‖ := by
  rw [euclideanNorm_eq, phaseNorm_eq]
  change
    |euclideanRe value| + |euclideanIm value| ≤
      2 *
        Real.sqrt
          (euclideanRe value ^ 2 +
            euclideanIm value ^ 2)
  have hre :
      |euclideanRe value| ≤
        Real.sqrt
          (euclideanRe value ^ 2 +
            euclideanIm value ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (euclideanIm value)]
  have him :
      |euclideanIm value| ≤
        Real.sqrt
          (euclideanRe value ^ 2 +
            euclideanIm value ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (euclideanRe value)]
  linarith

/-- Continuous coordinate identity from the holomorphic Euclidean carrier to
the `ℓ¹` convergence carrier. -/
noncomputable def euclideanToPhaseCLM :
    EuclideanPhase →L[ℝ] PhaseScalar :=
  LinearMap.mkContinuous
    euclideanPhaseLinearEquiv.toLinearMap
    2
    phase_norm_le_two_mul_euclidean_norm

/-- Continuous inverse coordinate identity. -/
noncomputable def phaseToEuclideanCLM :
    PhaseScalar →L[ℝ] EuclideanPhase :=
  LinearMap.mkContinuous
    euclideanPhaseLinearEquiv.symm.toLinearMap
    1
    (fun value => by
      have h :=
        euclidean_norm_le_phase_norm
          (euclideanToPhase.symm value)
      change
        ‖euclideanPhaseLinearEquiv.symm value‖ ≤
          1 * ‖value‖
      rw [one_mul]
      change
        ‖euclideanToPhase.symm value‖ ≤ ‖value‖
      simpa using h)

/-- The two native phase carriers are the same topological ring, with
different but equivalent complete norms. -/
noncomputable def euclideanPhaseHomeomorph :
    EuclideanPhase ≃ₜ PhaseScalar :=
  Homeomorph.mk
    euclideanToPhase
    euclideanToPhaseCLM.continuous
    phaseToEuclideanCLM.continuous

/-! ## Native coordinate power series -/

@[simp]
theorem euclideanMk_real_pow
    (value : ℝ)
    (power : ℕ) :
    euclideanMk value 0 ^ power =
      euclideanMk (value ^ power) 0 := by
  induction power with
  | zero => simp
  | succ power ih =>
      rw [pow_succ, ih, euclideanMk_mul]
      congr 1 <;> ring

/-- Even powers of a purely imaginary native phase are real. -/
theorem euclideanMk_imag_pow_even
    (value : ℝ)
    (power : ℕ) :
    euclideanMk 0 value ^ (2 * power) =
      euclideanMk
        ((-1 : ℝ) ^ power *
          value ^ (2 * power))
        0 := by
  rw [pow_mul]
  have hsquare :
      euclideanMk 0 value ^ 2 =
        euclideanMk (-(value ^ 2)) 0 := by
    rw [pow_two, euclideanMk_mul]
    congr 1 <;> ring
  rw [hsquare, euclideanMk_real_pow]
  congr 1
  rw [neg_pow, pow_mul]

/-- Odd powers of a purely imaginary native phase are imaginary. -/
theorem euclideanMk_imag_pow_odd
    (value : ℝ)
    (power : ℕ) :
    euclideanMk 0 value ^ (2 * power + 1) =
      euclideanMk 0
        ((-1 : ℝ) ^ power *
          value ^ (2 * power + 1)) := by
  rw [pow_succ, euclideanMk_imag_pow_even,
    euclideanMk_mul]
  congr 1
  · ring
  · rw [pow_succ]
    ring

/-- Real coordinate insertion as a continuous real-linear map. -/
noncomputable def euclideanRealCLM :
    ℝ →L[ℝ] EuclideanPhase :=
  LinearMap.mkContinuous
    { toFun := fun value => euclideanMk value 0
      map_add' := fun left right => by
        rw [euclideanMk_add]
        congr 1
        ring
      map_smul' := fun scalar value =>
        by
          simpa [smul_eq_mul] using
            (euclidean_smul_mk scalar value 0).symm }
    1
    (fun value => by
      rw [euclideanNorm_eq]
      change
        Real.sqrt (value ^ 2 + 0 ^ 2) ≤
          1 * ‖value‖
      simpa using
        (le_of_eq (Real.sqrt_sq_eq_abs value)))

@[simp]
theorem euclideanRealCLM_apply
    (value : ℝ) :
    euclideanRealCLM value =
      euclideanMk value 0 :=
  rfl

/-- Imaginary coordinate insertion as a continuous real-linear map. -/
noncomputable def euclideanImagCLM :
    ℝ →L[ℝ] EuclideanPhase :=
  LinearMap.mkContinuous
    { toFun := fun value => euclideanMk 0 value
      map_add' := fun left right => by
        rw [euclideanMk_add]
        congr 1
        ring
      map_smul' := fun scalar value =>
        by
          simpa [smul_eq_mul] using
            (euclidean_smul_mk scalar 0 value).symm }
    1
    (fun value => by
      rw [euclideanNorm_eq]
      change
        Real.sqrt (0 ^ 2 + value ^ 2) ≤
          1 * ‖value‖
      simpa using
        (le_of_eq (Real.sqrt_sq_eq_abs value)))

@[simp]
theorem euclideanImagCLM_apply
    (value : ℝ) :
    euclideanImagCLM value =
      euclideanMk 0 value :=
  rfl

/-- Even native exponential-series terms on an imaginary input reproduce
the real cosine series. -/
theorem nativeExpSeries_imag_even
    (value : ℝ)
    (power : ℕ) :
    NormedSpace.expSeries ℝ EuclideanPhase
        (2 * power)
        (fun _ => euclideanMk 0 value) =
      euclideanMk
        (((-1 : ℝ) ^ power *
            value ^ (2 * power)) /
          (Nat.factorial (2 * power) : ℝ))
        0 := by
  rw [NormedSpace.expSeries_apply_eq,
    euclideanMk_imag_pow_even]
  rw [euclidean_smul_mk]
  congr 1
  · change
      (Nat.factorial (2 * power) : ℝ)⁻¹ *
          ((-1 : ℝ) ^ power *
            value ^ (2 * power)) =
        ((-1 : ℝ) ^ power *
            value ^ (2 * power)) /
          (Nat.factorial (2 * power) : ℝ)
    rw [div_eq_mul_inv]
    ring
  · ring

/-- Odd native exponential-series terms on an imaginary input reproduce
the imaginary sine series. -/
theorem nativeExpSeries_imag_odd
    (value : ℝ)
    (power : ℕ) :
    NormedSpace.expSeries ℝ EuclideanPhase
        (2 * power + 1)
        (fun _ => euclideanMk 0 value) =
      euclideanMk 0
        (((-1 : ℝ) ^ power *
            value ^ (2 * power + 1)) /
          (Nat.factorial (2 * power + 1) : ℝ)) := by
  rw [NormedSpace.expSeries_apply_eq,
    euclideanMk_imag_pow_odd]
  rw [euclidean_smul_mk]
  congr 1
  · simp
  · change
      (Nat.factorial (2 * power + 1) : ℝ)⁻¹ *
          ((-1 : ℝ) ^ power *
            value ^ (2 * power + 1)) =
        ((-1 : ℝ) ^ power *
            value ^ (2 * power + 1)) /
          (Nat.factorial (2 * power + 1) : ℝ)
    rw [div_eq_mul_inv]
    ring

set_option maxHeartbeats 4000000 in
/-- The native exponential power series on the imaginary axis sums to the
native cosine/sine pair. -/
theorem hasSum_nativeExpSeries_imag
    (value : ℝ) :
    HasSum
      (fun power =>
        NormedSpace.expSeries ℝ EuclideanPhase
          power (fun _ => euclideanMk 0 value))
      (euclideanMk (Real.cos value) (Real.sin value)) := by
  have hcos :=
    (Real.hasSum_cos value).map
      euclideanRealCLM
      euclideanRealCLM.continuous
  have hsin :=
    (Real.hasSum_sin value).map
      euclideanImagCLM
      euclideanImagCLM.continuous
  have heven :
      HasSum
        (fun power =>
          NormedSpace.expSeries ℝ EuclideanPhase
            (2 * power)
            (fun _ => euclideanMk 0 value))
        (euclideanMk (Real.cos value) 0) := by
    simpa [Function.comp_def,
      euclideanRealCLM,
      nativeExpSeries_imag_even] using hcos
  have hodd :
      HasSum
        (fun power =>
          NormedSpace.expSeries ℝ EuclideanPhase
            (2 * power + 1)
            (fun _ => euclideanMk 0 value))
        (euclideanMk 0 (Real.sin value)) := by
    simpa [Function.comp_def,
      euclideanImagCLM,
      nativeExpSeries_imag_odd] using hsin
  convert
    HasSum.even_add_odd
      (f := fun power =>
        NormedSpace.expSeries ℝ EuclideanPhase
          power (fun _ => euclideanMk 0 value))
      heven hodd using 1 <;>
    simp only [euclideanMk_add, add_zero, zero_add]

/-! ## Intrinsic native holomorphy -/

/-- Native phase exponential defined by its Banach-algebra power series. -/
def nativeEuclideanExp :
    EuclideanPhase → EuclideanPhase :=
  NormedSpace.exp

/-- The native exponential is holomorphic (analytic over the native
Euclidean phase field) at every phase. -/
theorem analyticAt_nativeEuclideanExp
    (value : EuclideanPhase) :
    AnalyticAt EuclideanPhase nativeEuclideanExp value := by
  exact NormedSpace.exp_analytic value

/-- The native exponential is differentiable everywhere over its own phase
field. -/
theorem differentiable_nativeEuclideanExp :
    Differentiable EuclideanPhase nativeEuclideanExp :=
  fun value =>
    (analyticAt_nativeEuclideanExp value).differentiableAt

/-- Native exponential on the imaginary axis, proved directly from the
native power series. -/
theorem nativeEuclideanExp_imag
    (value : ℝ) :
    nativeEuclideanExp (euclideanMk 0 value) =
      euclideanMk
        (Real.cos value)
        (Real.sin value) := by
  rw [nativeEuclideanExp,
    NormedSpace.exp_eq_expSeries_sum ℝ]
  change
    (∑' power,
      NormedSpace.expSeries ℝ EuclideanPhase
        power (fun _ => euclideanMk 0 value)) =
      euclideanMk
        (Real.cos value)
        (Real.sin value)
  exact (hasSum_nativeExpSeries_imag value).tsum_eq

/-- Native exponential on the real axis. -/
theorem nativeEuclideanExp_real
    (value : ℝ) :
    nativeEuclideanExp (euclideanMk value 0) =
      euclideanMk (Real.exp value) 0 := by
  have hmap :=
    NormedSpace.map_exp
      (algebraMap ℝ EuclideanPhase)
      (continuous_algebraMap ℝ EuclideanPhase)
      value
  rw [← Real.exp_eq_exp_ℝ] at hmap
  simpa [nativeEuclideanExp] using hmap.symm

/-- Closed native coordinate formula for the native holomorphic
exponential. -/
theorem nativeEuclideanExp_coordinates
    (x y : ℝ) :
    nativeEuclideanExp (euclideanMk x y) =
      euclideanMk
        (Real.exp x * Real.cos y)
        (Real.exp x * Real.sin y) := by
  have hsplit :
      euclideanMk x y =
      euclideanMk x 0 +
          euclideanMk 0 y := by
    simpa using
      (euclideanMk_add x 0 0 y).symm
  rw [hsplit]
  change
    NormedSpace.exp
        (euclideanMk x 0 +
          euclideanMk 0 y) =
      euclideanMk
        (Real.exp x * Real.cos y)
        (Real.exp x * Real.sin y)
  rw [NormedSpace.exp_add_of_commute
      (Commute.all _ _)]
  change
    nativeEuclideanExp (euclideanMk x 0) *
        nativeEuclideanExp (euclideanMk 0 y) =
      _
  rw [nativeEuclideanExp_real,
    nativeEuclideanExp_imag,
    euclideanMk_mul]
  congr 1 <;> ring

/-- Real constants inserted into the native phase field. -/
def euclideanOfReal (value : ℝ) : EuclideanPhase :=
  euclideanMk value 0

/-- Native imaginary unit. -/
def euclideanI : EuclideanPhase :=
  euclideanMk 0 1

@[simp]
theorem euclideanI_sq :
    euclideanI ^ 2 = -1 := by
  apply euclideanToPhase.injective
  change
    euclideanPhaseRingEquiv (euclideanI ^ 2) =
      euclideanPhaseRingEquiv (-1)
  rw [map_pow, map_neg, map_one]
  change
    phaseMk 0 1 ^ 2 = -(1 : PhaseScalar)
  rw [pow_two, phaseMk_mul]
  simpa using (phaseMk_neg 1 0).symm

/-- Entire native inverse-power kernel
`s ↦ exp(-log(n) s)`. -/
def nativeEuclideanPowerKernel
    (label : ℕ)
    (s : EuclideanPhase) :
    EuclideanPhase :=
  nativeEuclideanExp
    (-(euclideanOfReal (Real.log label)) * s)

/-- Every fixed native inverse-power kernel is holomorphic on the entire
native phase field. -/
theorem analyticAt_nativeEuclideanPowerKernel
    (label : ℕ)
    (s : EuclideanPhase) :
    AnalyticAt EuclideanPhase
      (nativeEuclideanPowerKernel label) s := by
  unfold nativeEuclideanPowerKernel
  apply (analyticAt_nativeEuclideanExp _).comp
  fun_prop

/-- The coordinate homeomorphism commutes exactly with the Banach-algebra
native exponential. -/
theorem euclideanToPhase_exp
    (value : EuclideanPhase) :
    euclideanToPhase (nativeEuclideanExp value) =
      NormedSpace.exp (euclideanToPhase value) := by
  exact
    NormedSpace.map_exp
      euclideanPhaseRingEquiv.toRingHom
      euclideanToPhaseCLM.continuous
      value

/-- The same native exponential coordinate formula in the original `ℓ¹`
convergence carrier. -/
theorem phaseExp_coordinates
    (x y : ℝ) :
    NormedSpace.exp (phaseMk x y) =
      phaseMk
        (Real.exp x * Real.cos y)
        (Real.exp x * Real.sin y) := by
  have h :=
    euclideanToPhase_exp (euclideanMk x y)
  rw [nativeEuclideanExp_coordinates] at h
  exact h.symm

/-- Exact transport of the holomorphic inverse-power kernel into the
existing complete `ℓ¹` convergence carrier. -/
theorem euclideanToPhase_powerKernel
    (label : ℕ)
    (s : EuclideanPhase) :
    euclideanToPhase
        (nativeEuclideanPowerKernel label s) =
      NormedSpace.exp
        (-(phaseMk (Real.log label) 0) *
          euclideanToPhase s) := by
  rw [nativeEuclideanPowerKernel,
    euclideanToPhase_exp]
  congr 1

/-- Exact agreement between the holomorphic native inverse-power kernel and
the existing explicit Euler term. -/
theorem euclideanPowerKernel_eq_spectralPowerTerm
    {label : ℕ}
    (hlabel : label ≠ 0)
    (σ τ : ℝ) :
    euclideanToPhase
        (nativeEuclideanPowerKernel label
          (euclideanMk σ τ)) =
      spectralPowerTerm σ τ label := by
  rw [euclideanToPhase_powerKernel]
  rw [euclideanToPhase_mk]
  rw [show
      -(phaseMk (Real.log ↑label) 0) *
          phaseMk σ τ =
        phaseMk
          (-(σ * Real.log label))
          (-(τ * Real.log label)) by
    rw [phaseMk_neg, phaseMk_mul]
    congr 1 <;> ring]
  rw [phaseExp_coordinates]
  rw [Real.cos_neg, Real.sin_neg]
  have hkernel :=
    nativeAnalyticPowerKernel_eq_spectralPowerTerm
      hlabel (σ, τ)
  rw [← hkernel]
  unfold nativeAnalyticPowerKernel
  congr 1 <;> ring

/-!
Thus the native Euclidean field does not merely provide an abstract
holomorphic replacement.  Its entire inverse-power kernel is exactly the
existing EEP Euler kernel after the explicit native ring homeomorphism.
-/

end

end NativePhaseHolomorphy
end AnalyticEEP
end HatHull
end EEPRH
