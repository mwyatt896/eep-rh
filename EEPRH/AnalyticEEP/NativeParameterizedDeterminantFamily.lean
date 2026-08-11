import EEPRH.AnalyticEEP.NativeFredholmDeterminantBridge
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Native real-parameter determinant family

This module varies the amplitude of the native reflected phase block while
retaining the legal two-sided marked Hat scale line.  For a native real
parameter `x`, the exact local determinant factor at scale `n` is

`1 + x ^ 2 * selfDualScaleWeight n ^ 2`.

The resulting product converges uniformly on every compact real parameter
set.  Its canonical symmetric finite products therefore converge locally
uniformly to a continuous, strictly positive limit.

This is a generic native real-parameter determinant family.  It is not an
Euler profile, Gamma factor, zeta function, Xi function, analytic
continuation, or RH statement.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeParameterizedDeterminantFamily

open scoped BigOperators Classical Topology
open Filter Finset
open NativeSpectralEulerHalfPlane
open NativeSpectralEulerOperator
open NativeFiniteScaleVaryingTransfer
open NativeScaleDecayingTransferLimit
open NativeFredholmDeterminantBridge

noncomputable section

/-! ## Parameterized local factors and finite truncations -/

/-- Native parameter-dependent perturbation of the identity at one scale. -/
def parameterizedScalePerturbation
    (scale : ℤ)
    (x : ℝ) :
    ℝ :=
  x ^ 2 * selfDualScaleWeight scale ^ 2

/-- Exact local determinant factor at one marked Hat scale. -/
def parameterizedLocalFactor
    (scale : ℤ)
    (x : ℝ) :
    ℝ :=
  1 + parameterizedScalePerturbation scale x

/-- Canonical symmetric finite determinant at radius `radius`. -/
def finiteSymmetricParameterizedDeterminant
    (radius : ℕ)
    (x : ℝ) :
    ℝ :=
  ∏ scale ∈ symmetricScaleWindow radius,
    parameterizedLocalFactor scale x

/-- Infinite native parameterized determinant product. -/
def nativeParameterizedDeterminant
    (x : ℝ) :
    ℝ :=
  ∏' scale : ℤ, parameterizedLocalFactor scale x

/-- Native reflected phase with real amplitude `x` at one marked scale. -/
def parameterizedDecayingScalePhase
    (scale : ℤ)
    (x : ℝ) :
    PhaseScalar :=
  phaseMk 0
    (x * selfDualScaleWeight scale)

/--
Actual finite block matrix for the parameterized identity-plus-phase
transfer on one canonical symmetric marked-scale window.
-/
def finiteSymmetricParameterizedBlockMatrix
    (radius : ℕ)
    (x : ℝ) :
    Matrix
      (Fin 2 × SymmetricScale radius)
      (Fin 2 × SymmetricScale radius)
      ℝ :=
  Matrix.blockDiagonal
    (fun scale : SymmetricScale radius =>
      phaseTransferBlockMatrix
        (1 +
          parameterizedDecayingScalePhase
            scale.1 x))

theorem parameterizedScalePerturbation_nonneg
    (scale : ℤ)
    (x : ℝ) :
    0 ≤ parameterizedScalePerturbation scale x := by
  exact mul_nonneg (sq_nonneg x)
    (sq_nonneg (selfDualScaleWeight scale))

theorem one_le_parameterizedLocalFactor
    (scale : ℤ)
    (x : ℝ) :
    1 ≤ parameterizedLocalFactor scale x := by
  exact le_add_of_nonneg_right
    (parameterizedScalePerturbation_nonneg scale x)

theorem continuous_parameterizedLocalFactor
    (scale : ℤ) :
    Continuous
      (parameterizedLocalFactor scale) := by
  exact continuous_const.add
    ((continuous_id.pow 2).mul continuous_const)

/-- The exact one-block determinant is the parameterized local factor. -/
theorem det_identityPlusParameterizedScalePhaseBlock
    (scale : ℤ)
    (x : ℝ) :
    Matrix.det
        (phaseTransferBlockMatrix
          (1 +
            parameterizedDecayingScalePhase
              scale x)) =
      parameterizedLocalFactor scale x := by
  rw [det_phaseTransferBlockMatrix]
  simp [parameterizedDecayingScalePhase,
    parameterizedLocalFactor,
    parameterizedScalePerturbation]
  ring

/--
The ordinary determinant of every finite parameterized block matrix is
exactly its canonical local-factor product.
-/
theorem det_finiteSymmetricParameterizedBlockMatrix
    (radius : ℕ)
    (x : ℝ) :
    Matrix.det
        (finiteSymmetricParameterizedBlockMatrix
          radius x) =
      finiteSymmetricParameterizedDeterminant
        radius x := by
  rw [finiteSymmetricParameterizedBlockMatrix,
    Matrix.det_blockDiagonal]
  simp only [
    det_identityPlusParameterizedScalePhaseBlock]
  exact
    (Finset.prod_subtype
      (symmetricScaleWindow radius)
      (fun scale => Iff.rfl)
      (fun scale =>
        parameterizedLocalFactor scale x)).symm

theorem finiteSymmetricParameterizedDeterminant_pos
    (radius : ℕ)
    (x : ℝ) :
    0 < finiteSymmetricParameterizedDeterminant radius x := by
  exact zero_lt_one.trans_le
    (Finset.one_le_prod
      (fun scale _ =>
        one_le_parameterizedLocalFactor scale x))

/-! ## Compact-uniform convergence -/

theorem summable_parameterizedScalePerturbation
    (x : ℝ) :
    Summable
      (fun scale : ℤ =>
        parameterizedScalePerturbation scale x) := by
  simpa [parameterizedScalePerturbation] using
    summable_selfDualScaleWeight_sq.mul_left (x ^ 2)

theorem multipliable_parameterizedLocalFactor
    (x : ℝ) :
    Multipliable
      (fun scale : ℤ =>
        parameterizedLocalFactor scale x) := by
  exact Real.multipliable_one_add_of_summable
    (summable_parameterizedScalePerturbation x)

/--
The native parameterized product converges uniformly over every compact set
of real parameters.
-/
theorem hasProdUniformlyOn_parameterizedLocalFactor
    {K : Set ℝ}
    (hK : IsCompact K) :
    HasProdUniformlyOn
      parameterizedLocalFactor
      nativeParameterizedDeterminant
      K := by
  obtain ⟨B, hBpos, hB⟩ :=
    hK.isBounded.exists_pos_norm_le
  have hu :
      Summable
        (fun scale : ℤ =>
          B ^ 2 * selfDualScaleWeight scale ^ 2) := by
    exact summable_selfDualScaleWeight_sq.mul_left (B ^ 2)
  apply Summable.hasProdUniformlyOn_one_add hK hu
  · exact Filter.Eventually.of_forall (fun scale x hx => by
      rw [parameterizedScalePerturbation, norm_mul,
        norm_pow, norm_pow, Real.norm_eq_abs,
        Real.norm_eq_abs,
        abs_of_nonneg (selfDualScaleWeight_nonneg scale)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg x) (hB x hx) 2)
        (sq_nonneg (selfDualScaleWeight scale)))
  · intro scale
    exact
      ((continuous_id.pow 2).mul continuous_const).continuousOn

/--
Canonical symmetric finite products converge uniformly on every compact
parameter set.
-/
theorem tendstoUniformlyOn_finiteSymmetricParameterizedDeterminant
    {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn
      finiteSymmetricParameterizedDeterminant
      nativeParameterizedDeterminant
      atTop
      K := by
  have hprod :=
    hasProdUniformlyOn_parameterizedLocalFactor hK
  have hsym :
      HasProd
        (UniformOnFun.ofFun {K} ∘
          parameterizedLocalFactor)
        (UniformOnFun.ofFun {K}
          nativeParameterizedDeterminant)
        (SummationFilter.symmetricIcc ℤ) :=
    hprod.mono_left
      (SummationFilter.symmetricIcc ℤ).le_atTop
  have ht :
      Tendsto
        (fun radius : ℕ =>
          ∏ scale ∈
            Finset.Icc (-(radius : ℤ)) (radius : ℤ),
            UniformOnFun.ofFun {K}
              (parameterizedLocalFactor scale))
        atTop
        (𝓝
          (UniformOnFun.ofFun {K}
            nativeParameterizedDeterminant)) :=
    SummationFilter.hasProd_symmetricIcc_iff.mp hsym
  have ht' :
      Tendsto
        (fun radius : ℕ =>
          UniformOnFun.ofFun {K}
            (finiteSymmetricParameterizedDeterminant radius))
        atTop
        (𝓝
          (UniformOnFun.ofFun {K}
            nativeParameterizedDeterminant)) := by
    have heq :
        (fun radius : ℕ =>
          UniformOnFun.ofFun {K}
            (finiteSymmetricParameterizedDeterminant radius)) =
          (fun radius : ℕ =>
            ∏ scale ∈
              Finset.Icc (-(radius : ℤ)) (radius : ℤ),
              UniformOnFun.ofFun {K}
                (parameterizedLocalFactor scale)) := by
      funext radius
      rw [← UniformOnFun.ofFun_prod]
      apply congrArg (UniformOnFun.ofFun {K})
      funext x
      simp [finiteSymmetricParameterizedDeterminant,
        symmetricScaleWindow]
    rw [heq]
    exact ht
  exact
    ((UniformOnFun.tendsto_iff_tendstoUniformlyOn
      (𝔖 := {K})).mp ht') K (by simp)

/-! ## Continuity and strict positivity -/

theorem continuous_finiteSymmetricParameterizedDeterminant
    (radius : ℕ) :
    Continuous
      (finiteSymmetricParameterizedDeterminant radius) := by
  apply
    continuous_finsetProd
      (symmetricScaleWindow radius)
  intro scale _
  exact continuous_parameterizedLocalFactor scale

/-- The infinite native parameterized determinant is continuous. -/
theorem continuous_nativeParameterizedDeterminant :
    Continuous nativeParameterizedDeterminant := by
  rw [← continuousOn_univ]
  apply
    (hasProdLocallyUniformlyOn_of_forall_compact
      isOpen_univ
      (fun K _ hK =>
        hasProdUniformlyOn_parameterizedLocalFactor hK)).continuousOn
  exact Filter.Frequently.of_forall
    (fun (scales : Finset ℤ) =>
      (continuous_finsetProd scales
        (fun scale _ =>
          continuous_parameterizedLocalFactor
            scale)).continuousOn)

/-- The infinite determinant is at least one for every real parameter. -/
theorem one_le_nativeParameterizedDeterminant
    (x : ℝ) :
    1 ≤ nativeParameterizedDeterminant x := by
  exact ge_of_tendsto'
    (multipliable_parameterizedLocalFactor x).hasProd
    (fun scales =>
      Finset.one_le_prod
        (fun scale _ =>
          one_le_parameterizedLocalFactor scale x))

/-- The native parameterized determinant is strictly positive everywhere. -/
theorem nativeParameterizedDeterminant_pos
    (x : ℝ) :
    0 < nativeParameterizedDeterminant x :=
  zero_lt_one.trans_le
    (one_le_nativeParameterizedDeterminant x)

/-!
## Exact boundary

The module supplies a continuous, strictly positive, compact-locally uniform
real parameter family of canonical native Hat determinant limits.  The
profile is generic: no theorem here identifies its scale weights or parameter
dependence with an arithmetic Euler or Archimedean profile, and no complex
analytic or Riemann-hypothesis conclusion is drawn.
-/

end

end NativeParameterizedDeterminantFamily
end AnalyticEEP
end HatHull
end EEPRH
