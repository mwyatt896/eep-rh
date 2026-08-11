import EEPRH.AnalyticEEP.NativeScaleDecayingTransferLimit
import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Native finite-determinant bridge

Mathlib currently contains Fredholm operators and the Fredholm alternative,
but it does not contain trace-class operators or a Fredholm determinant.
Consequently an identity-plus-compact operator cannot yet be assigned a
library-level Fredholm determinant.

This module proves the strongest exact bridge available without adding that
missing analytic infrastructure:

* symmetric finite Hat-scale windows define actual finite block matrices;
* their matrix determinants are exactly the products of the native local
  factors `1 + selfDualScaleWeight scale ^ 2`;
* the finite-rank transfer operators converge in operator norm to the compact
  native transfer;
* the exact finite matrix determinants converge to the unconditional native
  product; and
* that limiting product is at least one, hence strictly positive.

Thus the proposed determinant is not merely a symbolic name for a product:
it is the proved limit of ordinary determinants of canonical finite
truncations.  Calling it the Fredholm determinant of the infinite operator
still requires a trace-class/Fredholm-determinant development and a theorem
identifying that library object with this truncation-independent limit.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeFredholmDeterminantBridge

open scoped BigOperators Classical Topology
open Filter Finset
open NativeFiniteScaleVaryingTransfer
open NativeScaleDecayingTransferLimit

noncomputable section

/-! ## Canonical symmetric marked-scale truncations -/

/-- Integral Hat scales visible in the radius-`radius` symmetric window. -/
def symmetricScaleWindow
    (radius : ℕ) :
    Finset ℤ :=
  Finset.Icc (-(radius : ℤ)) (radius : ℤ)

/-- The finite type of scales in one canonical symmetric window. -/
abbrev SymmetricScale
    (radius : ℕ) :=
  ↥(symmetricScaleWindow radius)

/-- Finite-rank native transfer supported on the symmetric scale window. -/
def finiteSymmetricScaleTransfer
    (radius : ℕ) :
    NativeMarkedScalePhaseCarrier →L[ℝ]
      NativeMarkedScalePhaseCarrier :=
  finiteScaleTransfer
    (symmetricScaleWindow radius)

/--
Actual finite block matrix for identity plus the native phase deviation in a
symmetric marked-scale window.
-/
def finiteSymmetricBlockMatrix
    (radius : ℕ) :
    Matrix
      (Fin 2 × SymmetricScale radius)
      (Fin 2 × SymmetricScale radius)
      ℝ :=
  Matrix.blockDiagonal
    (fun scale : SymmetricScale radius =>
      phaseTransferBlockMatrix
        (1 + decayingScalePhase scale.1))

/-- Product of the exact native local determinant factors in one window. -/
def finiteSymmetricLocalDeterminant
    (radius : ℕ) :
    ℝ :=
  ∏ scale ∈ symmetricScaleWindow radius,
    localScaleDeterminant scale

/-! ## Exact finite determinant theorem -/

/--
The determinant of the actual finite block matrix is exactly the native
finite local-factor product.
-/
theorem det_finiteSymmetricBlockMatrix
    (radius : ℕ) :
    Matrix.det
        (finiteSymmetricBlockMatrix radius) =
      finiteSymmetricLocalDeterminant radius := by
  rw [finiteSymmetricBlockMatrix,
    Matrix.det_blockDiagonal]
  simp only [det_identityPlusDecayingScalePhaseBlock]
  exact
    (Finset.prod_subtype
      (symmetricScaleWindow radius)
      (fun scale => Iff.rfl)
      localScaleDeterminant).symm

/-- Every canonical finite matrix determinant is at least one. -/
theorem one_le_finiteSymmetricLocalDeterminant
    (radius : ℕ) :
    1 ≤ finiteSymmetricLocalDeterminant radius := by
  exact
    Finset.one_le_prod
      (fun scale _ =>
        le_add_of_nonneg_right
          (sq_nonneg
            (selfDualScaleWeight scale)))

/-- In particular, every finite matrix determinant is strictly positive. -/
theorem det_finiteSymmetricBlockMatrix_pos
    (radius : ℕ) :
    0 <
      Matrix.det
        (finiteSymmetricBlockMatrix radius) := by
  rw [det_finiteSymmetricBlockMatrix]
  exact
    zero_lt_one.trans_le
      (one_le_finiteSymmetricLocalDeterminant radius)

/-! ## Operator-norm and determinant convergence -/

/--
The canonical symmetric finite-rank transfers converge in operator norm to
the compact native marked-scale transfer.
-/
theorem tendsto_finiteSymmetricScaleTransfer :
    Tendsto finiteSymmetricScaleTransfer
      atTop
      (𝓝 nativeScaleDecayingTransfer) := by
  have hsym :
      HasSum coordinateScaleTransfer
        nativeScaleDecayingTransfer
        (SummationFilter.symmetricIcc ℤ) :=
    hasSum_coordinateScaleTransfer.mono_left
      (SummationFilter.symmetricIcc ℤ).le_atTop
  have heq :
      finiteSymmetricScaleTransfer =
        (fun radius : ℕ =>
          ∑ scale ∈
              Finset.Icc
                (-(radius : ℤ))
                (radius : ℤ),
            coordinateScaleTransfer scale) := by
    funext radius
    rfl
  rw [heq]
  exact
    SummationFilter.hasSum_symmetricIcc_iff.mp
      hsym

/--
Identity plus the canonical finite-rank transfers converges in operator norm
to identity plus the compact native transfer.
-/
theorem tendsto_identityPlusFiniteSymmetricScaleTransfer :
    Tendsto
      (fun radius : ℕ =>
        ContinuousLinearMap.id ℝ
            NativeMarkedScalePhaseCarrier +
          finiteSymmetricScaleTransfer radius)
      atTop
      (𝓝 nativeIdentityPlusScaleDecayingTransfer) := by
  simpa [nativeIdentityPlusScaleDecayingTransfer] using
    tendsto_const_nhds.add
      tendsto_finiteSymmetricScaleTransfer

/--
The exact ordinary determinants of the canonical finite block matrices
converge to the unconditional native determinant product.
-/
theorem tendsto_det_finiteSymmetricBlockMatrix :
    Tendsto
      (fun radius : ℕ =>
        Matrix.det
          (finiteSymmetricBlockMatrix radius))
      atTop
      (𝓝
        (∏' scale : ℤ,
          localScaleDeterminant scale)) := by
  rw [show
      (fun radius : ℕ =>
        Matrix.det
          (finiteSymmetricBlockMatrix radius)) =
        finiteSymmetricLocalDeterminant by
      funext radius
      exact det_finiteSymmetricBlockMatrix radius]
  have hsym :
      HasProd localScaleDeterminant
        (∏' scale : ℤ,
          localScaleDeterminant scale)
        (SummationFilter.symmetricIcc ℤ) :=
    hasProd_localScaleDeterminant.mono_left
      (SummationFilter.symmetricIcc ℤ).le_atTop
  have heq :
      finiteSymmetricLocalDeterminant =
        (fun radius : ℕ =>
          ∏ scale ∈
              Finset.Icc
                (-(radius : ℤ))
                (radius : ℤ),
            localScaleDeterminant scale) := by
    funext radius
    rfl
  rw [heq]
  exact
    SummationFilter.hasProd_symmetricIcc_iff.mp
      hsym

/--
The limiting native determinant product is at least one.  This strengthens
the earlier nonzero result and fixes its sign.
-/
theorem one_le_tprod_localScaleDeterminant :
    1 ≤
      ∏' scale : ℤ,
        localScaleDeterminant scale := by
  exact
    ge_of_tendsto'
      tendsto_det_finiteSymmetricBlockMatrix
      (fun radius => by
        rw [det_finiteSymmetricBlockMatrix]
        exact
          one_le_finiteSymmetricLocalDeterminant
            radius)

/-- The canonical determinant limit is strictly positive. -/
theorem tprod_localScaleDeterminant_pos :
    0 <
      ∏' scale : ℤ,
        localScaleDeterminant scale :=
  zero_lt_one.trans_le
    one_le_tprod_localScaleDeterminant

/-!
## Exact remaining boundary

The preceding theorems construct a canonical, truncation-independent,
strictly positive determinant limit for the native identity-plus-compact
operator.  Mathlib does not currently provide the trace-class ideal,
trace norm, or Fredholm determinant needed to state that this scalar is the
library-level Fredholm determinant of
`nativeIdentityPlusScaleDecayingTransfer`.

That missing identification is analytic infrastructure, not an uncertainty
about the finite matrices or their limit.  It also would not identify this
native scalar with an Euler, Gamma, zeta, or Xi object; such an identification
requires a separately constructed EEP-specific spectral profile.
-/

end

end NativeFredholmDeterminantBridge
end AnalyticEEP
end HatHull
end EEPRH
