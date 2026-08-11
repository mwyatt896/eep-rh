import EEPRH.AnalyticEEP.NativeFiniteScaleVaryingTransfer
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Native scale-decaying transfer limit

This module replaces the constant infinite-scale transfer by an explicitly
decaying native Hat transfer.  The carrier is the Hilbert sum of two-channel
phase cells indexed by the integral marked Hat hierarchy

`scale ↦ markedScaleHierarchy scale`.

At scale `n`, the deviation block is multiplication by the native phase
scalar

`0 + selfDualScaleWeight n · ι`.

The two-sided geometric weight `2 ^ (-|n|)` is already proved summable by the
native self-dual Hat kernel.  We use it to prove:

* every one-scale transfer is finite rank and compact;
* their operator-norm series is summable;
* the infinite transfer is compact;
* finite products of the exact local block determinants converge; and
* the limiting product is nonzero.

Thus an identity-plus-compact native transfer exists on the full marked Hat
scale line.  The module does not define a trace, a Fredholm determinant, a
Gamma factor, zeta, Xi, analytic continuation, or RH.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeScaleDecayingTransferLimit

open scoped BigOperators Classical lp Topology RealInnerProductSpace
open NativeSpectralEulerHalfPlane
open NativeSpectralEulerOperator
open NativeFiniteScaleVaryingTransfer

noncomputable section

/-! ## Native infinite marked-scale carrier -/

/--
Two-channel Hilbert carrier indexed by integral positions in the legal marked
Hat hierarchy.
-/
abbrev NativeMarkedScalePhaseCarrier :=
  ℓ²(ℤ, PhaseHilbert)

/-- The hierarchy represented by an integral carrier coordinate. -/
def nativeMarkedScaleHierarchy
    (scale : ℤ) :
    TwoSidedHierarchy :=
  markedScaleHierarchy scale

/-- Distinct carrier coordinates label distinct legal marked Hat hierarchies. -/
theorem nativeMarkedScaleHierarchy_injective :
    Function.Injective nativeMarkedScaleHierarchy :=
  markedScaleHierarchy_injective

/-- Read one marked-scale phase coordinate. -/
def nativeMarkedScaleAt
    (scale : ℤ) :
    NativeMarkedScalePhaseCarrier →L[ℝ] PhaseHilbert :=
  lp.evalCLM ℝ
    (fun _ : ℤ => PhaseHilbert) 2 scale

/-- Insert one phase cell at one marked scale. -/
def nativeMarkedScaleSingle
    (scale : ℤ) :
    PhaseHilbert →L[ℝ] NativeMarkedScalePhaseCarrier :=
  lp.singleContinuousLinearMap ℝ
    (fun _ : ℤ => PhaseHilbert) 2 scale

/-! ## One-scale decaying transfer blocks -/

/-- Purely reflected native phase deviation at one marked Hat scale. -/
def decayingScalePhase
    (scale : ℤ) :
    PhaseScalar :=
  phaseMk 0 (selfDualScaleWeight scale)

/-- Exact Euclidean modulus of one decaying phase block. -/
theorem phaseEuclideanModulus_decayingScalePhase
    (scale : ℤ) :
    phaseEuclideanModulus
        (decayingScalePhase scale) =
      selfDualScaleWeight scale := by
  simp only [phaseEuclideanModulus, decayingScalePhase,
    phaseRe_mk, phaseIm_mk]
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num,
    zero_add]
  rw [Real.sqrt_sq_eq_abs,
    abs_of_nonneg (selfDualScaleWeight_nonneg scale)]

/-- Exact norm of one local phase multiplication block. -/
theorem norm_decayingScalePhaseOperator
    (scale : ℤ) :
    ‖phaseMultiplicationOperator
        (decayingScalePhase scale)‖ =
      selfDualScaleWeight scale := by
  rw [norm_phaseMultiplicationOperator,
    phaseEuclideanModulus_decayingScalePhase]

/--
One-coordinate transfer: read scale `n`, apply its decaying native phase
block, and return the result to the same marked scale.
-/
def coordinateScaleTransfer
    (scale : ℤ) :
    NativeMarkedScalePhaseCarrier →L[ℝ]
      NativeMarkedScalePhaseCarrier :=
  (nativeMarkedScaleSingle scale).comp
    ((phaseMultiplicationOperator
      (decayingScalePhase scale)).comp
        (nativeMarkedScaleAt scale))

@[simp]
theorem coordinateScaleTransfer_apply
    (scale : ℤ)
    (state : NativeMarkedScalePhaseCarrier) :
    coordinateScaleTransfer scale state =
      lp.single 2 scale
        (phaseMultiplicationOperator
          (decayingScalePhase scale)
          (state scale)) :=
  rfl

/-- Every one-coordinate transfer is compact (indeed finite rank). -/
theorem isCompactOperator_coordinateScaleTransfer
    (scale : ℤ) :
    IsCompactOperator
      (coordinateScaleTransfer scale) := by
  have hsingle :
      IsCompactOperator
        (nativeMarkedScaleSingle scale) :=
    isCompactOperator_of_locallyCompactSpace_rng
      (nativeMarkedScaleSingle scale)
  exact hsingle.comp_clm
    ((phaseMultiplicationOperator
      (decayingScalePhase scale)).comp
        (nativeMarkedScaleAt scale))

/-- The one-coordinate operator norm is bounded by its native scale weight. -/
theorem norm_coordinateScaleTransfer_le
    (scale : ℤ) :
    ‖coordinateScaleTransfer scale‖ ≤
      selfDualScaleWeight scale := by
  apply
    (coordinateScaleTransfer scale).opNorm_le_bound
      (selfDualScaleWeight_nonneg scale)
  intro state
  rw [coordinateScaleTransfer_apply,
    lp.norm_single (by norm_num),
    norm_phaseMultiplicationOperator_apply,
    phaseEuclideanModulus_decayingScalePhase]
  exact
    mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm
        (by norm_num : (2 : ENNReal) ≠ 0)
        state scale)
      (selfDualScaleWeight_nonneg scale)

/-- The operator-valued series is absolutely summable. -/
theorem summable_coordinateScaleTransfer :
    Summable coordinateScaleTransfer := by
  apply Summable.of_norm
  exact
    summable_selfDualScaleWeight.of_nonneg_of_le
      (fun scale => norm_nonneg
        (coordinateScaleTransfer scale))
      norm_coordinateScaleTransfer_le

/-! ## Compact infinite limit -/

/-- Finite-rank transfer supported on a finite set of marked Hat scales. -/
def finiteScaleTransfer
    (scales : Finset ℤ) :
    NativeMarkedScalePhaseCarrier →L[ℝ]
      NativeMarkedScalePhaseCarrier :=
  ∑ scale ∈ scales, coordinateScaleTransfer scale

/-- Every finite marked-scale truncation is compact. -/
theorem isCompactOperator_finiteScaleTransfer
    (scales : Finset ℤ) :
    IsCompactOperator
      (finiteScaleTransfer scales) := by
  classical
  induction scales using Finset.induction_on with
  | empty =>
      simpa [finiteScaleTransfer] using
        (isCompactOperator_zero :
          IsCompactOperator
            (0 :
              NativeMarkedScalePhaseCarrier →L[ℝ]
                NativeMarkedScalePhaseCarrier))
  | @insert scale scales hscale ih =>
      rw [finiteScaleTransfer,
        Finset.sum_insert hscale]
      exact
        (isCompactOperator_coordinateScaleTransfer scale).add ih

/--
The native scale-decaying transfer is the norm-convergent sum of all
one-scale phase blocks.
-/
def nativeScaleDecayingTransfer :
    NativeMarkedScalePhaseCarrier →L[ℝ]
      NativeMarkedScalePhaseCarrier :=
  ∑' scale : ℤ, coordinateScaleTransfer scale

/--
Finite marked-scale transfers converge in operator norm to the infinite
transfer.  `HasSum` here is the unconditional finite-subset net, so this is
strictly stronger than convergence along one chosen enumeration.
-/
theorem hasSum_coordinateScaleTransfer :
    HasSum coordinateScaleTransfer
      nativeScaleDecayingTransfer :=
  summable_coordinateScaleTransfer.hasSum

/-- The infinite native scale-decaying transfer is compact. -/
theorem isCompactOperator_nativeScaleDecayingTransfer :
    IsCompactOperator nativeScaleDecayingTransfer := by
  change
    nativeScaleDecayingTransfer ∈
      compactOperator
        (RingHom.id ℝ)
        NativeMarkedScalePhaseCarrier
        NativeMarkedScalePhaseCarrier
  exact
    tsum_mem
      isClosed_setOfPred_isCompactOperator
      isCompactOperator_coordinateScaleTransfer

/-- Identity plus the compact scale-decaying native Hat transfer. -/
def nativeIdentityPlusScaleDecayingTransfer :
    NativeMarkedScalePhaseCarrier →L[ℝ]
      NativeMarkedScalePhaseCarrier :=
  ContinuousLinearMap.id ℝ
      NativeMarkedScalePhaseCarrier +
    nativeScaleDecayingTransfer

/-- Its residual from the identity is exactly the compact native transfer. -/
theorem nativeIdentityPlusScaleDecayingTransfer_sub_id :
    nativeIdentityPlusScaleDecayingTransfer -
        ContinuousLinearMap.id ℝ
          NativeMarkedScalePhaseCarrier =
      nativeScaleDecayingTransfer := by
  simp [nativeIdentityPlusScaleDecayingTransfer]

/-! ## Native finite determinant products -/

/--
Exact determinant of the identity plus the local reflected phase deviation.

The associated real two-by-two block is `I + weight · J`, so its determinant
is `1 + weight²`.
-/
def localScaleDeterminant
    (scale : ℤ) :
    ℝ :=
  1 + selfDualScaleWeight scale ^ 2

/-- Local determinant factors are strictly positive. -/
theorem localScaleDeterminant_pos
    (scale : ℤ) :
    0 < localScaleDeterminant scale := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)

/--
The scalar factor is the exact determinant of the native real two-channel
block `I + weight · J`, expressed as phase multiplication by
`1 + weight · ι`.
-/
theorem det_identityPlusDecayingScalePhaseBlock
    (scale : ℤ) :
    Matrix.det
        (phaseTransferBlockMatrix
          (1 + decayingScalePhase scale)) =
      localScaleDeterminant scale := by
  rw [det_phaseTransferBlockMatrix]
  simp [decayingScalePhase, localScaleDeterminant]

/-- Squared native weights remain summable. -/
theorem summable_selfDualScaleWeight_sq :
    Summable
      (fun scale : ℤ =>
        selfDualScaleWeight scale ^ 2) := by
  exact
    summable_selfDualScaleWeight.of_nonneg_of_le
      (fun scale => sq_nonneg
        (selfDualScaleWeight scale))
      (fun scale => by
        have hle :
            selfDualScaleWeight scale ≤ 1 := by
          exact pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
          [selfDualScaleWeight_nonneg scale])

/-- The finite local determinant products converge over the finite-subset net. -/
theorem multipliable_localScaleDeterminant :
    Multipliable localScaleDeterminant := by
  change
    Multipliable
      (fun scale : ℤ =>
        1 + selfDualScaleWeight scale ^ 2)
  exact
    Real.multipliable_one_add_of_summable
      summable_selfDualScaleWeight_sq

/-- The convergent native local determinant product is nonzero. -/
theorem tprod_localScaleDeterminant_ne_zero :
    (∏' scale : ℤ,
      localScaleDeterminant scale) ≠ 0 := by
  have hnorm :
      Summable
        (fun scale : ℤ =>
          ‖selfDualScaleWeight scale ^ 2‖) := by
    exact summable_selfDualScaleWeight_sq.norm
  simpa [localScaleDeterminant] using
    (tprod_one_add_ne_zero_of_summable
      (f := fun scale : ℤ =>
        selfDualScaleWeight scale ^ 2)
      (fun scale => by
        positivity)
      hnorm)

/--
The finite local determinant products have the nonzero infinite product as
their exact `HasProd` limit.
-/
theorem hasProd_localScaleDeterminant :
    HasProd localScaleDeterminant
      (∏' scale : ℤ,
        localScaleDeterminant scale) :=
  multipliable_localScaleDeterminant.hasProd

end

end NativeScaleDecayingTransferLimit
end AnalyticEEP
end HatHull
end EEPRH
