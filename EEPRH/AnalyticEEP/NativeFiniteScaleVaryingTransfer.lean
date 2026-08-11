import EEPRH.AnalyticEEP.NativeSpectralHatCoupling
import EEPRH.AnalyticEEP.NativeSelfDualThetaKernel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Native finite scale-varying spectral transfer

The constant two-channel Euler--Hat action has an exact compactness
obstruction on the infinite hierarchy carrier.  This module constructs the
next positive object without claiming an infinite determinant: a genuinely
scale-varying transfer operator on finitely many marked legal Hat scales.

At each marked scale `i`, a native phase scalar `zᵢ` acts by the real matrix

`[[re zᵢ, -im zᵢ], [im zᵢ, re zᵢ]]`.

The total finite transfer is their Hilbert direct sum.  We prove:

* each finite coordinate is tied to a distinct legal marked Hat hierarchy;
* distinct native parameters give genuinely distinct local transfer blocks;
* the Hilbert adjoint is obtained by native phase reflection at every scale;
* the same reflection is preserved by the faithful embedding into the
  four-coordinate EEP parameter plane; and
* the exact finite block determinant is the product of the native squared
  phase moduli.

This is deliberately a finite model.  It defines no infinite determinant,
Gamma, zeta, Xi, analytic continuation, critical-line theorem, or RH result.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeFiniteScaleVaryingTransfer

open scoped BigOperators Topology RealInnerProductSpace Matrix
open NativeSpectralEulerHalfPlane
open NativeSpectralEulerOperator
open NativeSpectralParameterPlane

noncomputable section

/-! ## Finite marked Hat scale carrier -/

/-- The legal marked hierarchy assigned to one finite scale coordinate. -/
def finiteMarkedScaleHierarchy
    {scaleCount : ℕ}
    (scale : Fin scaleCount) :
    TwoSidedHierarchy :=
  markedScaleHierarchy scale.1

/-- Distinct finite coordinates label distinct legal marked Hat scales. -/
theorem finiteMarkedScaleHierarchy_injective
    {scaleCount : ℕ} :
    Function.Injective
      (finiteMarkedScaleHierarchy :
        Fin scaleCount → TwoSidedHierarchy) := by
  intro left right heq
  apply Fin.ext
  exact_mod_cast
    markedScaleHierarchy_injective heq

/--
Finite Hilbert direct sum of native two-real-coordinate phase cells, one for
each distinct marked legal Hat scale.
-/
abbrev FiniteMarkedScaleCarrier
    (scaleCount : ℕ) :=
  PiLp 2
    (fun _ : Fin scaleCount => PhaseHilbert)

/-- Coordinate constructor for the finite marked-scale carrier. -/
def finiteScaleMk
    {scaleCount : ℕ}
    (state : Fin scaleCount → PhaseHilbert) :
    FiniteMarkedScaleCarrier scaleCount :=
  WithLp.toLp 2 state

/-- Read one marked scale coordinate. -/
def finiteScaleAt
    {scaleCount : ℕ}
    (state : FiniteMarkedScaleCarrier scaleCount)
    (scale : Fin scaleCount) :
    PhaseHilbert :=
  WithLp.ofLp state scale

@[simp]
theorem finiteScaleAt_mk
    {scaleCount : ℕ}
    (state : Fin scaleCount → PhaseHilbert)
    (scale : Fin scaleCount) :
    finiteScaleAt (finiteScaleMk state) scale =
      state scale :=
  rfl

/-- Extensionality through all finite marked Hat scales. -/
theorem finiteScale_ext
    {scaleCount : ℕ}
    {left right : FiniteMarkedScaleCarrier scaleCount}
    (hscale :
      ∀ scale,
        finiteScaleAt left scale =
          finiteScaleAt right scale) :
    left = right := by
  apply PiLp.ext
  intro scale
  exact hscale scale

/-! ## Scale-varying native transfer -/

/-- A finite profile of native phase values, one value per marked Hat scale. -/
abbrev FinitePhaseProfile
    (scaleCount : ℕ) :=
  Fin scaleCount → PhaseScalar

/-- The same profile faithfully embedded in the four-coordinate EEP plane. -/
def finiteEEPProfile
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount)
    (scale : Fin scaleCount) :
    ParameterPlane :=
  phaseToEEP (profile scale)

/-- Coordinatewise native phase reflection. -/
def reflectFiniteProfile
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount) :
    FinitePhaseProfile scaleCount :=
  fun scale =>
    phaseConjScalar (profile scale)

/-- Reflection commutes with the faithful EEP-plane embedding. -/
theorem finiteEEPProfile_reflect
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount)
    (scale : Fin scaleCount) :
    finiteEEPProfile
        (reflectFiniteProfile profile) scale =
      phaseConj
        (finiteEEPProfile profile scale) := by
  exact phaseToEEP_conj
    (profile scale)

/-- Coordinatewise action of a scale-varying native phase profile. -/
def finiteScaleTransferAction
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount)
    (state : FiniteMarkedScaleCarrier scaleCount) :
    FiniteMarkedScaleCarrier scaleCount :=
  finiteScaleMk
    (fun scale =>
      phaseMultiplicationOperator
        (profile scale)
        (finiteScaleAt state scale))

@[simp]
theorem finiteScaleAt_transferAction
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount)
    (state : FiniteMarkedScaleCarrier scaleCount)
    (scale : Fin scaleCount) :
    finiteScaleAt
        (finiteScaleTransferAction profile state)
        scale =
      phaseMultiplicationOperator
        (profile scale)
        (finiteScaleAt state scale) :=
  rfl

/-- The finite scale-varying transfer as a real-linear map. -/
def finiteScaleTransferLinear
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount) :
    FiniteMarkedScaleCarrier scaleCount →ₗ[ℝ]
      FiniteMarkedScaleCarrier scaleCount where
  toFun := finiteScaleTransferAction profile
  map_add' left right := by
    apply PiLp.ext
    intro scale
    change
      phaseMultiplicationOperator
          (profile scale)
          (finiteScaleAt left scale +
            finiteScaleAt right scale) =
        phaseMultiplicationOperator
            (profile scale)
            (finiteScaleAt left scale) +
          phaseMultiplicationOperator
            (profile scale)
            (finiteScaleAt right scale)
    exact map_add
      (phaseMultiplicationOperator
        (profile scale))
      _ _
  map_smul' scalar state := by
    apply PiLp.ext
    intro scale
    change
      phaseMultiplicationOperator
          (profile scale)
          (scalar • finiteScaleAt state scale) =
        scalar •
          phaseMultiplicationOperator
            (profile scale)
            (finiteScaleAt state scale)
    exact map_smul
      (phaseMultiplicationOperator
        (profile scale))
      scalar _

/--
The genuine bounded finite scale-varying transfer operator.

Continuity follows from finite dimensionality of the marked-scale carrier.
-/
def finiteScaleTransferOperator
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount) :
    FiniteMarkedScaleCarrier scaleCount →L[ℝ]
      FiniteMarkedScaleCarrier scaleCount :=
  (finiteScaleTransferLinear profile).toContinuousLinearMap

@[simp]
theorem finiteScaleTransferOperator_apply
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount)
    (state : FiniteMarkedScaleCarrier scaleCount) :
    finiteScaleTransferOperator profile state =
      finiteScaleTransferAction profile state :=
  rfl

@[simp]
theorem finiteScaleAt_transferOperator
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount)
    (state : FiniteMarkedScaleCarrier scaleCount)
    (scale : Fin scaleCount) :
    finiteScaleAt
        (finiteScaleTransferOperator profile state)
        scale =
      phaseMultiplicationOperator
        (profile scale)
        (finiteScaleAt state scale) :=
  rfl

/-! ## Genuine variation across marked scales -/

/-- Native phase multiplication is a faithful operator representation. -/
theorem phaseMultiplicationOperator_injective :
    Function.Injective
      phaseMultiplicationOperator := by
  intro left right heq
  have happ :=
    congrArg
      (fun operator =>
        operator (phaseScalarState 1))
      heq
  rw [phaseMultiplicationOperator_scalarState,
    phaseMultiplicationOperator_scalarState,
    mul_one, mul_one] at happ
  have hcoordinates :=
    congrArg phaseScalarOfState happ
  simpa using hcoordinates

/--
Different profile values at two marked scales give different local transfer
blocks.  Thus scale variation is operator-theoretic, not merely a difference
in labels.
-/
theorem local_transfer_blocks_ne
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount)
    {left right : Fin scaleCount}
    (hparameter :
      profile left ≠ profile right) :
    phaseMultiplicationOperator
        (profile left) ≠
      phaseMultiplicationOperator
        (profile right) := by
  exact fun heq =>
    hparameter
      (phaseMultiplicationOperator_injective heq)

/--
The corresponding EEP-plane values are also different because the transport
from native phase scalars is faithful.
-/
theorem local_EEP_parameters_ne
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount)
    {left right : Fin scaleCount}
    (hparameter :
      profile left ≠ profile right) :
    finiteEEPProfile profile left ≠
      finiteEEPProfile profile right := by
  exact fun heq =>
    hparameter (phaseToEEP_injective heq)

/-! ## Exact adjoint and reflection covariance -/

/-- Coordinatewise adjoint pairing for the finite scale transfer. -/
theorem inner_finiteScaleTransfer_reflect
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount)
    (left right :
      FiniteMarkedScaleCarrier scaleCount) :
    inner ℝ
        (finiteScaleTransferOperator
          (reflectFiniteProfile profile) left)
        right =
      inner ℝ left
        (finiteScaleTransferOperator
          profile right) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro scale _
  exact
    inner_phaseMultiplication_conj
      (profile scale)
      (finiteScaleAt left scale)
      (finiteScaleAt right scale)

/-- Hilbert adjunction is exactly coordinatewise native phase reflection. -/
theorem finiteScaleTransferOperator_adjoint
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount) :
    (finiteScaleTransferOperator profile).adjoint =
      finiteScaleTransferOperator
        (reflectFiniteProfile profile) := by
  symm
  exact
    (ContinuousLinearMap.eq_adjoint_iff
      (finiteScaleTransferOperator
        (reflectFiniteProfile profile))
      (finiteScaleTransferOperator profile)).mpr
      (inner_finiteScaleTransfer_reflect profile)

/-- Reflecting twice recovers the original finite phase profile. -/
@[simp]
theorem reflectFiniteProfile_involutive
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount) :
    reflectFiniteProfile
        (reflectFiniteProfile profile) =
      profile := by
  funext scale
  exact
    phaseConjScalar_phaseConjScalar
      (profile scale)

/-! ## Exact finite block determinant -/

/-- Real `2 × 2` matrix of one native phase multiplication block. -/
def phaseTransferBlockMatrix
    (value : PhaseScalar) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![
    phaseRe value, -phaseIm value;
    phaseIm value, phaseRe value
  ]

/-- Determinant of one native phase block is its squared Euclidean modulus. -/
theorem det_phaseTransferBlockMatrix
    (value : PhaseScalar) :
    Matrix.det
        (phaseTransferBlockMatrix value) =
      phaseRe value ^ 2 +
        phaseIm value ^ 2 := by
  rw [phaseTransferBlockMatrix,
    Matrix.det_fin_two_of]
  ring

/--
Finite determinant of the block-diagonal marked-scale transfer.

Because the total operator is the direct sum of its `2 × 2` local blocks,
this is the exact determinant obtained by multiplying their determinants.
-/
def finiteScaleBlockDeterminant
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount) :
    ℝ :=
  ∏ scale : Fin scaleCount,
    Matrix.det
      (phaseTransferBlockMatrix
        (profile scale))

/-- Exact finite determinant/product identity. -/
theorem finiteScaleBlockDeterminant_eq_product
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount) :
    finiteScaleBlockDeterminant profile =
      ∏ scale : Fin scaleCount,
        (phaseRe (profile scale) ^ 2 +
          phaseIm (profile scale) ^ 2) := by
  apply Finset.prod_congr rfl
  intro scale _
  exact
    det_phaseTransferBlockMatrix
      (profile scale)

/--
The determinant factors are exactly the real coordinates of the native
EEP-plane phase norms.
-/
theorem phaseNorm_finiteEEPProfile
    {scaleCount : ℕ}
    (profile : FinitePhaseProfile scaleCount)
    (scale : Fin scaleCount) :
    phaseNorm
        (finiteEEPProfile profile scale) =
      Hat.mk
        (phaseRe (profile scale) ^ 2 +
          phaseIm (profile scale) ^ 2)
        0 := by
  simp [finiteEEPProfile, phaseToEEP,
    pow_two]

/-!
## Exact boundary

This module supplies a genuinely scale-dependent finite transfer with native
EEP reflection and a finite determinant.  It does not take a limit in the
number of scales.  In particular, no trace-class estimate, infinite Fredholm
determinant, analytic continuation, functional equation, Xi identification,
critical-line theorem, or RH result follows from these finite identities.
-/

end

end NativeFiniteScaleVaryingTransfer
end AnalyticEEP
end HatHull
end EEPRH
