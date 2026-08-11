import EEPRH.AnalyticEEP.NativeSpectralHatCoupling
import EEPRH.AnalyticEEP.NativeSelfDualThetaKernel
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Native spectral determinant boundary

The completed Euler--Hat operator constructed in
`NativeSpectralHatCoupling` is constant across the infinite Hat hierarchy.
This file proves the exact compactness obstruction that follows from that
fact.

For a native phase value `z = a + bι`, subtracting the real scalar part gives

`M_z - a I = b J`,

where `J` is the two-channel quarter-turn.  If `b ≠ 0`, this residual is a
bounded linear automorphism of an infinite-dimensional Hat Hilbert carrier.
It is therefore not compact.  In particular, the usual Fredholm determinant
cannot be obtained from this constant two-channel residual.

The proof is entirely native:

* the infinite dimension is witnessed by the marked legal Hat scale orbit;
* the quarter-turn inverse is written explicitly;
* compactness would make the identity compact, contradicting that infinite
  linearly independent family.

No Gamma, zeta, Xi, analytic continuation, determinant, or RH theorem is
imported.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeSpectralDeterminantBoundary

open scoped BigOperators Topology RealInnerProductSpace
open NativeSpectralEulerHalfPlane
open NativeSpectralEulerOperator
open NativeSpectralHatCoupling

noncomputable section

/-! ## An infinite native Hat family in the two-channel carrier -/

/-- The fixed Hat coefficient used by the marked-scale basis is nonzero. -/
theorem selfDualKernelCoefficient_ne_zero :
    selfDualKernelCoefficient ≠ 0 := by
  intro hzero
  have hcoeff :=
    congrArg
      (fun state : Hat.RealEnergySector =>
        state.coeff.re)
      hzero
  norm_num [selfDualKernelCoefficient] at hcoeff

/-- Forget square summability while retaining the underlying Hat function. -/
def twoSidedScaleHilbertToPiLinear :
    TwoSidedScaleHilbert →ₗ[ℝ]
      (TwoSidedHierarchy →
        Hat.RealEnergySector) where
  toFun state := state
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The legal marked-scale singleton family is linearly independent. -/
theorem markedScaleBasis_linearIndependent :
    LinearIndependent ℝ markedScaleBasis := by
  classical
  have hpi :
      LinearIndependent ℝ
        (fun hierarchy : TwoSidedHierarchy =>
          Pi.single hierarchy
            selfDualKernelCoefficient) :=
    Pi.linearIndependent_single_of_ne_zero
      (fun _ => selfDualKernelCoefficient_ne_zero)
  have hmarkedPi :=
    hpi.comp markedScaleHierarchy
      markedScaleHierarchy_injective
  apply LinearIndependent.of_comp
    twoSidedScaleHilbertToPiLinear
  have heq :
      (twoSidedScaleHilbertToPiLinear ∘
        markedScaleBasis) =
      (fun center : ℤ =>
        Pi.single
          (markedScaleHierarchy center)
          selfDualKernelCoefficient) := by
    funext center
    rfl
  rw [heq]
  exact hmarkedPi

/-- Embed one Hat scale sector as the first spectral channel. -/
def spectralHatRealEmbedding :
    TwoSidedScaleHilbert →ₗ[ℝ]
      SpectralHatHilbert where
  toFun state := spectralHatMk state 0
  map_add' left right := by
    apply spectralHat_ext <;> simp
  map_smul' scalar state := by
    apply spectralHat_ext <;> simp

/-- The first-channel embedding is injective. -/
theorem spectralHatRealEmbedding_injective :
    Function.Injective spectralHatRealEmbedding := by
  intro left right heq
  have :=
    congrArg spectralHatRe heq
  simpa [spectralHatRealEmbedding] using this

/-- Marked Hat scales embedded in the first spectral channel. -/
def spectralMarkedScaleBasis
    (center : ℤ) :
    SpectralHatHilbert :=
  spectralHatRealEmbedding
    (markedScaleBasis center)

/-- The two-channel marked Hat scale family remains linearly independent. -/
theorem spectralMarkedScaleBasis_linearIndependent :
    LinearIndependent ℝ spectralMarkedScaleBasis := by
  have hmap :=
    markedScaleBasis_linearIndependent.map'
      spectralHatRealEmbedding
      (LinearMap.ker_eq_bot.mpr
        spectralHatRealEmbedding_injective)
  change
    LinearIndependent ℝ
      (fun center : ℤ =>
        spectralHatRealEmbedding
          (markedScaleBasis center))
  exact hmap

/--
The native two-channel Hat Hilbert carrier is not finite dimensional.

This is not inferred abstractly from an `ℓ²` type: it is witnessed by the
explicit infinite family of legal marked Hat hierarchy states.
-/
theorem spectralHatHilbert_not_finiteDimensional :
    ¬ FiniteDimensional ℝ SpectralHatHilbert := by
  intro hfinite
  letI : FiniteDimensional ℝ SpectralHatHilbert :=
    hfinite
  exact
    (Module.Finite.not_linearIndependent_of_infinite
      spectralMarkedScaleBasis)
      spectralMarkedScaleBasis_linearIndependent

/-! ## Quarter-turn operator and scalar residual -/

/-- The native two-channel quarter-turn as a real-linear map. -/
def spectralHatQuarterTurnLinear :
    SpectralHatHilbert →ₗ[ℝ]
      SpectralHatHilbert where
  toFun := spectralHatQuarterTurn
  map_add' left right := by
    apply spectralHat_ext <;>
      simp [spectralHatQuarterTurn]
    module
  map_smul' scalar state := by
    apply spectralHat_ext <;>
      simp [spectralHatQuarterTurn]

/-- Bounded quarter-turn on the infinite Hat carrier. -/
def spectralHatQuarterTurnOperator :
    SpectralHatHilbert →L[ℝ]
      SpectralHatHilbert :=
  spectralHatQuarterTurnLinear.mkContinuous 1
    (fun state => by
      change ‖spectralHatQuarterTurn state‖ ≤
        1 * ‖state‖
      rw [norm_spectralHatQuarterTurn]
      simp)

@[simp]
theorem spectralHatQuarterTurnOperator_apply
    (state : SpectralHatHilbert) :
    spectralHatQuarterTurnOperator state =
      spectralHatQuarterTurn state :=
  rfl

@[simp]
theorem spectralHatRe_neg
    (state : SpectralHatHilbert) :
    spectralHatRe (-state) =
      -spectralHatRe state := by
  simp [spectralHatRe]

@[simp]
theorem spectralHatIm_neg
    (state : SpectralHatHilbert) :
    spectralHatIm (-state) =
      -spectralHatIm state := by
  simp [spectralHatIm]

/-- Applying the native quarter-turn twice gives minus the original state. -/
theorem spectralHatQuarterTurn_sq
    (state : SpectralHatHilbert) :
    spectralHatQuarterTurn
        (spectralHatQuarterTurn state) =
      -state := by
  apply spectralHat_ext <;>
    simp [spectralHatQuarterTurn]

/--
Remove the real scalar identity part from constant two-channel phase
multiplication.
-/
def spectralHatScalarResidual
    (value : PhaseScalar) :
    SpectralHatHilbert →L[ℝ]
      SpectralHatHilbert :=
  spectralHatMultiplicationOperator value -
    phaseRe value •
      ContinuousLinearMap.id ℝ SpectralHatHilbert

@[simp]
theorem spectralHatScalarResidual_apply
    (value : PhaseScalar)
    (state : SpectralHatHilbert) :
    spectralHatScalarResidual value state =
      phaseIm value •
        spectralHatQuarterTurn state := by
  rw [spectralHatScalarResidual]
  change
    spectralHatAction value state -
        phaseRe value • state =
      phaseIm value •
        spectralHatQuarterTurn state
  rw [spectralHatAction_decompose]
  module

/-- Explicit inverse of the residual whenever its phase coordinate is nonzero. -/
def spectralHatScalarResidualInverse
    (value : PhaseScalar) :
    SpectralHatHilbert →L[ℝ]
      SpectralHatHilbert :=
  (-((phaseIm value)⁻¹)) •
    spectralHatQuarterTurnOperator

/-- The explicit inverse is a right inverse when the phase is nonzero. -/
theorem spectralHatScalarResidual_comp_inverse
    (value : PhaseScalar)
    (hphase : phaseIm value ≠ 0) :
    (spectralHatScalarResidual value).comp
        (spectralHatScalarResidualInverse value) =
      ContinuousLinearMap.id ℝ SpectralHatHilbert := by
  apply ContinuousLinearMap.ext
  intro state
  simp only [ContinuousLinearMap.comp_apply,
    spectralHatScalarResidual_apply,
    spectralHatScalarResidualInverse,
    smul_apply,
    spectralHatQuarterTurnOperator_apply,
    map_smul]
  rw [spectralHatQuarterTurn_sq]
  apply spectralHat_ext <;>
    simp
  <;> rw [smul_smul,
    inv_mul_cancel₀ hphase, one_smul]

/-- The explicit inverse is also a left inverse. -/
theorem spectralHatScalarResidualInverse_comp
    (value : PhaseScalar)
    (hphase : phaseIm value ≠ 0) :
    (spectralHatScalarResidualInverse value).comp
        (spectralHatScalarResidual value) =
      ContinuousLinearMap.id ℝ SpectralHatHilbert := by
  apply ContinuousLinearMap.ext
  intro state
  simp only [ContinuousLinearMap.comp_apply,
    spectralHatScalarResidual_apply,
    spectralHatScalarResidualInverse,
    smul_apply,
    spectralHatQuarterTurnOperator_apply,
    map_smul]
  rw [spectralHatQuarterTurn_sq]
  apply spectralHat_ext <;>
    simp
  <;> rw [smul_smul,
    mul_inv_cancel₀ hphase, one_smul]

/-! ## Exact compactness obstruction -/

/--
After subtracting its scalar real part, any genuinely two-channel constant
phase multiplication is noncompact on the infinite Hat scale carrier.
-/
theorem not_isCompactOperator_spectralHatScalarResidual
    (value : PhaseScalar)
    (hphase : phaseIm value ≠ 0) :
    ¬ IsCompactOperator
        (spectralHatScalarResidual value) := by
  intro hcompact
  have hcomposition :
      IsCompactOperator
        (spectralHatScalarResidualInverse value ∘
          spectralHatScalarResidual value) :=
    hcompact.clm_comp
      (spectralHatScalarResidualInverse value)
  have hid :
      IsCompactOperator
        (id : SpectralHatHilbert →
          SpectralHatHilbert) := by
    have heq :=
      spectralHatScalarResidualInverse_comp
        value hphase
    have hfun :
        (spectralHatScalarResidualInverse value ∘
          spectralHatScalarResidual value) =
        (id : SpectralHatHilbert →
          SpectralHatHilbert) := by
      funext state
      exact DFunLike.congr_fun heq state
    rw [hfun] at hcomposition
    exact hcomposition
  exact
    spectralHatHilbert_not_finiteDimensional
      (FiniteDimensional.of_isCompactOperator_id hid)

/-!
## Determinant boundary

The constant two-channel spectral Euler action has an infinite-multiplicity
residual whenever its native phase coordinate is nonzero.  The theorem above
rules out compactness of that residual exactly.  Consequently it cannot be
the compact or trace-class perturbation of a scalar identity required by the
usual Fredholm determinant construction.

This does not rule out a future scale-dependent Euler transfer operator.  It
proves that such an operator must add genuine decay or scale variation; the
present constant coefficient cannot acquire a Fredholm determinant merely by
being placed on the infinite Hat hierarchy carrier.
-/

end

end NativeSpectralDeterminantBoundary
end AnalyticEEP
end HatHull
end EEPRH
