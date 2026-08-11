import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgePositiveProfileGreenIdentification

/-!
# The chiral Hodge correction of the fused theta/Xi Green port

The previously compiled cross-role source injection uses the same sign in
the two chiral CAP channels.  Its Green form therefore measures the symmetric
sum of the lower and upper theta modes.  The exterior Xi seam is instead
their antisymmetric difference.

This file implements the orientation-sensitive correction before Hat
synthesis.  The common theta source is sent to opposite signs in the two
chiral channels.  The positive CAP metric then pairs it with exactly the
lower-minus-upper seam.  Consequently the corrected finite Green integrand
vanishes at every native Xi zero, without a zero-location, admission,
critical-line, or RH premise.

The theorem is an exterior-boundary identification.  It does not yet identify
the symmetric source contribution with hierarchy storage or telescope the
finite Green ledger.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeChiralXiGreenIdentification

open MeasureTheory Set
open NativeBilateralThetaCAPSeam
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeFullThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgePositiveProfileGreenIdentification
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeChiralCAPFiberHilbertLift
open NativeContinuousThetaBilateralSourcePort
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCrossRoleBoundaryPort
open NativeContinuousThetaOffDiagonalSourcePort
open NativeContinuousThetaSeamCompression
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeContinuousThetaXiZeroSourceCarrier
open NativeCenteredThetaModeDifferential
open NativeDivisionFreeThetaCAPPencil
open NativeEulerCAPAnalyticCompletion
open NativeHedenmalmThetaGaugeCandidate
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeProfileFaithfulHatThetaFiniteIntertwining

noncomputable section

/-! ## The orientation-sensitive source port -/

/-- Read the source coordinate with the physical chiral orientation. -/
def chiralHodgeSourceTrace :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPScalarFiber where
  toFun := fun state => WithLp.toLp 2 ![
    WithLp.ofLp (WithLp.ofLp state 0) 1,
    -WithLp.ofLp (WithLp.ofLp state 1) 1]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro channel
    fin_cases channel <;> simp [add_comm]
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro channel
    fin_cases channel <;> simp

/-- Hodge-star source injection: the two oriented CAP channels receive
opposite source signs, while visible and reservoir roles are both retained. -/
def chiralHodgeSourceInjection :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPCoefficientFiber where
  toFun := fun state => WithLp.toLp 2 ![
    WithLp.toLp 2 ![
      Complex.I * WithLp.ofLp (WithLp.ofLp state 0) 1,
      0,
      Complex.I * WithLp.ofLp (WithLp.ofLp state 0) 1],
    WithLp.toLp 2 ![
      -Complex.I * WithLp.ofLp (WithLp.ofLp state 1) 1,
      0,
      -Complex.I * WithLp.ofLp (WithLp.ofLp state 1) 1]]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro channel
    fin_cases channel <;>
      apply PiLp.ext <;>
      intro role <;>
      fin_cases role <;> simp <;> ring
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro channel
    fin_cases channel <;>
      apply PiLp.ext <;>
      intro role <;>
      fin_cases role <;> simp <;> ring

/-- Green boundary form of the orientation-sensitive source port. -/
def chiralHodgeBoundaryGreenForm
    (left right : ContinuousThetaCAPCoefficientFiber) : ℂ :=
  -Complex.I *
    (capScalarPositivePairing
        (chiralHodgeSourceTrace left) (crossRoleMomentumTrace right) +
      capScalarPositivePairing
        (crossRoleMomentumTrace left) (chiralHodgeSourceTrace right))

/-- The Hodge source injection contributes exactly the chiral Green form to
the positive CAP pairing. -/
theorem chiralHodgeSourceInjection_green_eq_boundaryGreenForm
    (left right : ContinuousThetaCAPCoefficientFiber) :
    inner ℂ
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (chiralHodgeSourceInjection left))
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (eraseThetaSourceCoefficientFiber right)) -
      inner ℂ
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (eraseThetaSourceCoefficientFiber left))
        (capFiberPositiveEmbedding ContinuousThetaRoleFiber
          (chiralHodgeSourceInjection right)) =
      chiralHodgeBoundaryGreenForm left right := by
  simp only [chiralHodgeBoundaryGreenForm, capScalarPositivePairing]
  simp_rw [capFiberPositivePairing_eq]
  simp [chiralHodgeSourceInjection, chiralHodgeSourceTrace,
    crossRoleMomentumTrace, eraseThetaSourceCoefficientFiber,
    eraseThetaSourceRoleFiber, PiLp.inner_apply, Fin.sum_univ_three,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  ring

/-! ## Exact symmetric-versus-antisymmetric audit -/

/-- The former same-sign source port couples to the sum of the two theta
completions.  This is the exact reason it cannot be the Xi exterior seam. -/
theorem symmetricCrossRoleGreen_thetaSource_erasedBilateral
    (alpha : ℂ) (x y : ℝ) :
    crossRoleBoundaryGreenForm
        (thetaKernelSourceCoefficientFiber x)
        (eraseThetaSourceCoefficientFiber
          (bilateralThetaSourceCoefficientState alpha y)) =
      -10 * Complex.I *
        starRingEnd ℂ (centeredThetaKernelComplex x) *
          (centeredThetaMode alpha y + centeredThetaUpperMode alpha y) := by
  have hm :
      crossRoleMomentumTrace (thetaKernelSourceCoefficientFiber x) = 0 := by
    apply PiLp.ext
    intro channel
    fin_cases channel <;>
      simp [crossRoleMomentumTrace, thetaKernelSourceCoefficientFiber,
        thetaKernelSourceRoleFiber]
  rw [crossRoleBoundaryGreenForm, hm]
  simp only [map_zero, capScalarPositivePairing, inner_zero_left, add_zero]
  simp [crossRoleSourceTrace, crossRoleMomentumTrace,
    eraseThetaSourceCoefficientFiber, eraseThetaSourceRoleFiber,
    thetaKernelSourceCoefficientFiber, thetaKernelSourceRoleFiber,
    bilateralThetaSourceCoefficientState, lowerCoupledThetaSourceState,
    upperCoupledThetaSourceState, coupledThetaSourceStateRoleFiber,
    CoupledThetaSourceState.diagonal, capFiberPositiveEmbedding,
    PiLp.inner_apply, Fin.sum_univ_four]
  ring

/-- After the Hodge sign correction the same calculation couples to the
lower-minus-upper seam, with the antisymmetric eigenvalue of the CAP metric. -/
theorem chiralHodgeGreen_thetaSource_erasedBilateral
    (alpha : ℂ) (x y : ℝ) :
    chiralHodgeBoundaryGreenForm
        (thetaKernelSourceCoefficientFiber x)
        (eraseThetaSourceCoefficientFiber
          (bilateralThetaSourceCoefficientState alpha y)) =
      -2 * Complex.I *
        starRingEnd ℂ (centeredThetaKernelComplex x) *
          (centeredThetaMode alpha y - centeredThetaUpperMode alpha y) := by
  have hm :
      crossRoleMomentumTrace (thetaKernelSourceCoefficientFiber x) = 0 := by
    apply PiLp.ext
    intro channel
    fin_cases channel <;>
      simp [crossRoleMomentumTrace, thetaKernelSourceCoefficientFiber,
        thetaKernelSourceRoleFiber]
  rw [chiralHodgeBoundaryGreenForm, hm]
  simp only [map_zero, capScalarPositivePairing, inner_zero_left, add_zero]
  simp [chiralHodgeSourceTrace, crossRoleMomentumTrace,
    eraseThetaSourceCoefficientFiber, eraseThetaSourceRoleFiber,
    thetaKernelSourceCoefficientFiber, thetaKernelSourceRoleFiber,
    bilateralThetaSourceCoefficientState, lowerCoupledThetaSourceState,
    upperCoupledThetaSourceState, coupledThetaSourceStateRoleFiber,
    CoupledThetaSourceState.diagonal, capFiberPositiveEmbedding,
    PiLp.inner_apply, Fin.sum_univ_four]
  ring

/-- Hence the corrected pointwise Green form factors through the full native
theta Mellin seam. -/
theorem chiralHodgeGreen_thetaSource_eq_mellinSeam
    (alpha : ℂ) (x y : ℝ) :
    chiralHodgeBoundaryGreenForm
        (thetaKernelSourceCoefficientFiber x)
        (eraseThetaSourceCoefficientFiber
          (bilateralThetaSourceCoefficientState alpha y)) =
      -2 * Complex.I *
        starRingEnd ℂ (centeredThetaKernelComplex x) *
          (Complex.exp (-Complex.I * alpha * y) *
            centeredThetaMellinTransform alpha) := by
  rw [chiralHodgeGreen_thetaSource_erasedBilateral]
  rw [lowerMode_sub_upperMode
    (centeredThetaMellinIntegrable_all alpha) y]

/-! ## Finite-cutoff zero seam -/

/-- A source-only Hodge trace is Green-orthogonal to every closed energy
coefficient state. -/
theorem chiralHodgeGreen_thetaSource_closedEnergy_eq_zero
    (x : ℝ) (value : ℂ) :
    chiralHodgeBoundaryGreenForm
        (thetaKernelSourceCoefficientFiber x)
        (closedThetaEnergyCoefficientFiber value) = 0 := by
  simp [chiralHodgeBoundaryGreenForm, chiralHodgeSourceTrace,
    crossRoleMomentumTrace, thetaKernelSourceCoefficientFiber,
    thetaKernelSourceRoleFiber, closedThetaEnergyCoefficientFiber,
    closedThetaEnergyRoleFiber, closedCAPSeamEmbedding,
    capScalarPositivePairing, capFiberPositiveEmbedding,
    PiLp.inner_apply, Fin.sum_univ_four]

/-- A vanishing source side has no chiral Hodge Green flux. -/
theorem chiralHodgeBoundaryGreenForm_zero_left
    (right : ContinuousThetaCAPCoefficientFiber) :
    chiralHodgeBoundaryGreenForm 0 right = 0 := by
  have hs : chiralHodgeSourceTrace
      (0 : ContinuousThetaCAPCoefficientFiber) = 0 := map_zero _
  have hm : crossRoleMomentumTrace
      (0 : ContinuousThetaCAPCoefficientFiber) = 0 := map_zero _
  rw [chiralHodgeBoundaryGreenForm, hs, hm]
  simp [capScalarPositivePairing]

/-- At a native Xi zero the corrected finite scale-defect integrand vanishes
pointwise, including both cutoff collars. -/
theorem chiralHodgeGreen_fusedThetaScaleDefect_eq_zero_of_nativeXi
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) (x : ℝ)
    (hzero : centeredXiEEP (cutoffCenteredParameter cutoff.toThetaCutoff) = 0) :
    chiralHodgeBoundaryGreenForm
        (thetaKernelSourceCutoffFunction cutoff.radius x)
        (fusedThetaScaleDefectFunction cutoff a scalar x) = 0 := by
  by_cases hx : x ∈ Icc (-cutoff.radius) cutoff.radius
  · by_cases hshift : x - a ∈ Icc (-cutoff.radius) cutoff.radius
    · rw [show thetaKernelSourceCutoffFunction cutoff.radius x =
          thetaKernelSourceCoefficientFiber x by
          simp [thetaKernelSourceCutoffFunction, hx]]
      rw [show fusedThetaScaleDefectFunction cutoff a scalar x =
          closedThetaEnergyCoefficientFiber
              (centeredThetaMode
                (cutoffCenteredParameter cutoff.toThetaCutoff) (x - a)) -
            scalar • closedThetaEnergyCoefficientFiber
              (centeredThetaMode
                (cutoffCenteredParameter cutoff.toThetaCutoff) x) by
          simp [fusedThetaScaleDefectFunction, finiteThetaEnergyFunction,
            hx, hshift,
            erase_bilateralThetaSourceCoefficientState_of_centeredXi,
            hzero]]
      simp [chiralHodgeBoundaryGreenForm, capScalarPositivePairing,
        chiralHodgeSourceTrace, crossRoleMomentumTrace,
        thetaKernelSourceCoefficientFiber, thetaKernelSourceRoleFiber,
        closedThetaEnergyCoefficientFiber, closedThetaEnergyRoleFiber,
        closedCAPSeamEmbedding, capFiberPositiveEmbedding,
        PiLp.inner_apply, Fin.sum_univ_four]
    · rw [show thetaKernelSourceCutoffFunction cutoff.radius x =
          thetaKernelSourceCoefficientFiber x by
          simp [thetaKernelSourceCutoffFunction, hx]]
      rw [show fusedThetaScaleDefectFunction cutoff a scalar x =
          -(scalar • closedThetaEnergyCoefficientFiber
              (centeredThetaMode
                (cutoffCenteredParameter cutoff.toThetaCutoff) x)) by
          simp [fusedThetaScaleDefectFunction, finiteThetaEnergyFunction,
            hx, hshift,
            erase_bilateralThetaSourceCoefficientState_of_centeredXi,
            hzero]]
      simp [chiralHodgeBoundaryGreenForm, capScalarPositivePairing,
        chiralHodgeSourceTrace, crossRoleMomentumTrace,
        thetaKernelSourceCoefficientFiber, thetaKernelSourceRoleFiber,
        closedThetaEnergyCoefficientFiber, closedThetaEnergyRoleFiber,
        closedCAPSeamEmbedding, capFiberPositiveEmbedding,
        PiLp.inner_apply, Fin.sum_univ_four]
  · rw [show thetaKernelSourceCutoffFunction cutoff.radius x = 0 by
        simp [thetaKernelSourceCutoffFunction, hx]]
    exact chiralHodgeBoundaryGreenForm_zero_left _

/-- The completed finite exterior Green integral therefore closes at every
native Xi zero. -/
theorem integral_chiralHodgeGreen_fusedThetaScaleDefect_eq_zero_of_nativeXi
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ)
    (hzero : centeredXiEEP (cutoffCenteredParameter cutoff.toThetaCutoff) = 0) :
    ∫ x : ℝ,
      (chiralHodgeBoundaryGreenForm
        (thetaKernelSourceCutoffFunction cutoff.radius x)
        (fusedThetaScaleDefectFunction cutoff a scalar x)).re = 0 := by
  simp_rw [chiralHodgeGreen_fusedThetaScaleDefect_eq_zero_of_nativeXi
    cutoff a scalar _ hzero]
  simp

end

end NativeCanonicalEulerFusedHodgeChiralXiGreenIdentification
end AnalyticEEP
end HatHull
end EEPRH
