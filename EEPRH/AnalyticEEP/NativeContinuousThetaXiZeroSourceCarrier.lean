import EEPRH.AnalyticEEP.NativeContinuousThetaXiZeroCanonicalCarrier
import EEPRH.AnalyticEEP.NativeContinuousThetaPositivePortBoundaryMaps

/-!
# Source-retaining representative of the canonical Xi-zero carrier

The canonical positive `L²` state deliberately retains only the energy
coordinates `(visible, reservoir)`.  The primitive theta transport, however,
is affine and has a nonzero source coordinate.  This file connects those two
objects without pretending that the source is part of the raw CAP operator.

It proves that the full pointwise source profile

`(u, K, u)_lower x (u, K, u)_upper`

lies in the fixed source-return seam at every centered Xi zero, and that
erasing only its source coordinate gives exactly the coefficient profile of
the previously constructed canonical positive `L²` state.  Thus the energy
state and its affine source witness are no longer merely described in prose;
they are tied by an exact formal projection.

This is still prior to the global source-extended Green relation.  No graph
admission, spectral reality, critical-line statement, or RH statement is
used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaXiZeroSourceCarrier

open MeasureTheory
open NativeBilateralThetaCAPSeam
open NativeContinuousThetaBilateralSourcePort
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaOffDiagonalSourcePort
open NativeContinuousThetaPositivePortBoundaryMaps
open NativeContinuousThetaSeamCompression
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeContinuousThetaXiZeroL2Mode
open NativeHedenmalmThetaGaugeCandidate

noncomputable section

/-- Forget the affine source coordinate while retaining the visible and
reservoir energy coordinates. -/
def eraseThetaSourceRoleFiber :
    ContinuousThetaRoleFiber →ₗ[ℂ] ContinuousThetaRoleFiber where
  toFun := fun state => WithLp.toLp 2 ![
    WithLp.ofLp state 0,
    0,
    WithLp.ofLp state 2]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro role
    fin_cases role <;> simp
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro role
    fin_cases role <;> simp

/-- Apply source erasure independently in both chiral CAP channels. -/
def eraseThetaSourceCoefficientFiber :
    ContinuousThetaCAPCoefficientFiber →ₗ[ℂ]
      ContinuousThetaCAPCoefficientFiber where
  toFun := fun state => WithLp.toLp 2 ![
    eraseThetaSourceRoleFiber (WithLp.ofLp state 0),
    eraseThetaSourceRoleFiber (WithLp.ofLp state 1)]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro channel
    fin_cases channel <;> simp
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro channel
    fin_cases channel <;> simp

/-- At a centered Xi zero, erasing the affine source from the concrete
bilateral source profile gives exactly the canonical energy coefficient
profile. -/
theorem erase_bilateralThetaSourceCoefficientState_of_centeredXi
    (alpha : ℂ) (x : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    eraseThetaSourceCoefficientFiber
        (bilateralThetaSourceCoefficientState alpha x) =
      closedThetaEnergyCoefficientFiber
        (centeredThetaMode alpha x) := by
  have hseam : bilateralThetaSourceReturnSeam 0 alpha x = 0 :=
    bilateralThetaSourceReturnSeam_eq_zero_of_centeredXi
      0 alpha x hzero
  have hglue :
      centeredThetaMode alpha x = centeredThetaUpperMode alpha x :=
    (bilateralThetaSourceReturnSeam_eq_zero_iff 0 alpha x).mp hseam
  apply PiLp.ext
  intro channel
  fin_cases channel <;>
    apply PiLp.ext <;>
    intro role <;>
    fin_cases role <;>
    simp [eraseThetaSourceCoefficientFiber,
      eraseThetaSourceRoleFiber,
      bilateralThetaSourceCoefficientState,
      coupledThetaSourceStateRoleFiber,
      lowerCoupledThetaSourceState,
      upperCoupledThetaSourceState,
      CoupledThetaSourceState.diagonal,
      closedThetaEnergyCoefficientFiber,
      closedThetaEnergyRoleFiber,
      closedCAPSeamEmbedding, hglue]

/-- The full source-retaining profile satisfies the fixed source-return seam
pointwise. -/
theorem bilateralThetaSourceCoefficientState_mem_closedTraceDomain
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    bilateralThetaSourceCoefficientState alpha x ∈
      closedThetaSourceTraceDomain pairDerivative :=
  bilateralThetaSourceState_mem_closedTraceDomain_of_centeredXi
    pairDerivative alpha x hzero

/-- The completed canonical coefficient state is almost everywhere the
source-erasure of the explicit source-retaining theta profile. -/
theorem canonicalCoefficientHilbert_ae_eq_erasedSourceProfile
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    closedThetaEnergyCoefficientHilbert
        (centeredThetaModeLp alpha hzero) =ᵐ[volume]
      fun x => eraseThetaSourceCoefficientFiber
        (bilateralThetaSourceCoefficientState alpha x) := by
  filter_upwards [
      ContinuousLinearMap.coeFn_compLpL
        closedThetaEnergyCoefficientFiberCLM
        (centeredThetaModeLp alpha hzero),
      (memLp_two_centeredThetaMode_of_centeredXi alpha hzero).coeFn_toLp]
      with x hembed hmode
  have hmode' :
      centeredThetaModeLp alpha hzero x = centeredThetaMode alpha x := by
    simpa [centeredThetaModeLp] using hmode
  rw [show closedThetaEnergyCoefficientHilbert
        (centeredThetaModeLp alpha hzero) x =
      closedThetaEnergyCoefficientFiberCLM
        (centeredThetaModeLp alpha hzero x) by
      simpa [closedThetaEnergyCoefficientHilbert] using hembed]
  rw [hmode']
  exact
    (erase_bilateralThetaSourceCoefficientState_of_centeredXi
      alpha x hzero).symm

/-- Bundled source-witness statement for one closed Xi-zero mode. -/
structure CanonicalClosedThetaSourceWitness
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) : Prop where
  traceClosed : ∀ pairDerivative x,
    bilateralThetaSourceCoefficientState alpha x ∈
      closedThetaSourceTraceDomain pairDerivative
  erasesToCanonical :
    closedThetaEnergyCoefficientHilbert
        (centeredThetaModeLp alpha hzero) =ᵐ[volume]
      fun x => eraseThetaSourceCoefficientFiber
        (bilateralThetaSourceCoefficientState alpha x)

/-- Every centered Xi zero has the canonical source witness. -/
theorem canonicalClosedThetaSourceWitness
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    CanonicalClosedThetaSourceWitness alpha hzero where
  traceClosed := fun pairDerivative x =>
    bilateralThetaSourceCoefficientState_mem_closedTraceDomain
      pairDerivative alpha x hzero
  erasesToCanonical :=
    canonicalCoefficientHilbert_ae_eq_erasedSourceProfile alpha hzero

end

end NativeContinuousThetaXiZeroSourceCarrier
end AnalyticEEP
end HatHull
end EEPRH
