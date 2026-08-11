import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
import EEPRH.AnalyticEEP.NativeRiemannReduction

/-!
# Reduction from the corrected Duhamel physical Stokes theorem to RH

The affine theta equation has already produced a same-current decomposition
of the finite role/scale defect into a positive Duhamel interior occurrence
and two exposed endpoint collars.  The endpoint error tends to zero at every
native Xi zero.

This file proves the entire remaining suffix.  If the independently
authenticated physical Fold/return Green boundary is asymptotically the
positive Duhamel bulk plus that endpoint error, then the physical boundary is
nonnegative.  Its existing exact normal form gives forward passivity;
reflection gives the native critical line; and the proved classical
comparison gives Mathlib's `RiemannHypothesis`.

The physical Stokes convergence predicate is deliberately left uninhabited.
No theorem here defines it from the desired sign or inserts a critical-line
or RH premise.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeDuhamelPhysicalStokesReduction

open Filter Topology
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerColouredGreenSelectionBoundary
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeRiemannReduction

noncomputable section

/-! ## Completed positive bulk -/

/-- Positive CAP energy of the completed Duhamel memory on the same fused
Hat occurrence. -/
def canonicalFusedThetaDuhamelPositiveCompletedBulkEnergy
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) : ℝ :=
  2 *
    ‖canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence hzero‖ ^ 2

theorem canonicalFusedThetaDuhamelPositiveCompletedBulkEnergy_nonnegative
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ canonicalFusedThetaDuhamelPositiveCompletedBulkEnergy hzero := by
  unfold canonicalFusedThetaDuhamelPositiveCompletedBulkEnergy
  positivity

theorem canonicalFusedThetaDuhamelPositiveBulkEnergy_tendsto
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ => canonicalFusedThetaDuhamelPositiveBulkEnergy n hzero)
      atTop
      (nhds
        (canonicalFusedThetaDuhamelPositiveCompletedBulkEnergy hzero)) := by
  have hnorm :=
    (canonicalFusedThetaDuhamelPositiveInteriorOccurrence_tendsto hzero).norm
  have hsq := hnorm.pow 2
  simpa [canonicalFusedThetaDuhamelPositiveBulkEnergy,
    canonicalFusedThetaDuhamelPositiveCompletedBulkEnergy] using
      Filter.Tendsto.const_mul 2 hsq

theorem canonicalFusedThetaDuhamelPositiveBulk_add_endpoint_tendsto
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    Tendsto
      (fun n : ℕ =>
        canonicalFusedThetaDuhamelPositiveBulkEnergy n hzero +
          canonicalFusedThetaDuhamelPositiveEndpointError n hzero)
      atTop
      (nhds
        (canonicalFusedThetaDuhamelPositiveCompletedBulkEnergy hzero)) := by
  simpa using
    (canonicalFusedThetaDuhamelPositiveBulkEnergy_tendsto hzero).add
      (canonicalFusedThetaDuhamelPositiveEndpointError_tendsto_zero hzero)

/-! ## The exact remaining physical theorem -/

/-- At every canonical native-Xi zero, the finite physical Fold/return Green
boundary differs from the positive same-current Duhamel bulk and its exposed
endpoint polarization by a term tending to zero.

This is the one load-bearing collared-Hat mixed-trace statement.  It is a
target proposition, not an axiom or a field of the EEP carrier. -/
def HasCanonicalXiZeroDuhamelPhysicalStokesClosure : Prop :=
  ∀ (sigma tau : ℝ), ∀ hzero : nativeXiEEP sigma tau = 0,
    Tendsto
      (fun n : ℕ =>
        canonicalFusedThetaDuhamelPhysicalStokesResidual n hzero)
      atTop (nhds 0)

/-! ## From the physical theorem to forward passivity -/

theorem carrierPhysicalRoleScaleIncidenceGreenPairing_eq_completedBulk
    (hclosure : HasCanonicalXiZeroDuhamelPhysicalStokesClosure)
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    carrierPhysicalRoleScaleIncidenceGreenPairing
        (canonicalCarrier sigma tau) =
      canonicalFusedThetaDuhamelPositiveCompletedBulkEnergy hzero := by
  have hresidual := hclosure sigma tau hzero
  have htotal :=
    canonicalFusedThetaDuhamelPositiveBulk_add_endpoint_tendsto hzero
  have hsum := hresidual.add htotal
  have hconstant : Tendsto
      (fun _ : ℕ =>
        carrierPhysicalRoleScaleIncidenceGreenPairing
          (canonicalCarrier sigma tau))
      atTop
      (nhds
        (carrierPhysicalRoleScaleIncidenceGreenPairing
          (canonicalCarrier sigma tau))) := tendsto_const_nhds
  have hconstantToBulk : Tendsto
      (fun _ : ℕ =>
        carrierPhysicalRoleScaleIncidenceGreenPairing
          (canonicalCarrier sigma tau))
      atTop
      (nhds
        (canonicalFusedThetaDuhamelPositiveCompletedBulkEnergy hzero)) := by
    simpa [canonicalFusedThetaDuhamelPhysicalStokesResidual] using hsum
  exact tendsto_nhds_unique hconstant hconstantToBulk

theorem carrierPhysicalRoleScaleIncidenceGreenPairing_nonnegative_of_duhamelClosure
    (hclosure : HasCanonicalXiZeroDuhamelPhysicalStokesClosure)
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ carrierPhysicalRoleScaleIncidenceGreenPairing
      (canonicalCarrier sigma tau) := by
  rw [carrierPhysicalRoleScaleIncidenceGreenPairing_eq_completedBulk
    hclosure hzero]
  exact canonicalFusedThetaDuhamelPositiveCompletedBulkEnergy_nonnegative hzero

theorem nativeXiZero_sigma_le_half_of_duhamelPhysicalStokesClosure
    (hclosure : HasCanonicalXiZeroDuhamelPhysicalStokesClosure)
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    sigma ≤ (1 / 2 : ℝ) := by
  have hnonnegative :=
    carrierPhysicalRoleScaleIncidenceGreenPairing_nonnegative_of_duhamelClosure
      hclosure hzero
  rw [carrierPhysicalRoleScaleIncidenceGreenPairing_eq_mismatch_of_nativeXiEEP_eq_zero
      (canonicalCarrier sigma tau) hzero,
    correctedBoundaryScaleFluxMismatch_of_nativeXiEEP_eq_zero
      (canonicalCarrier sigma tau) hzero] at hnonnegative
  have hmpos : 0 < hierarchyMultiplier (sigma, tau) :=
    hierarchyMultiplier_pos (sigma, tau)
  have hcollar : carrierCollarMode (canonicalCarrier sigma tau) ≠ 0 :=
    carrierCollarMode_ne_zero_of_nativeXiEEP_eq_zero
      (canonicalCarrier sigma tau) hzero
  have hnorm : 0 < ‖carrierCollarMode (canonicalCarrier sigma tau)‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hcollar)
  have hmle : hierarchyMultiplier (sigma, tau) ≤ 1 := by
    by_contra hnot
    have hmgt : 1 < hierarchyMultiplier (sigma, tau) := lt_of_not_ge hnot
    have hnegative :
        2 * hierarchyMultiplier (sigma, tau) *
            (1 - hierarchyMultiplier (sigma, tau)) *
          ‖carrierCollarMode (canonicalCarrier sigma tau)‖ ^ 2 < 0 := by
      have hleft :
          0 < 2 * hierarchyMultiplier (sigma, tau) *
            ‖carrierCollarMode (canonicalCarrier sigma tau)‖ ^ 2 := by
        positivity
      calc
        _ =
            (2 * hierarchyMultiplier (sigma, tau) *
              ‖carrierCollarMode (canonicalCarrier sigma tau)‖ ^ 2) *
              (1 - hierarchyMultiplier (sigma, tau)) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hleft (sub_neg.mpr hmgt)
    exact (not_lt_of_ge hnonnegative) hnegative
  exact (hierarchyMultiplier_le_one_iff (sigma, tau)).mp hmle

/-! ## Reflection and the exact Mathlib conclusion -/

theorem nativeXiZeroModePassivity_of_duhamelPhysicalStokesClosure
    (hclosure : HasCanonicalXiZeroDuhamelPhysicalStokesClosure) :
    NativeXiZeroModePassivity := by
  intro point hkernel
  rw [hierarchyMultiplier_le_one_iff]
  exact nativeXiZero_sigma_le_half_of_duhamelPhysicalStokesClosure hclosure
    ((nativeXiZeroKernel_eq_zero_iff point).1 hkernel)

theorem nativeXiCriticalLine_of_duhamelPhysicalStokesClosure
    (hclosure : HasCanonicalXiZeroDuhamelPhysicalStokesClosure) :
    NativeXiCriticalLineLaw := by
  exact nativeXiCriticalLine_of_zeroModePassivity
    (nativeXiZeroModePassivity_of_duhamelPhysicalStokesClosure hclosure)

theorem riemannHypothesis_of_duhamelPhysicalStokesClosure
    (hclosure : HasCanonicalXiZeroDuhamelPhysicalStokesClosure) :
    RiemannHypothesis := by
  exact riemannHypothesis_of_nativeXiCriticalLine
    (nativeXiCriticalLine_of_duhamelPhysicalStokesClosure hclosure)

end

end NativeCanonicalEulerFusedHodgeDuhamelPhysicalStokesReduction
end AnalyticEEP
end HatHull
end EEPRH
