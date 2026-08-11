import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeOrientedAsymptoticStokesReduction

/-!
# Exact endpoint normal form of the oriented fused-Hodge residual

This file removes two avoidable ambiguities from the final H4 interface.

* The positive interior term is displayed as the norm square of the actual
  role-labelled occurrence defect on the corrected fused carrier.
* The asymptotic theorem needed by the RH suffix is restricted to canonical
  native-`Xi` zero states.  Away from a zero the chiral exterior port is open,
  so universal residual closure is a stronger statement than the argument
  needs.

No endpoint convergence, passivity, critical-line statement, or RH theorem
is assumed or proved here.  The purpose is to freeze the smallest honest
remaining theorem before constructing its two exposed collar terms.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeOrientedEndpointNormalForm

open Filter Topology

open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeCompletedProfileBoundary
open NativeCanonicalEulerFusedHodgeOrientedAsymptoticStokesReduction
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFusedHodgeStokesOrientationCorrection
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeHedenmalmThetaGaugeCandidate
open NativeFullScaleEulerThetaPencil
open NativeRiemannReduction

noncomputable section

/-! ## The finite positive term is the genuine occurrence norm -/

theorem fusedHodgeCanonicalPositiveInteriorEnergy_eq_two_norm_sq
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedHodgeCanonicalPositiveInteriorEnergy cutoff =
      2 * ‖fusedPositiveRoleTransportScaleDefect cutoff
              fusedCanonicalPhysicalScaleStep
              (fusedCanonicalPhysicalMellinMultiplier cutoff) -
            fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence cutoff‖ ^ 2 := by
  unfold fusedHodgeCanonicalPositiveInteriorEnergy
    NativeCanonicalEulerFusedHodgeFiniteStokesAssembly.fusedHodgeFinitePositiveInteriorEnergy
  exact physicalIncidenceEnergy_fusedPositiveCrossRoleThetaSource_eq
    cutoff fusedCanonicalPhysicalScaleStep
      (fusedCanonicalPhysicalMellinMultiplier cutoff)

/-! ## The exact normal form after the exterior Xi seam closes -/

theorem fusedHodgeCanonicalOrientedTerminalResidual_of_nativeXi_zero
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) (hzero : nativeXiEEP sigma tau = 0) :
    fusedHodgeCanonicalOrientedTerminalResidual cutoff length =
      signedGreenFlux (fusedThetaProfileScalePort cutoff) -
        2 * ‖fusedPositiveRoleTransportScaleDefect cutoff
                fusedCanonicalPhysicalScaleStep
                (fusedCanonicalPhysicalMellinMultiplier cutoff) -
              fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence cutoff‖ ^ 2 := by
  rw [fusedHodgeCanonicalOrientedTerminalResidual_eq]
  rw [fusedHodgeCanonicalChiralExteriorResponse_eq_zero_of_nativeXi cutoff]
  · rw [fusedHodgeCanonicalPositiveInteriorEnergy_eq_two_norm_sq]
    ring
  · simpa [NativeCanonicalEulerFullHodgeThetaProfileBridge.cutoffCenteredParameter]
      using centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero

/-! ## Minimal endpoint theorem needed by the completed suffix -/

/-- The physical endpoint collars disappear along canonical native-Xi zero
cutoffs.  Unlike the earlier universal predicate, this statement does not
ask an open exterior boundary to close away from a zero. -/
def HasCanonicalXiZeroOrientedAsymptoticStokesClosure : Prop :=
  ∀ (sigma tau : ℝ), ∀ hzero : nativeXiEEP sigma tau = 0,
    Tendsto
      (fun n : ℕ => fusedHodgeCanonicalOrientedTerminalResidual
        (canonicalFusedHodgeThetaCutoffNat sigma tau n) n)
      atTop (nhds 0)

theorem xiZeroClosure_of_universalOrientedClosure
    (hclosure : HasCanonicalPhysicalOrientedAsymptoticStokesClosure) :
    HasCanonicalXiZeroOrientedAsymptoticStokesClosure := by
  intro sigma tau _hzero
  exact hclosure sigma tau

theorem completed_signedGreenFlux_nonnegative_of_xiZeroOrientedClosure
    (hclosure : HasCanonicalXiZeroOrientedAsymptoticStokesClosure)
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ signedGreenFlux (completedFusedThetaProfileScalePort hzero) := by
  have hflux :=
    NativeCanonicalEulerFusedHodgeCompletedStokesReduction.signedGreenFlux_fusedThetaProfileScalePort_nat_tendsto
      hzero
  have hresidual := hclosure sigma tau hzero
  have hdifference : Tendsto
      (fun n : ℕ =>
        signedGreenFlux (fusedThetaProfileScalePort
            (canonicalFusedHodgeThetaCutoffNat sigma tau n)) -
          fusedHodgeCanonicalOrientedTerminalResidual
            (canonicalFusedHodgeThetaCutoffNat sigma tau n) n)
      atTop
      (nhds (signedGreenFlux
        (completedFusedThetaProfileScalePort hzero) - 0)) :=
    hflux.sub hresidual
  have hnonnegative : ∀ n : ℕ,
      0 ≤ signedGreenFlux (fusedThetaProfileScalePort
          (canonicalFusedHodgeThetaCutoffNat sigma tau n)) -
        fusedHodgeCanonicalOrientedTerminalResidual
          (canonicalFusedHodgeThetaCutoffNat sigma tau n) n :=
    fun n => finite_flux_sub_orientedResidual_nonnegative_of_nativeXi n hzero
  simpa using ge_of_tendsto hdifference
    (Filter.Eventually.of_forall hnonnegative)

theorem nativeXiCriticalLine_of_xiZeroOrientedClosure
    (hclosure : HasCanonicalXiZeroOrientedAsymptoticStokesClosure) :
    NativeXiCriticalLineLaw := by
  apply nativeXiCriticalLine_of_zeroModePassivity
  intro point hkernel
  rw [hierarchyMultiplier_le_one_iff]
  have hzero : nativeXiEEP point.1 point.2 = 0 :=
    (nativeXiZeroKernel_eq_zero_iff point).1 hkernel
  exact (NativeCanonicalEulerFusedHodgeCompletedProfileBoundary.completedProfileFlux_nonnegative_iff_sigma_le_half
      hzero).mp
    (completed_signedGreenFlux_nonnegative_of_xiZeroOrientedClosure
      hclosure hzero)

theorem riemannHypothesis_of_xiZeroOrientedClosure
    (hclosure : HasCanonicalXiZeroOrientedAsymptoticStokesClosure) :
    RiemannHypothesis := by
  exact riemannHypothesis_of_nativeXiCriticalLine
    (nativeXiCriticalLine_of_xiZeroOrientedClosure hclosure)

end

end NativeCanonicalEulerFusedHodgeOrientedEndpointNormalForm
end AnalyticEEP
end HatHull
end EEPRH
