import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeStokesOrientationCorrection
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeCompletedStokesReduction

/-!
# Oriented asymptotic Stokes reduction on the fused EEP carrier

Finite logarithmic cutoffs retain exposed endpoint collars.  The physical
closing theorem is therefore convergence of the correctly oriented terminal
residual, not literal disappearance of every finite residual.  This file
states that exact universal target and proves the complete suffix from it to
Mathlib's `RiemannHypothesis`.

The predicate remains uninhabited here.  Its intended proof must come from
the parameter-independent collared-Hat Green--Stokes cell law and endpoint
tail estimates, before any Xi zero is inspected.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeOrientedAsymptoticStokesReduction

open Filter
open NativeCanonicalEulerFusedHodgeCompletedProfileBoundary
open NativeCanonicalEulerFusedHodgeCompletedStokesReduction
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFusedHodgeStokesOrientationCorrection
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeFullScaleEulerThetaPencil
open NativeRiemannReduction

noncomputable section

/-! ## Exact remaining universal physical theorem -/

/-- The correctly oriented finite collared-Hat Stokes defect disappears in
the completed hierarchy for every spectral parameter.  No zero is mentioned
in the statement. -/
def HasCanonicalPhysicalOrientedAsymptoticStokesClosure : Prop :=
  ∀ (sigma tau : ℝ),
    Tendsto
      (fun n : ℕ => fusedHodgeCanonicalOrientedTerminalResidual
        (canonicalFusedHodgeThetaCutoffNat sigma tau n) n)
      atTop (nhds 0)

/-! ## Finite nonnegative response at a Xi zero -/

theorem finite_flux_sub_orientedResidual_eq_response
    (sigma tau : ℝ) (n : ℕ) :
    signedGreenFlux (fusedThetaProfileScalePort
        (canonicalFusedHodgeThetaCutoffNat sigma tau n)) -
      fusedHodgeCanonicalOrientedTerminalResidual
        (canonicalFusedHodgeThetaCutoffNat sigma tau n) n =
      fusedHodgeCanonicalOrientedBoundaryResponse
        (canonicalFusedHodgeThetaCutoffNat sigma tau n) n := by
  unfold fusedHodgeCanonicalOrientedTerminalResidual
  ring

theorem finite_flux_sub_orientedResidual_nonnegative_of_nativeXi
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ signedGreenFlux (fusedThetaProfileScalePort
        (canonicalFusedHodgeThetaCutoffNat sigma tau n)) -
      fusedHodgeCanonicalOrientedTerminalResidual
        (canonicalFusedHodgeThetaCutoffNat sigma tau n) n := by
  rw [finite_flux_sub_orientedResidual_eq_response]
  apply fusedHodgeCanonicalOrientedBoundaryResponse_nonnegative_of_nativeXi
  simpa using centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero

/-! ## Completion and the critical line -/

theorem completed_signedGreenFlux_nonnegative_of_orientedAsymptoticClosure
    (hclosure : HasCanonicalPhysicalOrientedAsymptoticStokesClosure)
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ signedGreenFlux (completedFusedThetaProfileScalePort hzero) := by
  have hflux :=
    signedGreenFlux_fusedThetaProfileScalePort_nat_tendsto hzero
  have hresidual := hclosure sigma tau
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

theorem nativeXiZero_sigma_le_half_of_orientedAsymptoticClosure
    (hclosure : HasCanonicalPhysicalOrientedAsymptoticStokesClosure)
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    sigma ≤ (1 / 2 : ℝ) := by
  exact (completedProfileFlux_nonnegative_iff_sigma_le_half hzero).mp
    (completed_signedGreenFlux_nonnegative_of_orientedAsymptoticClosure
      hclosure hzero)

theorem nativeXiZeroModePassivity_of_orientedAsymptoticClosure
    (hclosure : HasCanonicalPhysicalOrientedAsymptoticStokesClosure) :
    NativeXiZeroModePassivity := by
  intro point hkernel
  rw [hierarchyMultiplier_le_one_iff]
  exact nativeXiZero_sigma_le_half_of_orientedAsymptoticClosure hclosure
    ((nativeXiZeroKernel_eq_zero_iff point).1 hkernel)

theorem nativeXiCriticalLine_of_orientedAsymptoticStokesClosure
    (hclosure : HasCanonicalPhysicalOrientedAsymptoticStokesClosure) :
    NativeXiCriticalLineLaw := by
  exact nativeXiCriticalLine_of_zeroModePassivity
    (nativeXiZeroModePassivity_of_orientedAsymptoticClosure hclosure)

theorem riemannHypothesis_of_orientedAsymptoticStokesClosure
    (hclosure : HasCanonicalPhysicalOrientedAsymptoticStokesClosure) :
    RiemannHypothesis := by
  exact riemannHypothesis_of_nativeXiCriticalLine
    (nativeXiCriticalLine_of_orientedAsymptoticStokesClosure hclosure)

end

end NativeCanonicalEulerFusedHodgeOrientedAsymptoticStokesReduction
end AnalyticEEP
end HatHull
end EEPRH
