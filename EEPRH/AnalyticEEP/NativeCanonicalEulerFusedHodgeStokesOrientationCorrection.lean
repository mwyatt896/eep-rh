import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate

/-!
# Oriented source accounting for the canonical fused Stokes gate

The symmetric theta source is injected once and then transported through the
stationary `H` hierarchy.  The previously compiled hierarchy theorem proves
that the sum of all visible storage gains is exactly the initially injected
source energy.  Consequently this storage is an internal telescoping term:
the boundary contribution is `transfer - injection`, not an additional
positive terminal energy.

This file corrects that orientation without changing the fused carrier.  It
also defines the physically oriented finite residual.  No Xi-zero,
critical-line, admission, or RH premise is used in its construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeStokesOrientationCorrection

open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeFiniteStokesAssembly
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeCanonicalEulerFusedHodgeSourceChannelDecomposition
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeEulerCAPAugmentedSignedGreen
open NativeHilbertFoldObstruction
open MetaTile

noncomputable section

/-! ## The once-injected source and its oriented telescope -/

/-- Positive source energy injected at the root of the stationary `H`
hierarchy. -/
def fusedHodgeCanonicalInjectedSourceEnergy
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  (1 - slotProbability H hSlotZero) *
    fusedSymmetricSourceChannelEnergy cutoff

theorem fusedHodgeCanonicalInjectedSourceEnergy_nonnegative
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    0 ≤ fusedHodgeCanonicalInjectedSourceEnergy cutoff := by
  unfold fusedHodgeCanonicalInjectedSourceEnergy
  exact mul_nonneg
    (sub_nonneg.mpr (slotProbability_le_one H hSlotZero))
    (fusedSymmetricSourceChannelEnergy_nonnegative cutoff)

/-- Oriented source boundary: transported storage minus the energy injected
at the root. -/
def fusedHodgeCanonicalNetSourceBoundary
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) : ℝ :=
  fusedHodgeCanonicalPositiveStorageTransfer cutoff length -
    fusedHodgeCanonicalInjectedSourceEnergy cutoff

/-- The stationary-H recurrence closes the complete internal source ledger
at every nonempty finite hierarchy. -/
theorem fusedHodgeCanonicalNetSourceBoundary_eq_zero
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) :
    fusedHodgeCanonicalNetSourceBoundary cutoff length = 0 := by
  unfold fusedHodgeCanonicalNetSourceBoundary
    fusedHodgeCanonicalInjectedSourceEnergy
  rw [fusedHodgeCanonicalPositiveStorageTransfer_eq_positiveEnergy]
  ring

/-! ## Correctly oriented terminal response -/

/-- The finite Stokes response with the internal source telescope carrying
its physical orientation. -/
def fusedHodgeCanonicalOrientedBoundaryResponse
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) : ℝ :=
  fusedHodgeCanonicalPositiveInteriorEnergy cutoff +
    fusedHodgeCanonicalChiralExteriorResponse cutoff +
    fusedHodgeCanonicalNetSourceBoundary cutoff length

theorem fusedHodgeCanonicalOrientedBoundaryResponse_eq
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) :
    fusedHodgeCanonicalOrientedBoundaryResponse cutoff length =
      fusedHodgeCanonicalPositiveInteriorEnergy cutoff +
        fusedHodgeCanonicalChiralExteriorResponse cutoff := by
  unfold fusedHodgeCanonicalOrientedBoundaryResponse
  rw [fusedHodgeCanonicalNetSourceBoundary_eq_zero]
  ring

/-- Difference between the existing Fold terminal flux and the correctly
oriented finite Hodge response. -/
def fusedHodgeCanonicalOrientedTerminalResidual
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) : ℝ :=
  signedGreenFlux (fusedThetaProfileScalePort cutoff) -
    fusedHodgeCanonicalOrientedBoundaryResponse cutoff length

theorem fusedHodgeCanonicalOrientedTerminalResidual_eq
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) :
    fusedHodgeCanonicalOrientedTerminalResidual cutoff length =
      signedGreenFlux (fusedThetaProfileScalePort cutoff) -
        (fusedHodgeCanonicalPositiveInteriorEnergy cutoff +
          fusedHodgeCanonicalChiralExteriorResponse cutoff) := by
  unfold fusedHodgeCanonicalOrientedTerminalResidual
  rw [fusedHodgeCanonicalOrientedBoundaryResponse_eq]

/-- Exact relationship to the earlier diagnostic residual.  The difference
is precisely the root source energy that the unoriented expression counted
twice: once at injection and once after transport. -/
theorem fusedHodgeCanonicalOrientedResidual_eq_old_add_injected
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) :
    fusedHodgeCanonicalOrientedTerminalResidual cutoff length =
      fusedHodgeCanonicalTerminalStokesResidual cutoff length +
        fusedHodgeCanonicalInjectedSourceEnergy cutoff := by
  unfold fusedHodgeCanonicalOrientedTerminalResidual
    fusedHodgeCanonicalOrientedBoundaryResponse
    fusedHodgeCanonicalNetSourceBoundary
    fusedHodgeCanonicalTerminalStokesResidual
    fusedHodgeFiniteTerminalStokesResidual
    fusedHodgeCanonicalPositiveInteriorEnergy
    fusedHodgeCanonicalChiralExteriorResponse
    fusedHodgeCanonicalPositiveStorageTransfer
  ring

theorem fusedHodgeCanonicalOrientedBoundaryResponse_nonnegative_of_nativeXi
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ)
    (hzero : NativeHedenmalmThetaGaugeCandidate.centeredXiEEP
      (cutoffCenteredParameter cutoff.toThetaCutoff) = 0) :
    0 ≤ fusedHodgeCanonicalOrientedBoundaryResponse cutoff length := by
  rw [fusedHodgeCanonicalOrientedBoundaryResponse_eq]
  rw [fusedHodgeCanonicalChiralExteriorResponse_eq_zero_of_nativeXi
    cutoff hzero]
  simpa using fusedHodgeCanonicalPositiveInteriorEnergy_nonnegative cutoff

end

end NativeCanonicalEulerFusedHodgeStokesOrientationCorrection
end AnalyticEEP
end HatHull
end EEPRH
