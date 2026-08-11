import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeFiniteStokesAssembly
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeProfileXiCompletion

/-!
# Canonical physical specialization of the fused finite Stokes gate

The finite Stokes assembly is valid for an arbitrary logarithmic translation
and scalar.  Those free parameters are useful for polarization, but they are
not the physical Euler--Hat transport.  This file removes that freedom before
the terminal comparison is attempted:

* the logarithmic step is exactly one Hat inflation, `log etaReal`; and
* the scalar is the centered theta--Mellin multiplier at that same step.

Its norm is already proved to be the hierarchy multiplier carried by the
corrected Euler packet.  Thus every term below is a read of one fused
arithmetic--geometry--topology cutoff at the unique native physical scale.

The terminal Stokes residual remains visible.  This file does not assume or
prove its vanishing, and it uses no Xi-zero location, critical-line, admission,
or RH premise.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate

open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeFiniteStokesAssembly
open NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFusedHodgeSourceChannelDecomposition
open NativeCanonicalEulerFusedHodgeSymmetricSourceHierarchyTower
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeCenteredThetaGaugePencil
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeFiniteThetaMellinTranslationCovariance
open NativeHedenmalmThetaGaugeCandidate
open MetaTile

noncomputable section

/-! ## The unique physical parameters -/

/-- One native Hat logarithmic hierarchy step. -/
def fusedCanonicalPhysicalScaleStep : ℝ :=
  physicalHierarchyLogStep

/-- The centered theta--Mellin transport over exactly one Hat hierarchy step. -/
def fusedCanonicalPhysicalMellinMultiplier
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) : ℂ :=
  centeredThetaLogMellinMultiplier
    (cutoffCenteredParameter cutoff.toThetaCutoff)
    fusedCanonicalPhysicalScaleStep

/-- The canonical scalar is not chosen to fit a Green identity: its norm is
the hierarchy multiplier already carried by the same Euler/Hat state. -/
theorem norm_fusedCanonicalPhysicalMellinMultiplier
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ‖fusedCanonicalPhysicalMellinMultiplier cutoff‖ =
      hierarchyMultiplier (sigma, tau) := by
  simpa [fusedCanonicalPhysicalMellinMultiplier,
    fusedCanonicalPhysicalScaleStep,
    cutoffCenteredParameter] using
      (norm_centeredThetaLogMellinMultiplier_physicalHierarchyLogStep
        sigma tau)

/-! ## Canonically specialized Stokes terms -/

def fusedHodgeCanonicalPositiveInteriorEnergy
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  fusedHodgeFinitePositiveInteriorEnergy cutoff
    fusedCanonicalPhysicalScaleStep
    (fusedCanonicalPhysicalMellinMultiplier cutoff)

def fusedHodgeCanonicalChiralExteriorResponse
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) : ℝ :=
  fusedHodgeFiniteChiralExteriorResponse cutoff
    fusedCanonicalPhysicalScaleStep
    (fusedCanonicalPhysicalMellinMultiplier cutoff)

def fusedHodgeCanonicalPositiveStorageTransfer
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) : ℝ :=
  fusedHodgeFinitePositiveStorageTransfer cutoff length

theorem fusedHodgeCanonicalPositiveInteriorEnergy_nonnegative
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau) :
    0 ≤ fusedHodgeCanonicalPositiveInteriorEnergy cutoff := by
  exact fusedHodgeFinitePositiveInteriorEnergy_nonnegative _ _ _

theorem fusedHodgeCanonicalPositiveStorageTransfer_nonnegative
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) :
    0 ≤ fusedHodgeCanonicalPositiveStorageTransfer cutoff length := by
  exact fusedHodgeFinitePositiveStorageTransfer_nonnegative cutoff length

/-- The once-injected source storage has completely telescoped after every
nonempty finite hierarchy.  It is independent of the arbitrary cutoff length. -/
theorem fusedHodgeCanonicalPositiveStorageTransfer_eq_positiveEnergy
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) :
    fusedHodgeCanonicalPositiveStorageTransfer cutoff length =
      (1 - slotProbability H NativeHilbertFoldObstruction.hSlotZero) *
        fusedSymmetricSourceChannelEnergy cutoff := by
  exact five_mul_fusedSymmetricSourceHierarchyVisibleGain_sum_succ_eq_positiveEnergy
    cutoff length

theorem fusedHodgeCanonicalChiralExteriorResponse_eq_zero_of_nativeXi
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (hzero : centeredXiEEP
      (cutoffCenteredParameter cutoff.toThetaCutoff) = 0) :
    fusedHodgeCanonicalChiralExteriorResponse cutoff = 0 := by
  exact fusedHodgeFiniteChiralExteriorResponse_eq_zero_of_nativeXi
    cutoff _ _ hzero

/-! ## The exact canonical finite gate -/

/-- The only terminal residual relevant to the physical EEP construction.
Unlike the generic diagnostic, it contains no free translation or scalar. -/
def fusedHodgeCanonicalTerminalStokesResidual
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) : ℝ :=
  fusedHodgeFiniteTerminalStokesResidual cutoff
    fusedCanonicalPhysicalScaleStep
    (fusedCanonicalPhysicalMellinMultiplier cutoff) length

theorem fusedHodgeCanonicalTerminalStokesResidual_eq_zero_iff
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) :
    fusedHodgeCanonicalTerminalStokesResidual cutoff length = 0 ↔
      signedGreenFlux (fusedThetaProfileScalePort cutoff) =
        fusedHodgeCanonicalPositiveInteriorEnergy cutoff +
          fusedHodgeCanonicalChiralExteriorResponse cutoff +
          fusedHodgeCanonicalPositiveStorageTransfer cutoff length := by
  exact fusedHodgeFiniteTerminalStokesResidual_eq_zero_iff
    cutoff fusedCanonicalPhysicalScaleStep
      (fusedCanonicalPhysicalMellinMultiplier cutoff) length

/-- Once the canonical collared-Hat Stokes comparison is proved, Xi closure
leaves only the two independently proved nonnegative finite energies. -/
theorem signedGreenFlux_nonnegative_of_nativeXi_of_canonicalResidual_zero
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ)
    (hzero : centeredXiEEP
      (cutoffCenteredParameter cutoff.toThetaCutoff) = 0)
    (hresidual :
      fusedHodgeCanonicalTerminalStokesResidual cutoff length = 0) :
    0 ≤ signedGreenFlux (fusedThetaProfileScalePort cutoff) := by
  exact signedGreenFlux_nonnegative_of_nativeXi_of_terminalResidual_zero
    cutoff fusedCanonicalPhysicalScaleStep
      (fusedCanonicalPhysicalMellinMultiplier cutoff) length hzero hresidual

end

end NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
end AnalyticEEP
end HatHull
end EEPRH
