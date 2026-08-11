import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeOccurrenceChannelPolarization

/-!
# Finite Stokes assembly on the corrected fused Hodge carrier

This file assembles the already proved positive occurrence polarization,
the once-injected symmetric source-storage telescope, and the chiral Xi
exterior response.  It does not identify the resulting assembly with the
Fold terminal flux by definition.  Instead it names that final comparison
as an explicit residual, so the remaining physical theorem cannot be hidden
inside a carrier or an admission predicate.

The main unconditional identity is the weighted symmetric Stokes census.
It shows that the full positive occurrence Gram energy and its symmetric
normal correlation account exactly for the Fold-normal square plus the
incidence-derived hierarchy storage.  At a native Xi zero, the separately
constructed chiral exterior response vanishes and the lower/upper oriented
correlations coincide.

No critical-line or RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeFiniteStokesAssembly

open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeOccurrenceChannelPolarization
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeCanonicalEulerFusedHodgeSourceChannelDecomposition
open NativeCanonicalEulerFusedHodgeSymmetricSourceHierarchyTower
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeEulerCAPAugmentedSignedGreen
open NativeHedenmalmThetaGaugeCandidate
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open MetaTile

noncomputable section

/-! ## The three finite terms -/

def fusedHodgeFinitePositiveInteriorEnergy
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) : ℝ :=
  physicalRoleScaleIncidenceEnergy
    (fusedPositiveCrossRoleThetaSourceIncidenceCurrent cutoff a scalar)

def fusedHodgeFinitePositiveStorageTransfer
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) : ℝ :=
  ∑ stage ∈ Finset.range length.succ,
    5 * fusedSymmetricSourceHierarchyVisibleGain cutoff stage

def fusedHodgeFiniteChiralExteriorResponse
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) : ℝ :=
  fusedChiralHodgeThetaSourceNormalCorrelation cutoff a scalar

theorem fusedHodgeFinitePositiveInteriorEnergy_nonnegative
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    0 ≤ fusedHodgeFinitePositiveInteriorEnergy cutoff a scalar := by
  exact physicalIncidenceEnergy_fusedPositiveCrossRoleThetaSource_nonnegative
    cutoff a scalar

theorem fusedHodgeFinitePositiveStorageTransfer_nonnegative
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (length : ℕ) :
    0 ≤ fusedHodgeFinitePositiveStorageTransfer cutoff length := by
  unfold fusedHodgeFinitePositiveStorageTransfer
  apply Finset.sum_nonneg
  intro stage _
  exact mul_nonneg (by norm_num)
    (fusedSymmetricSourceHierarchyVisibleGain_nonnegative cutoff stage)

/-! ## Exact weighted symmetric Stokes census -/

/-- After multiplication by the fixed missing stationary-H probability, the
positive occurrence polarization is exactly the Fold-normal square plus the
finite source-storage telescope.  All terms are read from the same cutoff
and the same stationary-H occurrence carrier. -/
theorem fusedHodgeFiniteWeightedSymmetricStokesCensus
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) (length : ℕ) :
    (1 - slotProbability H NativeHilbertFoldObstruction.hSlotZero) *
        (fusedPositiveCrossRoleThetaSourceNormalCorrelation cutoff a scalar +
          fusedHodgeFinitePositiveInteriorEnergy cutoff a scalar) =
      2 * (1 - slotProbability H
          NativeHilbertFoldObstruction.hSlotZero) *
          ‖fusedPositiveRoleTransportScaleDefect cutoff a scalar‖ ^ 2 +
        2 * fusedHodgeFinitePositiveStorageTransfer cutoff length := by
  unfold fusedHodgeFinitePositiveInteriorEnergy
    fusedHodgeFinitePositiveStorageTransfer
  rw [physicalIncidenceEnergy_fusedPositiveCrossRoleThetaSource_expansion]
  rw [five_mul_fusedSymmetricSourceHierarchyVisibleGain_sum_succ_eq_positiveEnergy]
  unfold fusedSymmetricSourceChannelEnergy
  ring

/-- At a native Xi zero the antisymmetric exterior has closed, so the same
census can be written with twice either oriented Hodge correlation. -/
theorem fusedHodgeFiniteWeightedStokesCensus_of_nativeXi
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) (length : ℕ)
    (hzero : centeredXiEEP
      (cutoffCenteredParameter cutoff.toThetaCutoff) = 0) :
    (1 - slotProbability H NativeHilbertFoldObstruction.hSlotZero) *
        (2 * fusedLowerHodgeThetaSourceNormalCorrelation cutoff a scalar +
          fusedHodgeFinitePositiveInteriorEnergy cutoff a scalar) =
      2 * (1 - slotProbability H
          NativeHilbertFoldObstruction.hSlotZero) *
          ‖fusedPositiveRoleTransportScaleDefect cutoff a scalar‖ ^ 2 +
        2 * fusedHodgeFinitePositiveStorageTransfer cutoff length := by
  rw [← fusedSymmetricCorrelation_eq_two_mul_lower_of_nativeXi
    cutoff a scalar hzero]
  exact fusedHodgeFiniteWeightedSymmetricStokesCensus
    cutoff a scalar length

theorem fusedHodgeFiniteChiralExteriorResponse_eq_zero_of_nativeXi
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ)
    (hzero : centeredXiEEP
      (cutoffCenteredParameter cutoff.toThetaCutoff) = 0) :
    fusedHodgeFiniteChiralExteriorResponse cutoff a scalar = 0 := by
  exact fusedChiralHodgeThetaSourceNormalCorrelation_eq_zero_of_nativeXi
    cutoff a scalar hzero

/-! ## The one remaining physical comparison, exposed as a residual -/

/-- Difference between the already constructed Fold terminal flux and the
three terms supplied by the finite physical Hodge assembly.  Proving this
residual zero from the collared Hat incidence law is the remaining finite
comparison; it is not built into the carrier. -/
def fusedHodgeFiniteTerminalStokesResidual
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) (length : ℕ) : ℝ :=
  signedGreenFlux (fusedThetaProfileScalePort cutoff) -
    (fusedHodgeFinitePositiveInteriorEnergy cutoff a scalar +
      fusedHodgeFiniteChiralExteriorResponse cutoff a scalar +
      fusedHodgeFinitePositiveStorageTransfer cutoff length)

theorem fusedHodgeFiniteTerminalStokesResidual_eq_zero_iff
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) (length : ℕ) :
    fusedHodgeFiniteTerminalStokesResidual cutoff a scalar length = 0 ↔
      signedGreenFlux (fusedThetaProfileScalePort cutoff) =
        fusedHodgeFinitePositiveInteriorEnergy cutoff a scalar +
          fusedHodgeFiniteChiralExteriorResponse cutoff a scalar +
          fusedHodgeFinitePositiveStorageTransfer cutoff length := by
  unfold fusedHodgeFiniteTerminalStokesResidual
  exact sub_eq_zero

/-- If the physical collared-Hat boundary comparison closes, the already
proved Xi exterior closure leaves only two nonnegative finite energies. -/
theorem signedGreenFlux_nonnegative_of_nativeXi_of_terminalResidual_zero
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) (length : ℕ)
    (hzero : centeredXiEEP
      (cutoffCenteredParameter cutoff.toThetaCutoff) = 0)
    (hresidual :
      fusedHodgeFiniteTerminalStokesResidual cutoff a scalar length = 0) :
    0 ≤ signedGreenFlux (fusedThetaProfileScalePort cutoff) := by
  rw [(fusedHodgeFiniteTerminalStokesResidual_eq_zero_iff
    cutoff a scalar length).mp hresidual]
  rw [fusedHodgeFiniteChiralExteriorResponse_eq_zero_of_nativeXi
    cutoff a scalar hzero]
  have hinterior := fusedHodgeFinitePositiveInteriorEnergy_nonnegative
    cutoff a scalar
  have hstorage := fusedHodgeFinitePositiveStorageTransfer_nonnegative
    cutoff length
  linarith

structure FusedHodgeFiniteStokesAssemblyCertificate : Prop where
  weightedCensus :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ) (length : ℕ),
      (1 - slotProbability H NativeHilbertFoldObstruction.hSlotZero) *
          (fusedPositiveCrossRoleThetaSourceNormalCorrelation cutoff a scalar +
            fusedHodgeFinitePositiveInteriorEnergy cutoff a scalar) =
        2 * (1 - slotProbability H
            NativeHilbertFoldObstruction.hSlotZero) *
            ‖fusedPositiveRoleTransportScaleDefect cutoff a scalar‖ ^ 2 +
          2 * fusedHodgeFinitePositiveStorageTransfer cutoff length
  positiveInterior :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      0 ≤ fusedHodgeFinitePositiveInteriorEnergy cutoff a scalar
  positiveStorage :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (length : ℕ),
      0 ≤ fusedHodgeFinitePositiveStorageTransfer cutoff length

theorem fusedHodgeFiniteStokesAssemblyCertificate :
    FusedHodgeFiniteStokesAssemblyCertificate where
  weightedCensus := fusedHodgeFiniteWeightedSymmetricStokesCensus
  positiveInterior := fusedHodgeFinitePositiveInteriorEnergy_nonnegative
  positiveStorage := fusedHodgeFinitePositiveStorageTransfer_nonnegative

end

end NativeCanonicalEulerFusedHodgeFiniteStokesAssembly
end AnalyticEEP
end HatHull
end EEPRH
