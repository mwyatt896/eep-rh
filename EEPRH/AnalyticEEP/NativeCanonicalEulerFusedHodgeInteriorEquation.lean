import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeFiniteGreenCensus

/-!
# Canonical interior equations on the fused Euler/Hat cutoff

This file closes the H3 bookkeeping square on the corrected fused carrier.
The arithmetic source, normalized Mellin/Xi reads, physical normal rows,
nonzero AP boundary, continuous theta energy/source decomposition, and the
profile-faithful Hat generator equation are exposed through one cutoff.

It does not assert that the physical Fold normal equals the
Dirichlet-to-Neumann trace of the continuous theta solution.  That is the
remaining H4 theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeInteriorEquation

open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeFiniteDifferential
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeProfileFaithfulHatThetaFiniteIntertwining

noncomputable section

/-! ## Same-cutoff analytic projections -/

def fusedThetaEnergyProfile
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :=
  cutoffThetaEnergyProfile cutoff.toThetaCutoff

def fusedThetaGeneratorProfile
    {sigma tau : ℝ}
    (pairDerivative : ℝ)
    (cutoff : FusedHodgeThetaCutoff sigma tau) :=
  cutoffThetaGeneratorProfile pairDerivative cutoff.toThetaCutoff

def fusedThetaSourceProfile
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :=
  cutoffThetaSourceProfile cutoff.toThetaCutoff

def fusedFullThetaSourceFunction
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :=
  finiteFullThetaSourceFunction cutoff.radius
    (cutoffCenteredParameter cutoff.toThetaCutoff)

/-! ## The complete finite commuting square -/

/-- Energy plus the fixed theta source reconstructs the full bilateral
theta state on the very same fused cutoff. -/
theorem fusedTheta_energy_add_source_eq_full
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    (fun x =>
      finiteThetaEnergyFunction cutoff.radius
          (cutoffCenteredParameter cutoff.toThetaCutoff) x +
        NativeProfileFaithfulHatThetaCanonicalSourceCutoff.thetaKernelSourceCutoffFunction
          cutoff.radius x) =
      fusedFullThetaSourceFunction cutoff := by
  exact finiteTheta_energy_add_source_eq_full cutoff.radius
    (cutoffCenteredParameter cutoff.toThetaCutoff)

/-- The fixed source-separated theta generator intertwines with the full
profile-faithful Hat state at every authenticated observation depth. -/
theorem fusedThetaHatIntertwining
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (pairDerivative : ℝ) (depth : ℕ) :
    NativeProfileFaithfulHatThetaSynthesis.thetaProfileHatJ depth
        (fusedThetaGeneratorProfile pairDerivative cutoff) =
      (-(cutoffCenteredParameter cutoff.toThetaCutoff)) •
        NativeProfileFaithfulHatThetaSynthesis.thetaProfileHatJ depth
          (fusedThetaEnergyProfile cutoff) := by
  exact cutoffThetaHatIntertwining cutoff.toThetaCutoff pairDerivative depth

/-- H3 certificate: all finite equations and readouts come from one fused
record.  The record contains no normal-trace admission or sign field. -/
structure FusedHodgeInteriorEquationCertificate : Prop where
  reconstruction :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      (fun x =>
        finiteThetaEnergyFunction cutoff.radius
            (cutoffCenteredParameter cutoff.toThetaCutoff) x +
          NativeProfileFaithfulHatThetaCanonicalSourceCutoff.thetaKernelSourceCutoffFunction
            cutoff.radius x) =
        fusedFullThetaSourceFunction cutoff
  thetaIntertwining :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (pairDerivative : ℝ) (depth : ℕ),
      NativeProfileFaithfulHatThetaSynthesis.thetaProfileHatJ depth
          (fusedThetaGeneratorProfile pairDerivative cutoff) =
        (-(cutoffCenteredParameter cutoff.toThetaCutoff)) •
          NativeProfileFaithfulHatThetaSynthesis.thetaProfileHatJ depth
            (fusedThetaEnergyProfile cutoff)
  sourceClosed :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      (fusedHodgeFiniteDifferential cutoff).sourceConservation = 0
  topologyRetained :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      (fusedHodgeFiniteDifferential cutoff).topologicalBoundary ≠ 0
  xiRead :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (depth : ℕ),
      fusedNormalizedSourceAt cutoff.carrier depth
          NativeEulerCAPTileFirst.boundaryCell 0 =
        NativeCompletedXiEEP.nativeXiEEP sigma tau
  mellinRead :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (depth : ℕ),
      fusedNormalizedSourceAt cutoff.carrier depth
          NativeEulerCAPTileFirst.primeCell 1 =
        NativeCompletedXiEEP.pairedMellinIntegral sigma tau

theorem fusedHodgeInteriorEquationCertificate :
    FusedHodgeInteriorEquationCertificate where
  reconstruction := fusedTheta_energy_add_source_eq_full
  thetaIntertwining := fusedThetaHatIntertwining
  sourceClosed := fusedHodgeFiniteDifferential_source_eq_zero
  topologyRetained := fusedHodgeFiniteDifferential_topology_ne_zero
  xiRead := fun cutoff depth =>
    fusedNormalizedBoundary_eq_nativeXi cutoff.carrier depth
  mellinRead := fun cutoff depth =>
    fusedNormalizedMellin_eq_paired cutoff.carrier depth

end

end NativeCanonicalEulerFusedHodgeInteriorEquation
end AnalyticEEP
end HatHull
end EEPRH
