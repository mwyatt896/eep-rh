import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPDuhamelOrbitK62

/-!
# Gate K6.3: same-current port energy and the fixed-source stop condition

The shallow fused carrier keeps two mathematically different defects:

* `defectProfile` is the parent-minus-child orbit of the fixed affine theta
  source used by K4/K5; and
* `scalePort - boundaryReturnPort` is the parameter-dependent Duhamel defect.

This file proves the complete same-current theorem for the second defect.  It
constructs its collared orbit at every depth, recovers it through the K6.2
analysis map, identifies its positive occurrence image with the canonical
Duhamel defect, and hence identifies the recovered two-ended energy with the
already proved Duhamel physical energy.  Root, return, Mellin, Xi, DtN, and
finite Weyl reads are all taken from the same shallow current record.

The final section records the K6.3 stop condition.  The old K5 source-profile
energy is parameter-independent at fixed cutoff radius and collared depth.
Consequently it cannot be identified with the parameter-dependent port
energy by the old fixed map without first proving the resulting spectral
rigidity.  No such identification is assumed here.

No Xi-zero, admission, critical-line, endpoint-closure, or RH premise occurs.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPDuhamelEnergyK63

open scoped RealInnerProductSpace
open NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61
open NativeCanonicalEulerCollaredAPDuhamelOrbitK62
open NativeCanonicalEulerCollaredAPDuhamelShallowCarrierK60B
open NativeCanonicalEulerCollaredAPDuhamelSourceCompatibilityK60A
open NativeCanonicalEulerCollaredAPFaceDrivenK5
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeDuhamelFiniteCarrier
open NativeCanonicalEulerFusedHodgeDuhamelPhysicalMixedTrace
open NativeCanonicalEulerFusedHodgeDuhamelSourceAwareGreen
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFusedHodgeRoleTransportIncidenceGreen
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeCanonicalEulerQECCPhysicalThetaSourceAwareBlock
open NativeCompletedXiEEP
open NativeContinuousThetaCAPHilbertCarrier
open NativeEulerAPFixedSourceWeylResponse
open NativeEulerAPInfinitePrimeLogOperator
open NativeThetaProfileLogShift

noncomputable section

/-! ## The parameter-dependent coefficient defect retained by the fused port -/

/-- The complete coefficient-level scale-minus-return defect.  This is built
from the two parameter-dependent fields of the K6.1 three-port record; the
fixed affine source remains its separate third field. -/
def canonicalK63CoefficientDefect
    (sigma tau : ℝ) (radius : ℕ) :
    ContinuousThetaCAPCoefficientHilbert :=
  let cutoff := canonicalFusedHodgeThetaCutoffNat sigma tau radius
  let ports := canonicalK61CoefficientPorts cutoff
    fusedCanonicalPhysicalScaleStep
    (fusedCanonicalPhysicalMellinMultiplier cutoff)
  ports.scale - ports.boundaryReturn

/-- Coherent positive synthesis of the coefficient defect is exactly the
canonical finite positive Duhamel defect. -/
theorem k61CoherentPositiveOccurrenceSynthesis_canonicalK63Defect
    (sigma tau : ℝ) (radius : ℕ) :
    k61CoherentPositiveOccurrenceSynthesis
        (canonicalK63CoefficientDefect sigma tau radius) =
      canonicalFusedThetaDuhamelFinitePositiveScaleDefect
        sigma tau radius := by
  let cutoff := canonicalFusedHodgeThetaCutoffNat sigma tau radius
  let scalar := fusedCanonicalPhysicalMellinMultiplier cutoff
  change
    k61CoherentPositiveOccurrenceSynthesis
        (thetaProfileLogShift fusedCanonicalPhysicalScaleStep
            (fusedThetaEnergyProfile cutoff) -
          scalar • fusedThetaEnergyProfile cutoff) = _
  rw [map_sub,
    k61CoherentPositiveOccurrenceSynthesis_scalePort cutoff
      fusedCanonicalPhysicalScaleStep scalar,
    k61CoherentPositiveOccurrenceSynthesis_boundaryReturnPort cutoff
      fusedCanonicalPhysicalScaleStep scalar]
  unfold canonicalFusedThetaDuhamelFinitePositiveScaleDefect
    fusedPositiveRoleTransportScaleDefect
    fusedPositiveRoleTransportIncidenceCurrent
    fusedRoleTransportIncidenceCurrent
  rw [← positiveThetaProfileOccurrence_sub]
  rfl

/-! ## Exact-depth collared realization and bounded recovery -/

/-- Put the complete Duhamel defect into the literal depth-`depth` collared
orbit.  Radius and topological depth remain separate indices. -/
def canonicalK63CollaredDefect
    (sigma tau : ℝ) (radius depth : ℕ) : CollaredOrbitSpace depth :=
  ⟨collaredOrbitSynthesis depth
      (canonicalK63CoefficientDefect sigma tau radius),
    ⟨canonicalK63CoefficientDefect sigma tau radius, rfl⟩⟩

/-- Recover the unique coefficient profile from an exact collared orbit and
then realize it in the coherent positive Hat occurrence carrier. -/
def collaredOrbitPositiveDuhamelAnalysis (depth : ℕ) :
    CollaredOrbitSpace depth →L[ℂ]
      PositiveThetaProfileOccurrenceHilbert 0 :=
  k61CoherentPositiveOccurrenceSynthesis.comp
    (collaredOrbitAnalysis depth)

@[simp]
theorem collaredOrbitPositiveDuhamelAnalysis_synthesis
    (depth : ℕ) (profile : ContinuousThetaCAPCoefficientHilbert) :
    collaredOrbitPositiveDuhamelAnalysis depth
        ⟨collaredOrbitSynthesis depth profile, ⟨profile, rfl⟩⟩ =
      k61CoherentPositiveOccurrenceSynthesis profile := by
  simp [collaredOrbitPositiveDuhamelAnalysis]

/-- The desired same-current port statement is valid at every collared
depth once the parameter-dependent defect itself, rather than the fixed
source orbit, is placed in the collared carrier. -/
theorem collaredOrbitPositiveDuhamelAnalysis_canonicalDefect
    (sigma tau : ℝ) (radius depth : ℕ) :
    collaredOrbitPositiveDuhamelAnalysis depth
        (canonicalK63CollaredDefect sigma tau radius depth) =
      canonicalFusedThetaDuhamelFinitePositiveScaleDefect
        sigma tau radius := by
  rw [canonicalK63CollaredDefect,
    collaredOrbitPositiveDuhamelAnalysis_synthesis]
  exact
    k61CoherentPositiveOccurrenceSynthesis_canonicalK63Defect
      sigma tau radius

/-! ## Recovered finite energy -/

/-- The positive two-ended energy read after the authenticated K6.2 orbit
analysis.  This is a pullback of the genuine positive CAP metric, not the
ordinary coefficient Gram form used by the older fixed-source K5 row. -/
def collaredOrbitRecoveredDuhamelEnergy
    (depth : ℕ) (state : CollaredOrbitSpace depth) : ℝ :=
  2 * ‖collaredOrbitPositiveDuhamelAnalysis depth state‖ ^ 2

theorem collaredOrbitRecoveredDuhamelEnergy_nonnegative
    (depth : ℕ) (state : CollaredOrbitSpace depth) :
    0 ≤ collaredOrbitRecoveredDuhamelEnergy depth state := by
  unfold collaredOrbitRecoveredDuhamelEnergy
  positivity

/-- Exact finite energy matching for the genuinely fused, parameter-aware
port defect. -/
theorem collaredOrbitRecoveredDuhamelEnergy_canonical
    (sigma tau : ℝ) (radius depth : ℕ) :
    collaredOrbitRecoveredDuhamelEnergy depth
        (canonicalK63CollaredDefect sigma tau radius depth) =
      canonicalFusedThetaDuhamelFinitePhysicalEnergy
        sigma tau radius := by
  unfold collaredOrbitRecoveredDuhamelEnergy
  rw [collaredOrbitPositiveDuhamelAnalysis_canonicalDefect,
    canonicalFusedThetaDuhamelFinitePhysicalEnergy_eq_two_norm_sq]

theorem collaredOrbitRecoveredDuhamelEnergy_canonical_nonnegative
    (sigma tau : ℝ) (radius depth : ℕ) :
    0 ≤ collaredOrbitRecoveredDuhamelEnergy depth
      (canonicalK63CollaredDefect sigma tau radius depth) :=
  collaredOrbitRecoveredDuhamelEnergy_nonnegative _ _

/-! ## Every analytic read comes from the same shallow fused current -/

/-- Scale minus boundary return in one shallow current. -/
def collaredDuhamelPortDefect
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  current.scalePort - current.boundaryReturnPort

/-- Root/source trace of the same two-ended port current. -/
def collaredDuhamelPortRootTrace
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau) : ℝ :=
  2 * (inner ℂ current.scalePort
    (collaredDuhamelPortDefect current)).re

/-- Return trace of the same two-ended port current. -/
def collaredDuhamelPortReturnTrace
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau) : ℝ :=
  2 * (inner ℂ current.boundaryReturnPort
    (collaredDuhamelPortDefect current)).re

theorem collaredDuhamelPortDefect_canonical
    (sigma tau : ℝ) (radius depth : ℕ) :
    collaredDuhamelPortDefect
        (canonicalCollaredDuhamelCurrent sigma tau radius depth) =
      canonicalFusedThetaDuhamelFinitePositiveScaleDefect
        sigma tau radius := by
  unfold collaredDuhamelPortDefect canonicalCollaredDuhamelCurrent
  have htrace :=
    canonicalFusedThetaDuhamelFiniteInitialTrace_eq_scaleDefect
      sigma tau radius
  unfold canonicalFusedThetaDuhamelFiniteInitialTrace at htrace
  rw [physicalRoleScaleBoundaryOperator_initial] at htrace
  exact htrace

theorem collaredDuhamelPortRootTrace_canonical
    (sigma tau : ℝ) (radius depth : ℕ) :
    collaredDuhamelPortRootTrace
        (canonicalCollaredDuhamelCurrent sigma tau radius depth) =
      canonicalFusedThetaDuhamelFiniteRootSourceTrace
        sigma tau radius := by
  unfold collaredDuhamelPortRootTrace
  rw [collaredDuhamelPortDefect_canonical]
  unfold canonicalFusedThetaDuhamelFiniteRootSourceTrace
  rw [canonicalFusedThetaDuhamelFiniteNormal_eq_scaleDefect]
  rfl

theorem collaredDuhamelPortReturnTrace_canonical
    (sigma tau : ℝ) (radius depth : ℕ) :
    collaredDuhamelPortReturnTrace
        (canonicalCollaredDuhamelCurrent sigma tau radius depth) =
      canonicalFusedThetaDuhamelFiniteReturnTrace
        sigma tau radius := by
  unfold collaredDuhamelPortReturnTrace
  rw [collaredDuhamelPortDefect_canonical]
  unfold canonicalFusedThetaDuhamelFiniteReturnTrace
  rw [canonicalFusedThetaDuhamelFiniteNormal_eq_scaleDefect]
  rfl

theorem collaredDuhamelPortReturn_add_energy_eq_root_canonical
    (sigma tau : ℝ) (radius depth : ℕ) :
    collaredDuhamelPortReturnTrace
          (canonicalCollaredDuhamelCurrent sigma tau radius depth) +
        canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau radius =
      collaredDuhamelPortRootTrace
        (canonicalCollaredDuhamelCurrent sigma tau radius depth) := by
  rw [collaredDuhamelPortReturnTrace_canonical,
    collaredDuhamelPortRootTrace_canonical]
  exact canonicalFusedThetaDuhamelFiniteReturn_add_energy_eq_root
    sigma tau radius

theorem canonicalK63SameCurrentMellinRead
    (sigma tau : ℝ) (radius depth carrierDepth : ℕ) :
    collaredDuhamelMellinRead
        (canonicalCollaredDuhamelCurrent sigma tau radius depth)
        carrierDepth = pairedMellinIntegral sigma tau :=
  collaredDuhamelMellinRead_canonical
    sigma tau radius depth carrierDepth

theorem canonicalK63SameCurrentXiRead
    (sigma tau : ℝ) (radius depth carrierDepth : ℕ) :
    collaredDuhamelXiRead
        (canonicalCollaredDuhamelCurrent sigma tau radius depth)
        carrierDepth = nativeXiEEP sigma tau :=
  collaredDuhamelXiRead_canonical
    sigma tau radius depth carrierDepth

theorem canonicalK63SameCurrentDtNRead
    (sigma tau : ℝ) (radius depth : ℕ) :
    collaredDuhamelDtNRead
        (canonicalCollaredDuhamelCurrent sigma tau radius depth) =
      thetaSourceAwareBoundaryResponse
        (carrierThetaSourceAwareCurrent
          (canonicalFusedHodgeThetaCutoffNat sigma tau radius).carrier.tile) :=
  collaredDuhamelDtNRead_canonical sigma tau radius depth

theorem canonicalK63SameCurrentFiniteWeylRead
    (sigma tau : ℝ) (radius depth primeCutoff : ℕ)
    (source : InfinitePrimeLogHilbert) (anchor : ℝ) (z : ℂ) :
    collaredDuhamelFiniteWeylRead
        (canonicalCollaredDuhamelCurrent sigma tau radius depth)
        primeCutoff source anchor z =
      finiteFixedSourceWeylDenominator primeCutoff source anchor z :=
  collaredDuhamelFiniteWeylRead_canonical
    sigma tau radius depth primeCutoff source anchor z

/-! ## The exact fixed-source K5 stop condition -/

/-- At a fixed natural cutoff radius and collared depth, the old canonical
K5 Stokes energy is independent of the spectral parameter because its
source profile is the fixed affine theta-source orbit. -/
theorem canonicalK5FixedSourceStokesEnergy_parameter_independent
    (sigma tau sigma' tau' : ℝ) (radius depth : ℕ) :
    canonicalFaceDrivenPhysicalKernelStokesEnergy
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius) depth =
      canonicalFaceDrivenPhysicalKernelStokesEnergy
        (canonicalFusedHodgeThetaCutoffNat sigma' tau' radius) depth := by
  unfold canonicalFaceDrivenPhysicalKernelStokesEnergy
  rw [faceDrivenPhysicalKernelStokesEnergy_eq_two_sourceGram,
    faceDrivenPhysicalKernelStokesEnergy_eq_two_sourceGram]
  rw [canonicalPhysicalKernelSourceDefectNat_parameter_independent
    sigma tau sigma' tau' radius depth]

/-- Therefore any universal identification of that fixed-source K5 energy
with the Duhamel physical energy forces the latter to be parameter-rigid.
This is the energy-level analogue of the compiled K6.0A map obstruction. -/
theorem fixedSourceK5EnergyAgreement_forces_parameter_independence
    (hierarchyDepth : ℕ → ℕ)
    (agreement :
      ∀ sigma tau : ℝ, ∀ radius : ℕ,
        canonicalFaceDrivenPhysicalKernelStokesEnergy
            (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
            (hierarchyDepth radius) =
          canonicalFusedThetaDuhamelFinitePhysicalEnergy
            sigma tau radius)
    (sigma tau sigma' tau' : ℝ) (radius : ℕ) :
    canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau radius =
      canonicalFusedThetaDuhamelFinitePhysicalEnergy
        sigma' tau' radius := by
  calc
    canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau radius =
        canonicalFaceDrivenPhysicalKernelStokesEnergy
          (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
          (hierarchyDepth radius) :=
      (agreement sigma tau radius).symm
    _ = canonicalFaceDrivenPhysicalKernelStokesEnergy
          (canonicalFusedHodgeThetaCutoffNat sigma' tau' radius)
          (hierarchyDepth radius) :=
      canonicalK5FixedSourceStokesEnergy_parameter_independent
        sigma tau sigma' tau' radius (hierarchyDepth radius)
    _ = canonicalFusedThetaDuhamelFinitePhysicalEnergy
          sigma' tau' radius := agreement sigma' tau' radius

/-! ## Bundled honest K6.3 checkpoint -/

/-- What K6.3 genuinely closes before a new mixed-metric incidence theorem:
the parameter-dependent port defect and its positive energy are transported
exactly, and every analytic read has one-record provenance. -/
structure K63SameCurrentPortEnergyCertificate : Prop where
  defect :
    ∀ sigma tau radius depth,
      collaredOrbitPositiveDuhamelAnalysis depth
          (canonicalK63CollaredDefect sigma tau radius depth) =
        canonicalFusedThetaDuhamelFinitePositiveScaleDefect
          sigma tau radius
  energy :
    ∀ sigma tau radius depth,
      collaredOrbitRecoveredDuhamelEnergy depth
          (canonicalK63CollaredDefect sigma tau radius depth) =
        canonicalFusedThetaDuhamelFinitePhysicalEnergy
          sigma tau radius
  positive :
    ∀ sigma tau radius depth,
      0 ≤ collaredOrbitRecoveredDuhamelEnergy depth
        (canonicalK63CollaredDefect sigma tau radius depth)
  sourceSeparate :
    ∀ sigma tau radius depth,
      CollaredDuhamelCurrent.thetaSourcePort
          (canonicalCollaredDuhamelCurrent sigma tau radius depth) =
        canonicalCollaredAPSingleton
          (fusedThetaSourceProfile
            (canonicalFusedHodgeThetaCutoffNat sigma tau radius))
  sourceK5ParameterIndependent :
    ∀ sigma tau sigma' tau' radius depth,
      canonicalFaceDrivenPhysicalKernelStokesEnergy
          (canonicalFusedHodgeThetaCutoffNat sigma tau radius) depth =
        canonicalFaceDrivenPhysicalKernelStokesEnergy
          (canonicalFusedHodgeThetaCutoffNat sigma' tau' radius) depth

theorem k63SameCurrentPortEnergyCertificate :
    K63SameCurrentPortEnergyCertificate where
  defect := collaredOrbitPositiveDuhamelAnalysis_canonicalDefect
  energy := collaredOrbitRecoveredDuhamelEnergy_canonical
  positive := collaredOrbitRecoveredDuhamelEnergy_canonical_nonnegative
  sourceSeparate := by
    intro sigma tau radius depth
    rfl
  sourceK5ParameterIndependent :=
    canonicalK5FixedSourceStokesEnergy_parameter_independent

end

end NativeCanonicalEulerCollaredAPDuhamelEnergyK63
end AnalyticEEP
end HatHull
end EEPRH
