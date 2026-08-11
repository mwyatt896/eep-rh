import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPFaceDrivenK5

/-!
# Gate K6.0A: fixed-source compatibility audit

The canonical collared K4 hierarchy is generated from the finite theta
kernel source.  At a fixed cutoff radius that source is independent of the
spectral parameters.  This file proves that independence through the full
collared hierarchy and its parent/child defect.

It then isolates the exact consequence of the draft K6 `canonicalDefect`
field: any one fixed linear map satisfying that field for every spectral
parameter would force all same-depth positive Duhamel defects to be equal.
This is a diagnostic implication, not a constructor for the intertwiner.

No Xi zero, admission condition, critical-line law, or RH theorem is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPDuhamelSourceCompatibilityK60A

open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerCollaredAPFaceDrivenK4
open NativeCanonicalEulerCollaredAPFaceDrivenK5
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeDuhamelFiniteCarrier
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCriticalStripDependency

noncomputable section

/-! ## The fixed theta source does not depend on the spectral parameter -/

/-- At a fixed natural cutoff radius, the theta kernel source carried by the
fused cutoff is independent of `(sigma,tau)`. -/
theorem canonicalFusedThetaSourceProfileNat_parameter_independent
    (sigma tau sigma' tau' : ℝ) (n : ℕ) :
    fusedThetaSourceProfile
        (canonicalFusedHodgeThetaCutoffNat sigma tau n) =
      fusedThetaSourceProfile
        (canonicalFusedHodgeThetaCutoffNat sigma' tau' n) := by
  rfl

/-- The complete collared source hierarchy generated from that fixed source
is therefore parameter-independent at every physical hierarchy depth. -/
theorem canonicalCollaredAPSourceProfileNat_parameter_independent
    (sigma tau sigma' tau' : ℝ) (n depth : ℕ) :
    canonicalCollaredAPSourceProfile
        (canonicalFusedHodgeThetaCutoffNat sigma tau n) depth =
      canonicalCollaredAPSourceProfile
        (canonicalFusedHodgeThetaCutoffNat sigma' tau' n) depth := by
  unfold canonicalCollaredAPSourceProfile
  rw [canonicalFusedThetaSourceProfileNat_parameter_independent]

/-- The canonical K4 parent/child hierarchy defect is likewise independent
of the spectral parameter at fixed cutoff and hierarchy depths. -/
theorem canonicalFaceDrivenSourceDefectNat_parameter_independent
    (sigma tau sigma' tau' : ℝ) (n depth : ℕ) :
    (canonicalFaceDrivenCollaredAPK4Current
        (canonicalFusedHodgeThetaCutoffNat sigma tau n)
        depth).sourceProfile =
      (canonicalFaceDrivenCollaredAPK4Current
        (canonicalFusedHodgeThetaCutoffNat sigma' tau' n)
        depth).sourceProfile := by
  change
    canonicalCollaredAPSourceProfile
          (canonicalFusedHodgeThetaCutoffNat sigma tau n) depth -
        canonicalCollaredAPSourceProfile
          (canonicalFusedHodgeThetaCutoffNat sigma tau n) (depth + 1) =
      canonicalCollaredAPSourceProfile
          (canonicalFusedHodgeThetaCutoffNat sigma' tau' n) depth -
        canonicalCollaredAPSourceProfile
          (canonicalFusedHodgeThetaCutoffNat sigma' tau' n) (depth + 1)
  rw [canonicalCollaredAPSourceProfileNat_parameter_independent
      sigma tau sigma' tau' n depth,
    canonicalCollaredAPSourceProfileNat_parameter_independent
      sigma tau sigma' tau' n (depth + 1)]

/-- The same independence statement in the exact K5 physical-kernel
packaging used by the draft intertwiner target. -/
theorem canonicalPhysicalKernelSourceDefectNat_parameter_independent
    (sigma tau sigma' tau' : ℝ) (n depth : ℕ) :
    (canonicalFaceDrivenPhysicalKernelState
        (canonicalFusedHodgeThetaCutoffNat sigma tau n)
        depth).current.sourceProfile =
      (canonicalFaceDrivenPhysicalKernelState
        (canonicalFusedHodgeThetaCutoffNat sigma' tau' n)
        depth).current.sourceProfile := by
  exact canonicalFaceDrivenSourceDefectNat_parameter_independent
    sigma tau sigma' tau' n depth

/-! ## The continuous target retains the spectral transport parameter -/

/-- In contrast with the fixed collared source, the finite Duhamel defect is
defined using the centered theta--Mellin multiplier of the same spectral
cutoff.  This is an exact definitional exposure of the load-bearing input;
it does not assume that two values of the resulting defect are unequal. -/
theorem canonicalDuhamelDefect_uses_centeredMellinMultiplier
    (sigma tau : ℝ) (n : ℕ) :
    canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n =
      fusedPositiveRoleTransportScaleDefect
        (canonicalFusedHodgeThetaCutoffNat sigma tau n)
        fusedCanonicalPhysicalScaleStep
        (fusedCanonicalPhysicalMellinMultiplier
          (canonicalFusedHodgeThetaCutoffNat sigma tau n)) := by
  rfl

/-- The norm of the multiplier exposed above is exactly the canonical
hierarchy multiplier at `(sigma,tau)`. -/
theorem norm_canonicalDuhamelCenteredMellinMultiplier
    (sigma tau : ℝ) (n : ℕ) :
    ‖fusedCanonicalPhysicalMellinMultiplier
        (canonicalFusedHodgeThetaCutoffNat sigma tau n)‖ =
      hierarchyMultiplier (sigma, tau) := by
  exact norm_fusedCanonicalPhysicalMellinMultiplier
    (canonicalFusedHodgeThetaCutoffNat sigma tau n)

/-! ## Isolation of the draft `canonicalDefect` obligation -/

/-- A fixed linear map satisfying the draft canonical-defect equation at
every parameter forces the positive Duhamel defect itself to be
parameter-independent at each finite depth.  This theorem makes the
load-bearing compatibility demand explicit without assuming or constructing
it. -/
theorem fixedMapCanonicalDefect_forces_parameter_independence
    (toLinearMap :
      CollaredAPSourceProfileState →ₗ[ℝ]
        PositiveThetaProfileOccurrenceHilbert 0)
    (hierarchyDepth : ℕ → ℕ)
    (canonicalDefect :
      ∀ sigma tau : ℝ, ∀ n : ℕ,
        toLinearMap
            (canonicalFaceDrivenPhysicalKernelState
              (canonicalFusedHodgeThetaCutoffNat sigma tau n)
              (hierarchyDepth n)).current.sourceProfile =
          canonicalFusedThetaDuhamelFinitePositiveScaleDefect
            sigma tau n)
    (sigma tau sigma' tau' : ℝ) (n : ℕ) :
    canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n =
      canonicalFusedThetaDuhamelFinitePositiveScaleDefect
        sigma' tau' n := by
  calc
    canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n =
        toLinearMap
          (canonicalFaceDrivenPhysicalKernelState
            (canonicalFusedHodgeThetaCutoffNat sigma tau n)
            (hierarchyDepth n)).current.sourceProfile :=
      (canonicalDefect sigma tau n).symm
    _ = toLinearMap
          (canonicalFaceDrivenPhysicalKernelState
            (canonicalFusedHodgeThetaCutoffNat sigma' tau' n)
            (hierarchyDepth n)).current.sourceProfile := by
      rw [canonicalPhysicalKernelSourceDefectNat_parameter_independent
        sigma tau sigma' tau' n (hierarchyDepth n)]
    _ = canonicalFusedThetaDuhamelFinitePositiveScaleDefect
          sigma' tau' n :=
      canonicalDefect sigma' tau' n

/-- Specialization to the currently declared draft bridge.  This is a
necessary consequence of an inhabitant, not an inhabitant and not a premise
used by the subsequent K6 construction. -/
theorem faceDrivenDuhamelTraceIntertwiner_forces_parameter_independence
    (bridge : FaceDrivenDuhamelTraceIntertwiner)
    (sigma tau sigma' tau' : ℝ) (n : ℕ) :
    canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n =
      canonicalFusedThetaDuhamelFinitePositiveScaleDefect
        sigma' tau' n := by
  exact fixedMapCanonicalDefect_forces_parameter_independence
    bridge.toLinearMap bridge.hierarchyDepth bridge.canonicalDefect
      sigma tau sigma' tau' n

/-- K6.0A certificate: only the fixed-source compatibility facts and the
logical consequence of the old draft target are bundled. -/
structure K60ASourceCompatibilityCertificate : Prop where
  fixedThetaSource :
    ∀ sigma tau sigma' tau' : ℝ, ∀ n : ℕ,
      fusedThetaSourceProfile
          (canonicalFusedHodgeThetaCutoffNat sigma tau n) =
        fusedThetaSourceProfile
          (canonicalFusedHodgeThetaCutoffNat sigma' tau' n)
  fixedCollaredHierarchy :
    ∀ sigma tau sigma' tau' : ℝ, ∀ n depth : ℕ,
      canonicalCollaredAPSourceProfile
          (canonicalFusedHodgeThetaCutoffNat sigma tau n) depth =
        canonicalCollaredAPSourceProfile
          (canonicalFusedHodgeThetaCutoffNat sigma' tau' n) depth
  draftBridgeForcesParameterRigidity :
    ∀ _bridge : FaceDrivenDuhamelTraceIntertwiner,
      ∀ sigma tau sigma' tau' : ℝ, ∀ n : ℕ,
        canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n =
          canonicalFusedThetaDuhamelFinitePositiveScaleDefect
            sigma' tau' n

theorem k60ASourceCompatibilityCertificate :
    K60ASourceCompatibilityCertificate where
  fixedThetaSource :=
    canonicalFusedThetaSourceProfileNat_parameter_independent
  fixedCollaredHierarchy :=
    canonicalCollaredAPSourceProfileNat_parameter_independent
  draftBridgeForcesParameterRigidity :=
    faceDrivenDuhamelTraceIntertwiner_forces_parameter_independence

end

end NativeCanonicalEulerCollaredAPDuhamelSourceCompatibilityK60A
end AnalyticEEP
end HatHull
end EEPRH
