import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelFiniteCarrier

/-!
# Fixed physical mixed trace for the finite Duhamel current

The physical two-ended Hat incidence operator was constructed independently
of the spectral parameter and is polymorphic in its Hilbert-valued current.
This file instantiates that fixed operator on the zero-free fused Duhamel
occurrence current.  It therefore completes the finite-operator and one-cell
parts of the Duhamel physical Stokes plan without adding a new incidence row
or an equality field to the carrier.

The resulting one-cell theorem is unconditional: the physical incidence Gram
energy is exactly the positive Duhamel interior energy plus the explicit
endpoint polarization.  The final section compares this full-profile
boundary energy with the independently constructed scalar Fold/return Green
pairing.  That comparison is left as an explicit residual; no Xi-zero,
passivity, critical-line, or RH statement is used to make it vanish.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeDuhamelPhysicalMixedTrace

open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeDuhamelFiniteCarrier
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeCanonicalEulerQECCPhysicalRoleScaleStokesBoundary
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP

noncomputable section

/-! ## The fixed operator on the zero-free canonical current -/

/-- The canonical finite current presented to the already authenticated
two-ended physical Hat incidence operator.  The operator is fixed; only the
current carries `(sigma,tau)` and the cutoff depth. -/
def canonicalFusedThetaDuhamelFinitePhysicalCurrent
    (sigma tau : ℝ) (n : ℕ) :
    PhysicalRoleScaleCurrent (PositiveThetaProfileOccurrenceHilbert 0) :=
  fusedPositiveRoleTransportIncidenceCurrent
    (canonicalFusedHodgeThetaCutoffNat sigma tau n)
    fusedCanonicalPhysicalScaleStep
    (fusedCanonicalPhysicalMellinMultiplier
      (canonicalFusedHodgeThetaCutoffNat sigma tau n))

/-- Initial mixed trace of the finite full-profile current. -/
def canonicalFusedThetaDuhamelFiniteInitialTrace
    (sigma tau : ℝ) (n : ℕ) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  physicalRoleScaleBoundaryOperator
    (canonicalFusedThetaDuhamelFinitePhysicalCurrent sigma tau n) .initial

/-- Terminal mixed trace.  It is the opposite traversal of the same physical
segment, not a second independently attached current. -/
def canonicalFusedThetaDuhamelFiniteTerminalTrace
    (sigma tau : ℝ) (n : ℕ) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  physicalRoleScaleBoundaryOperator
    (canonicalFusedThetaDuhamelFinitePhysicalCurrent sigma tau n) .terminal

/-- The initial physical trace is exactly the positive occurrence image of
the zero-free canonical scale defect. -/
theorem canonicalFusedThetaDuhamelFiniteInitialTrace_eq_scaleDefect
    (sigma tau : ℝ) (n : ℕ) :
    canonicalFusedThetaDuhamelFiniteInitialTrace sigma tau n =
      canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n := by
  unfold canonicalFusedThetaDuhamelFiniteInitialTrace
    canonicalFusedThetaDuhamelFinitePhysicalCurrent
    fusedPositiveRoleTransportIncidenceCurrent
    canonicalFusedThetaDuhamelFinitePositiveScaleDefect
    fusedPositiveRoleTransportScaleDefect
  rw [physicalRoleScaleBoundaryOperator_initial]
  rw [← positiveThetaProfileOccurrence_sub]
  rfl

/-- The terminal trace is the oppositely oriented copy of the same complete
defect. -/
theorem canonicalFusedThetaDuhamelFiniteTerminalTrace_eq_neg_scaleDefect
    (sigma tau : ℝ) (n : ℕ) :
    canonicalFusedThetaDuhamelFiniteTerminalTrace sigma tau n =
      -canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n := by
  unfold canonicalFusedThetaDuhamelFiniteTerminalTrace
    canonicalFusedThetaDuhamelFinitePhysicalCurrent
  rw [physicalRoleScaleBoundaryOperator_terminal]
  have hinitial :=
    canonicalFusedThetaDuhamelFiniteInitialTrace_eq_scaleDefect sigma tau n
  unfold canonicalFusedThetaDuhamelFiniteInitialTrace at hinitial
  rw [physicalRoleScaleBoundaryOperator_initial] at hinitial
  rw [← neg_sub]
  change -(
      canonicalFusedThetaDuhamelFinitePhysicalCurrent sigma tau n .scale -
        canonicalFusedThetaDuhamelFinitePhysicalCurrent sigma tau n
          .boundaryReturn) = _
  rw [hinitial]

/-! ## Unconditional one-cell Green--Gram identity -/

/-- Full-profile physical incidence energy of the canonical finite Duhamel
current. -/
def canonicalFusedThetaDuhamelFinitePhysicalEnergy
    (sigma tau : ℝ) (n : ℕ) : ℝ :=
  physicalRoleScaleIncidenceEnergy
    (canonicalFusedThetaDuhamelFinitePhysicalCurrent sigma tau n)

/-- The fixed physical operator measures exactly two copies of the complete
positive scale-defect norm. -/
theorem canonicalFusedThetaDuhamelFinitePhysicalEnergy_eq_two_norm_sq
    (sigma tau : ℝ) (n : ℕ) :
    canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau n =
      2 * ‖canonicalFusedThetaDuhamelFinitePositiveScaleDefect
        sigma tau n‖ ^ 2 := by
  unfold canonicalFusedThetaDuhamelFinitePhysicalEnergy
  rw [physicalRoleScaleIncidenceEnergy_eq]
  have htrace :=
    canonicalFusedThetaDuhamelFiniteInitialTrace_eq_scaleDefect sigma tau n
  unfold canonicalFusedThetaDuhamelFiniteInitialTrace at htrace
  rw [physicalRoleScaleBoundaryOperator_initial] at htrace
  rw [htrace]

/-- Exact finite one-cell mixed-trace identity.  It is valid at every
parameter before any Xi zero is inspected. -/
theorem canonicalFusedThetaDuhamelFinitePhysicalGreenIdentity
    (sigma tau : ℝ) (n : ℕ) :
    canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau n =
      canonicalFusedThetaDuhamelFinitePositiveBulkEnergy sigma tau n +
        canonicalFusedThetaDuhamelFinitePositiveEndpointError sigma tau n := by
  rw [canonicalFusedThetaDuhamelFinitePhysicalEnergy_eq_two_norm_sq]
  exact two_norm_sq_finitePositiveScaleDefect_eq_bulk_add_endpoint
    sigma tau n

theorem canonicalFusedThetaDuhamelFinitePhysicalEnergy_nonnegative
    (sigma tau : ℝ) (n : ℕ) :
    0 ≤ canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau n := by
  unfold canonicalFusedThetaDuhamelFinitePhysicalEnergy
  exact physicalRoleScaleIncidenceEnergy_nonnegative _

/-! ## Exact comparison with the scalar Fold/return boundary -/

/-- The sole remaining finite comparison after the fixed operator is
instantiated: scalar Fold/return Green flux minus the full-profile physical
incidence energy.  This definition contains no zero test. -/
def canonicalFusedThetaDuhamelBoundaryComparisonResidual
    (sigma tau : ℝ) (n : ℕ) : ℝ :=
  carrierPhysicalRoleScaleIncidenceGreenPairing
      (canonicalCarrier sigma tau) -
    canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau n

/-- At a native Xi zero, the earlier physical-Stokes residual is exactly the
new zero-free boundary-comparison residual.  Thus the finite Duhamel
operator and its one-cell identity account for every interior and endpoint
term; only the scalar/full-profile boundary crosswalk remains. -/
theorem canonicalFusedThetaDuhamelPhysicalStokesResidual_eq_boundaryComparison
    {sigma tau : ℝ} (n : ℕ) (hzero : nativeXiEEP sigma tau = 0) :
    canonicalFusedThetaDuhamelPhysicalStokesResidual n hzero =
      canonicalFusedThetaDuhamelBoundaryComparisonResidual sigma tau n := by
  unfold canonicalFusedThetaDuhamelPhysicalStokesResidual
    canonicalFusedThetaDuhamelBoundaryComparisonResidual
  rw [canonicalFusedThetaDuhamelFinitePhysicalGreenIdentity]
  rw [canonicalFusedThetaDuhamelFinitePositiveBulkEnergy_eq_old n hzero,
    canonicalFusedThetaDuhamelFinitePositiveEndpointError_eq_old n hzero]

/-- Closed certificate for the part of the mixed-trace plan that is now
fully constructed. -/
structure CanonicalFusedThetaDuhamelFiniteMixedTraceCertificate : Prop where
  initialTrace :
    ∀ sigma tau n,
      canonicalFusedThetaDuhamelFiniteInitialTrace sigma tau n =
        canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n
  terminalTrace :
    ∀ sigma tau n,
      canonicalFusedThetaDuhamelFiniteTerminalTrace sigma tau n =
        -canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n
  finiteGreen :
    ∀ sigma tau n,
      canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau n =
        canonicalFusedThetaDuhamelFinitePositiveBulkEnergy sigma tau n +
          canonicalFusedThetaDuhamelFinitePositiveEndpointError sigma tau n
  positive :
    ∀ sigma tau n,
      0 ≤ canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau n

theorem canonicalFusedThetaDuhamelFiniteMixedTraceCertificate :
    CanonicalFusedThetaDuhamelFiniteMixedTraceCertificate where
  initialTrace := canonicalFusedThetaDuhamelFiniteInitialTrace_eq_scaleDefect
  terminalTrace :=
    canonicalFusedThetaDuhamelFiniteTerminalTrace_eq_neg_scaleDefect
  finiteGreen := canonicalFusedThetaDuhamelFinitePhysicalGreenIdentity
  positive := canonicalFusedThetaDuhamelFinitePhysicalEnergy_nonnegative

end

end NativeCanonicalEulerFusedHodgeDuhamelPhysicalMixedTrace
end AnalyticEEP
end HatHull
end EEPRH
