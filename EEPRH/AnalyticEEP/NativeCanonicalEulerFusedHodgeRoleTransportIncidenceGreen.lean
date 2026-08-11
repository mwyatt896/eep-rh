import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeRoleTransportGreenAudit
import EEPRH.AnalyticEEP.NativeCanonicalEulerQECCPhysicalRoleScaleIncidence

/-!
# Physical incidence Gram block for the fused role transport

This file performs the next finite H4 calculation.  The complete shifted
boundary occurrence and the transported collar occurrence are placed on the
two opposite traversals of the authenticated QECC H-panel segment.  Applying
the already derived physical endpoint incidence gives the transported scale
defect at the initial endpoint and its negative at the terminal endpoint.

Consequently the physical two-endpoint Gram energy is exactly twice the
positive parent scale-defect energy.  This is a genuine finite incidence
calculation on the corrected fused carrier.  It also records its exact
boundary: the block contains no affine Euler--theta source term.  The next
step must couple that retained source to this normal row; it cannot be
obtained by relabelling the two role fibres.

No Xi zero, sign, admission, critical-line, or RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeRoleTransportIncidenceGreen

open NativeArithmeticScaleProfileColligation
open NativeCanonicalEulerFusedHodgeArithmeticScaleOccurrence
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerFusedHodgeRoleTransportGreenAudit
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeEEPRoleLabelledHyperseam
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeThetaProfileOccurrenceScaleAction

noncomputable section

/-! ## One full-state current on the authenticated physical segment -/

/-- The scale traversal is the shifted boundary-role occurrence.  The
opposite traversal is the collar occurrence after the fixed role transport
and scalar scale readout. -/
def fusedRoleTransportIncidenceCurrent
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (a : ℝ) (scalar : ℂ) :
    PhysicalRoleScaleCurrent (ThetaProfileOccurrenceHilbert depth)
  | .scale =>
      thetaProfileHatLogShiftEquiv depth.succ a
        (fusedArithmeticScaleOccurrence cutoff depth .boundary)
  | .boundaryReturn =>
      scalar •
        thetaProfileArithmeticScaleRoleTransport depth .collar .boundary
          (fusedArithmeticScaleOccurrence cutoff depth .collar)

/-- The initial physical endpoint reads exactly the transported scale
defect. -/
theorem fusedRoleTransportBoundary_initial
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleBoundaryOperator
        (fusedRoleTransportIncidenceCurrent cutoff depth a scalar) .initial =
      fusedRoleTransportScaleDefect cutoff depth a scalar := by
  rw [physicalRoleScaleBoundaryOperator_initial]
  rfl

/-- The terminal endpoint carries the opposite orientation of the same
full-state defect. -/
theorem fusedRoleTransportBoundary_terminal
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleBoundaryOperator
        (fusedRoleTransportIncidenceCurrent cutoff depth a scalar) .terminal =
      -(fusedRoleTransportScaleDefect cutoff depth a scalar) := by
  rw [physicalRoleScaleBoundaryOperator_terminal]
  unfold fusedRoleTransportScaleDefect
    fusedRoleTransportIncidenceCurrent
  abel

/-! ## Exact finite Gram computation -/

/-- The authenticated two-endpoint incidence energy is twice the norm square
of the complete transported scale defect. -/
theorem physicalIncidenceEnergy_fusedRoleTransport_eq
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleIncidenceEnergy
        (fusedRoleTransportIncidenceCurrent cutoff depth a scalar) =
      2 * ‖fusedRoleTransportScaleDefect cutoff depth a scalar‖ ^ 2 := by
  rw [physicalRoleScaleIncidenceEnergy_eq]
  rfl

/-- Normal form of the complete calculation: physical incidence and role
transport preserve exactly the parent scale-defect energy. -/
theorem physicalIncidenceEnergy_fusedRoleTransport_eq_parent
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleIncidenceEnergy
        (fusedRoleTransportIncidenceCurrent cutoff depth a scalar) =
      2 * ‖thetaProfileArithmeticScaleParentDefect depth a scalar
          (fusedArithmeticScaleProfileState cutoff depth)‖ ^ 2 := by
  rw [physicalIncidenceEnergy_fusedRoleTransport_eq,
    norm_fusedRoleTransportScaleDefect]

theorem physicalIncidenceEnergy_fusedRoleTransport_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (a : ℝ) (scalar : ℂ) :
    0 ≤ physicalRoleScaleIncidenceEnergy
      (fusedRoleTransportIncidenceCurrent cutoff depth a scalar) := by
  exact physicalRoleScaleIncidenceEnergy_nonnegative _

/-! ## Constructive finite certificate -/

structure FusedHodgeRoleTransportIncidenceGreenCertificate : Prop where
  initialTrace :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
      (a : ℝ) (scalar : ℂ),
      physicalRoleScaleBoundaryOperator
          (fusedRoleTransportIncidenceCurrent cutoff depth a scalar) .initial =
        fusedRoleTransportScaleDefect cutoff depth a scalar
  terminalTrace :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
      (a : ℝ) (scalar : ℂ),
      physicalRoleScaleBoundaryOperator
          (fusedRoleTransportIncidenceCurrent cutoff depth a scalar) .terminal =
        -(fusedRoleTransportScaleDefect cutoff depth a scalar)
  gramNormalForm :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
      (a : ℝ) (scalar : ℂ),
      physicalRoleScaleIncidenceEnergy
          (fusedRoleTransportIncidenceCurrent cutoff depth a scalar) =
        2 * ‖thetaProfileArithmeticScaleParentDefect depth a scalar
            (fusedArithmeticScaleProfileState cutoff depth)‖ ^ 2
  gramPositive :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
      (a : ℝ) (scalar : ℂ),
      0 ≤ physicalRoleScaleIncidenceEnergy
        (fusedRoleTransportIncidenceCurrent cutoff depth a scalar)

theorem fusedHodgeRoleTransportIncidenceGreenCertificate :
    FusedHodgeRoleTransportIncidenceGreenCertificate where
  initialTrace := fusedRoleTransportBoundary_initial
  terminalTrace := fusedRoleTransportBoundary_terminal
  gramNormalForm := physicalIncidenceEnergy_fusedRoleTransport_eq_parent
  gramPositive := physicalIncidenceEnergy_fusedRoleTransport_nonnegative

end

end NativeCanonicalEulerFusedHodgeRoleTransportIncidenceGreen
end AnalyticEEP
end HatHull
end EEPRH
