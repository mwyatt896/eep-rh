import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeRoleTransport

/-!
# Green audit for the fused role transport

The fixed occurrence-wise role transport closes the missing typed commuting
square between the collar and boundary fibres.  This file computes the
resulting scale defect before coarsening.

The calculation is deliberately exact.  Transporting the collar current to
the boundary role and then comparing it with the logarithmically shifted
boundary current gives precisely the ordinary boundary-role occurrence lift
of the parent scale defect.  Hence its positive energy is the parent-defect
energy and is independent of the role label.

This is the required lossless/intertwining bridge, but it is also a kill
gate: a unitary change of role gauge cannot by itself create the missing
source-to-normal Green cross term.  No Xi zero, sign, admission,
critical-line, or RH premise occurs below.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeRoleTransportGreenAudit

open NativeArithmeticScaleProfileColligation
open NativeCanonicalEulerFusedHodgeArithmeticScaleOccurrence
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeEEPRoleLabelledHyperseam
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeThetaProfileLogShift
open NativeThetaProfileOccurrenceScaleAction

noncomputable section

/-! ## The exact transported scale defect -/

/-- Shift the boundary-role current through logarithmic scale and compare it
with the collar current after the fixed role transport. -/
def fusedRoleTransportScaleDefect
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (a : ℝ) (scalar : ℂ) : ThetaProfileOccurrenceHilbert depth :=
  thetaProfileHatLogShiftEquiv depth.succ a
      (fusedArithmeticScaleOccurrence cutoff depth .boundary) -
    scalar •
      thetaProfileArithmeticScaleRoleTransport depth .collar .boundary
        (fusedArithmeticScaleOccurrence cutoff depth .collar)

/-- After the typed collar-to-boundary transport, the cross-role defect is
exactly the boundary occurrence lift of the full parent scale defect. -/
theorem fusedRoleTransportScaleDefect_eq_boundaryOccurrenceDefect
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (a : ℝ) (scalar : ℂ) :
    fusedRoleTransportScaleDefect cutoff depth a scalar =
      thetaProfileArithmeticScaleOccurrenceDefect
        depth .boundary a scalar
          (fusedArithmeticScaleProfileState cutoff depth) := by
  unfold fusedRoleTransportScaleDefect
  rw [← fusedBoundaryOccurrence_eq_roleTransport_collar]
  exact (thetaProfileArithmeticScaleOccurrenceDefect_eq
    depth .boundary a scalar
      (fusedArithmeticScaleProfileState cutoff depth)).symm

/-- The transported defect preserves the complete parent-defect norm. -/
theorem norm_fusedRoleTransportScaleDefect
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (a : ℝ) (scalar : ℂ) :
    ‖fusedRoleTransportScaleDefect cutoff depth a scalar‖ =
      ‖thetaProfileArithmeticScaleParentDefect depth a scalar
          (fusedArithmeticScaleProfileState cutoff depth)‖ := by
  rw [fusedRoleTransportScaleDefect_eq_boundaryOccurrenceDefect]
  unfold thetaProfileArithmeticScaleOccurrenceDefect
  exact (thetaProfileArithmeticScaleOccurrenceLift
    depth .boundary).norm_map _

/-- Positive energy of the full transported occurrence defect. -/
def fusedRoleTransportScaleDefectEnergy
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (a : ℝ) (scalar : ℂ) : ℝ :=
  ‖fusedRoleTransportScaleDefect cutoff depth a scalar‖ ^ 2

theorem fusedRoleTransportScaleDefectEnergy_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (a : ℝ) (scalar : ℂ) :
    0 ≤ fusedRoleTransportScaleDefectEnergy cutoff depth a scalar := by
  unfold fusedRoleTransportScaleDefectEnergy
  positivity

/-- The positive energy is exactly the uncoloured parent scale-defect
energy.  Thus the fixed role connection is a genuine typed isometry, not an
additional source-to-normal metric law. -/
theorem fusedRoleTransportScaleDefectEnergy_eq_parent
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (a : ℝ) (scalar : ℂ) :
    fusedRoleTransportScaleDefectEnergy cutoff depth a scalar =
      ‖thetaProfileArithmeticScaleParentDefect depth a scalar
          (fusedArithmeticScaleProfileState cutoff depth)‖ ^ 2 := by
  unfold fusedRoleTransportScaleDefectEnergy
  rw [norm_fusedRoleTransportScaleDefect]

/-! ## Constructive audit certificate -/

structure FusedHodgeRoleTransportGreenAuditCertificate : Prop where
  exactDefect :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
      (a : ℝ) (scalar : ℂ),
      fusedRoleTransportScaleDefect cutoff depth a scalar =
        thetaProfileArithmeticScaleOccurrenceDefect
          depth .boundary a scalar
            (fusedArithmeticScaleProfileState cutoff depth)
  positiveEnergy :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
      (a : ℝ) (scalar : ℂ),
      0 ≤ fusedRoleTransportScaleDefectEnergy cutoff depth a scalar
  noExtraMetricTerm :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
      (a : ℝ) (scalar : ℂ),
      fusedRoleTransportScaleDefectEnergy cutoff depth a scalar =
        ‖thetaProfileArithmeticScaleParentDefect depth a scalar
            (fusedArithmeticScaleProfileState cutoff depth)‖ ^ 2

theorem fusedHodgeRoleTransportGreenAuditCertificate :
    FusedHodgeRoleTransportGreenAuditCertificate where
  exactDefect := fusedRoleTransportScaleDefect_eq_boundaryOccurrenceDefect
  positiveEnergy := fusedRoleTransportScaleDefectEnergy_nonnegative
  noExtraMetricTerm := fusedRoleTransportScaleDefectEnergy_eq_parent

end

end NativeCanonicalEulerFusedHodgeRoleTransportGreenAudit
end AnalyticEEP
end HatHull
end EEPRH
