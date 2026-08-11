import EEPRH.AnalyticEEP.NativeArithmeticScaleProfileColligation
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeProfileNormal

/-!
# Arithmetic--scale occurrence colligation on the fused Euler/Hat carrier

The parameter-independent arithmetic--scale occurrence operator already
exists on the complete profile-valued Hat hierarchy.  This file performs the
missing carrier unification: its input is now derived from one
`FusedHodgeThetaCutoff`, whose record also retains the normalized Euler
source, physical phase-5 QECC seam, AP boundary, hierarchy Green calculus,
and analytic completion data.

The construction happens before coarsening and before any Mellin or Xi
readout.  Source roles use the ordinary occurrence lift, while the collar
and boundary roles retain different authenticated residual CAP phases.  The
resulting visible/detail split is positive, commutes with logarithmic-scale
motion, and is therefore a valid non-block-diagonal H4 candidate.

No Xi zero, sign, admission, critical-line, or RH premise occurs here.  In
particular, this file does not identify the positive occurrence reservoir
with the physical terminal Green flux.  That comparison is the next finite
Stokes gate.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeArithmeticScaleOccurrence

open NativeArithmeticScaleIncidenceCell
open NativeArithmeticScaleProfileColligation
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeEEPRoleLabelledHyperseam
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSynthesis
open NativeThetaProfileOccurrenceScaleAction

noncomputable section

/-! ## Same-cutoff full-profile state -/

/-- The complete theta-energy profile of one fused cutoff, retained at an
arbitrary authenticated Hat depth. -/
def fusedArithmeticScaleProfileState
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ) :
    ThetaProfileParentHilbert depth :=
  thetaProfileHatJ depth (fusedThetaEnergyProfile cutoff)

@[simp] theorem fusedArithmeticScaleProfileState_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    fusedArithmeticScaleProfileState cutoff 0 =
      fusedThetaProfileHatState cutoff :=
  rfl

/-- The fused profile tower refines coherently before any role-dependent
occurrence twist is applied. -/
theorem fusedArithmeticScaleProfileState_succ
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ) :
    thetaProfileOccurrenceW depth
        (fusedArithmeticScaleProfileState cutoff depth) =
      fusedArithmeticScaleProfileState cutoff depth.succ := by
  exact thetaProfileHatRefine_J depth (fusedThetaEnergyProfile cutoff)

/-! ## Fixed cross-role occurrence routing -/

/-- Apply the fixed arithmetic--scale occurrence isometry to the complete
profile carried by the same fused cutoff. -/
def fusedArithmeticScaleOccurrence
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (role : EEPPortRole) : ThetaProfileOccurrenceHilbert depth :=
  thetaProfileArithmeticScaleOccurrenceLift depth role
    (fusedArithmeticScaleProfileState cutoff depth)

/-- Visible parent output of the fused occurrence colligation. -/
def fusedArithmeticScaleVisibleParent
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (role : EEPPortRole) : ThetaProfileParentHilbert depth :=
  thetaProfileArithmeticScaleVisibleParent depth role
    (fusedArithmeticScaleProfileState cutoff depth)

/-- Orthogonal role/scale reservoir of the fused occurrence colligation. -/
def fusedArithmeticScaleReservoir
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (role : EEPPortRole) : ThetaProfileOccurrenceHilbert depth :=
  thetaProfileArithmeticScaleReservoir depth role
    (fusedArithmeticScaleProfileState cutoff depth)

/-- The role-dependent occurrence operator is lossless on the exact fused
state. -/
theorem fusedArithmeticScaleOccurrence_norm
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (role : EEPPortRole) :
    ‖fusedArithmeticScaleOccurrence cutoff depth role‖ =
      ‖fusedArithmeticScaleProfileState cutoff depth‖ := by
  exact (thetaProfileArithmeticScaleOccurrenceLift depth role).norm_map _

/-- Exact positive finite energy ledger on the fused carrier. -/
theorem fusedArithmeticScale_energyLedger
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (role : EEPPortRole) :
    ‖fusedArithmeticScaleProfileState cutoff depth‖ ^ 2 =
      ‖fusedArithmeticScaleVisibleParent cutoff depth role‖ ^ 2 +
        ‖fusedArithmeticScaleReservoir cutoff depth role‖ ^ 2 := by
  exact thetaProfileArithmeticScale_energyLedger depth role _

/-- The reservoir energy is a genuine nonnegative Hilbert quantity. -/
theorem fusedArithmeticScaleReservoir_energy_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (role : EEPPortRole) :
    0 ≤ ‖fusedArithmeticScaleReservoir cutoff depth role‖ ^ 2 := by
  positivity

/-! ## It is not the old block-diagonal source channel -/

/-- Source roles have residual scale degree zero and therefore reduce to the
ordinary coherent occurrence lift. -/
theorem fusedArithmeticScaleOccurrence_sourceRole
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (role : EEPPortRole)
    (hrole : eepRoleResidualScaleDegree role = 0) :
    fusedArithmeticScaleOccurrence cutoff depth role =
      thetaProfileOccurrenceW depth
        (fusedArithmeticScaleProfileState cutoff depth) := by
  exact thetaProfileArithmeticScaleOccurrenceLift_sourceRole
    depth role hrole _

/-- Consequently source roles carry no new occurrence reservoir.  Any H4
contribution of this fixed operator is confined to the Fold output roles. -/
theorem fusedArithmeticScaleReservoir_sourceRole
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (role : EEPPortRole)
    (hrole : eepRoleResidualScaleDegree role = 0) :
    fusedArithmeticScaleReservoir cutoff depth role = 0 := by
  exact thetaProfileArithmeticScaleReservoir_sourceRole
    depth role hrole _

/-- Collar routing uses residual degree one. -/
theorem fusedArithmeticScaleOccurrence_collar
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ) :
    fusedArithmeticScaleOccurrence cutoff depth .collar =
      thetaProfileArithmeticScaleOccurrenceLift depth .collar
        (fusedArithmeticScaleProfileState cutoff depth) :=
  rfl

/-- Boundary routing uses residual degree two. -/
theorem fusedArithmeticScaleOccurrence_boundary
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ) :
    fusedArithmeticScaleOccurrence cutoff depth .boundary =
      thetaProfileArithmeticScaleOccurrenceLift depth .boundary
        (fusedArithmeticScaleProfileState cutoff depth) :=
  rfl

/-! ## Full logarithmic-scale covariance -/

/-- The fixed role-dependent operator commutes with logarithmic translation
of the entire multichannel profile. -/
theorem fusedArithmeticScaleOccurrence_logShift
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ)
    (role : EEPPortRole) (a : ℝ) :
    thetaProfileArithmeticScaleOccurrenceLift depth role
        (thetaProfileHatLogShiftEquiv depth a
          (fusedArithmeticScaleProfileState cutoff depth)) =
      thetaProfileHatLogShiftEquiv depth.succ a
        (fusedArithmeticScaleOccurrence cutoff depth role) := by
  exact thetaProfileArithmeticScaleOccurrenceLift_logShift
    depth role a _

/-! ## The exact next physical Stokes interface -/

/-- Difference between the two Fold-output occurrence currents.  It retains
the complete profile and authenticated occurrence address. -/
def fusedCollarBoundaryOccurrenceDifference
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ) :
    ThetaProfileOccurrenceHilbert depth :=
  fusedArithmeticScaleOccurrence cutoff depth .boundary -
    fusedArithmeticScaleOccurrence cutoff depth .collar

/-- Positive cross-role occurrence energy available before coarsening. -/
def fusedCollarBoundaryOccurrenceEnergy
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ) : ℝ :=
  ‖fusedCollarBoundaryOccurrenceDifference cutoff depth‖ ^ 2

theorem fusedCollarBoundaryOccurrenceEnergy_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ) :
    0 ≤ fusedCollarBoundaryOccurrenceEnergy cutoff depth := by
  unfold fusedCollarBoundaryOccurrenceEnergy
  positivity

/-- Constructive checkpoint for the new H4 branch.  It records only facts
already derived from the fused cutoff and fixed occurrence operator. -/
structure FusedArithmeticScaleOccurrenceCertificate : Prop where
  lossless :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (depth : ℕ) (role : EEPPortRole),
      ‖fusedArithmeticScaleProfileState cutoff depth‖ ^ 2 =
        ‖fusedArithmeticScaleVisibleParent cutoff depth role‖ ^ 2 +
          ‖fusedArithmeticScaleReservoir cutoff depth role‖ ^ 2
  sourceReservoirZero :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (depth : ℕ) (role : EEPPortRole),
      eepRoleResidualScaleDegree role = 0 →
        fusedArithmeticScaleReservoir cutoff depth role = 0
  crossRoleEnergyPositive :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (depth : ℕ),
      0 ≤ fusedCollarBoundaryOccurrenceEnergy cutoff depth

theorem fusedArithmeticScaleOccurrenceCertificate :
    FusedArithmeticScaleOccurrenceCertificate where
  lossless := fusedArithmeticScale_energyLedger
  sourceReservoirZero := fusedArithmeticScaleReservoir_sourceRole
  crossRoleEnergyPositive := fusedCollarBoundaryOccurrenceEnergy_nonnegative

end

end NativeCanonicalEulerFusedHodgeArithmeticScaleOccurrence
end AnalyticEEP
end HatHull
end EEPRH
