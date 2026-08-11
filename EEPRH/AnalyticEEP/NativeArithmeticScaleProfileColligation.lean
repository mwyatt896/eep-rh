import EEPRH.AnalyticEEP.NativeArithmeticScaleIncidenceCell
import EEPRH.AnalyticEEP.NativeThetaProfileOccurrenceScaleAction

/-!
# Full-profile colligation of the arithmetic--scale incidence cell

The native sixth-root residual cell is realized on the complete continuous
theta/CAP profile before any Mellin readout.  Each legal child occurrence is
twisted by the unit complex sixth-root determined by its authenticated
orientation and the residual arithmetic degree.  The twist is unitary, so
the resulting role-dependent occurrence lift is an isometry.

Coarsening is still the fixed PF/Hat adjoint `P_n`.  Its orthogonal
complement is therefore a genuine positive reservoir.  Unlike the old
constant occurrence lift, the collar and boundary lifts can occupy that
reservoir because their residual degrees are nonzero.

No spectral parameter enters the connection.  A parameter may enter only a
profile later supplied as input.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeArithmeticScaleProfileColligation

open scoped BigOperators
open NativeArithmeticScaleIncidenceCell
open NativeEEPRoleLabelledHyperseam
open NativeEulerCAPOccurrencePorts
open NativeContinuousThetaCAPHilbertCarrier
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSynthesis
open NativeThetaProfileLogShift
open NativeThetaProfileOccurrenceScaleAction

noncomputable section

/-! ## Analytic realization of the authenticated residual character -/

/-- Positive-orientation complex sixth root. -/
def complexCAPSixthRoot : ℂ :=
  Complex.exp (Complex.I * (Real.pi / 3 : ℂ))

@[simp] theorem norm_complexCAPSixthRoot :
    ‖complexCAPSixthRoot‖ = 1 := by
  unfold complexCAPSixthRoot
  rw [Complex.norm_exp]
  simp

/-- Complex realization of the residual role/occurrence phase. -/
def complexArithmeticScaleResidualCharacter
    (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (occurrence : NativeEulerCAPOccurrencePorts.CAPOccurrence) : ℂ :=
  complexCAPSixthRoot ^
    (eepRoleResidualScaleDegree role * occurrence.orientation.1)

@[simp] theorem norm_complexArithmeticScaleResidualCharacter
    (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (occurrence : NativeEulerCAPOccurrencePorts.CAPOccurrence) :
    ‖complexArithmeticScaleResidualCharacter role occurrence‖ = 1 := by
  unfold complexArithmeticScaleResidualCharacter
  rw [norm_pow, norm_complexCAPSixthRoot, one_pow]

/-- Child occurrence represented by one depth-indexed legal refinement. -/
def terminalCAPOccurrence
    (depth : ℕ)
    (next : hierarchySystem.LegalPatch depth.succ.succ) :
    NativeEulerCAPOccurrencePorts.CAPOccurrence :=
  Sigma.mk (terminalParent (legalPatchSuccEquiv depth next).1.1)
    (legalPatchSuccEquiv depth next).2

/-! ## The fixed role-dependent occurrence isometry -/

/-- Residual role twist of the ordinary normalized Hat occurrence lift. -/
def thetaProfileArithmeticScaleOccurrenceLiftLinear
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole) :
    ThetaProfileParentHilbert depth →ₗ[ℂ]
      ThetaProfileOccurrenceHilbert depth where
  toFun state :=
    WithLp.toLp 2 fun next =>
      complexArithmeticScaleResidualCharacter role
          (terminalCAPOccurrence depth next) •
        thetaProfileOccurrenceW depth state next
  map_add' left right := by
    apply PiLp.ext
    intro next
    simp [smul_add]
  map_smul' scalar state := by
    apply PiLp.ext
    intro next
    simp [smul_smul, mul_comm]

set_option maxHeartbeats 1000000 in
/-- The mixed occurrence lift preserves the full positive profile norm. -/
theorem norm_thetaProfileArithmeticScaleOccurrenceLiftLinear
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (state : ThetaProfileParentHilbert depth) :
    ‖thetaProfileArithmeticScaleOccurrenceLiftLinear depth role state‖ =
      ‖state‖ := by
  have htwist :
      ‖thetaProfileArithmeticScaleOccurrenceLiftLinear depth role state‖ ^ 2 =
        ‖thetaProfileOccurrenceW depth state‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro next _
    change
      ‖complexArithmeticScaleResidualCharacter role
          (terminalCAPOccurrence depth next) •
          thetaProfileOccurrenceW depth state next‖ ^ 2 =
        ‖thetaProfileOccurrenceW depth state next‖ ^ 2
    rw [norm_smul,
      norm_complexArithmeticScaleResidualCharacter, one_mul]
  have hnormW := norm_thetaProfileOccurrenceW depth state
  have hsquare :
      ‖thetaProfileArithmeticScaleOccurrenceLiftLinear depth role state‖ ^ 2 =
        ‖state‖ ^ 2 := htwist.trans (congrArg (fun value : ℝ => value ^ 2) hnormW)
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · nlinarith [norm_nonneg
        (thetaProfileArithmeticScaleOccurrenceLiftLinear depth role state),
      norm_nonneg state]

/-- Bundled parameter-independent arithmetic--scale occurrence isometry. -/
def thetaProfileArithmeticScaleOccurrenceLift
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole) :
    ThetaProfileParentHilbert depth →ₗᵢ[ℂ]
      ThetaProfileOccurrenceHilbert depth :=
  LinearIsometry.mk
    (thetaProfileArithmeticScaleOccurrenceLiftLinear depth role)
    (norm_thetaProfileArithmeticScaleOccurrenceLiftLinear depth role)

/-- Parent-scale visible output of the fixed mixed lift. -/
def thetaProfileArithmeticScaleVisibleParent
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (state : ThetaProfileParentHilbert depth) :
    ThetaProfileParentHilbert depth :=
  thetaProfileOccurrenceP depth
    (thetaProfileArithmeticScaleOccurrenceLift depth role state)

/-- Orthogonal arithmetic--scale reservoir left after ordinary Hat
coarsening. -/
def thetaProfileArithmeticScaleReservoir
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (state : ThetaProfileParentHilbert depth) :
    ThetaProfileOccurrenceHilbert depth :=
  thetaProfileOccurrenceDetail depth
    (thetaProfileArithmeticScaleOccurrenceLift depth role state)

/-- Exact fixed positive colligation ledger. -/
theorem thetaProfileArithmeticScale_energyLedger
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (state : ThetaProfileParentHilbert depth) :
    ‖state‖ ^ 2 =
      ‖thetaProfileArithmeticScaleVisibleParent depth role state‖ ^ 2 +
        ‖thetaProfileArithmeticScaleReservoir depth role state‖ ^ 2 := by
  have henergy := thetaProfileOccurrence_energy depth
    (thetaProfileArithmeticScaleOccurrenceLift depth role state)
  have hvis :
      ‖thetaProfileOccurrenceVisible depth
          (thetaProfileArithmeticScaleOccurrenceLift depth role state)‖ =
        ‖thetaProfileArithmeticScaleVisibleParent depth role state‖ := by
    unfold thetaProfileOccurrenceVisible
      thetaProfileArithmeticScaleVisibleParent thetaProfileOccurrenceWCLM
    exact (thetaProfileOccurrenceW depth).norm_map _
  rw [(thetaProfileArithmeticScaleOccurrenceLift depth role).norm_map,
    hvis] at henergy
  exact henergy

/-! ## Compatibility with full logarithmic-scale motion -/

/-- The mixed lift commutes with the fixed full-profile logarithmic shift. -/
theorem thetaProfileArithmeticScaleOccurrenceLift_logShift
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole) (a : ℝ)
    (state : ThetaProfileParentHilbert depth) :
    thetaProfileArithmeticScaleOccurrenceLift depth role
        (thetaProfileHatLogShiftEquiv depth a state) =
      thetaProfileHatLogShiftEquiv depth.succ a
        (thetaProfileArithmeticScaleOccurrenceLift depth role state) := by
  apply PiLp.ext
  intro next
  change
    complexArithmeticScaleResidualCharacter role
        (terminalCAPOccurrence depth next) •
      thetaProfileOccurrenceW depth
          (thetaProfileHatLogShiftEquiv depth a state) next =
    thetaProfileLogShift a
      (complexArithmeticScaleResidualCharacter role
          (terminalCAPOccurrence depth next) •
        thetaProfileOccurrenceW depth state next)
  rw [thetaProfileOccurrenceW_logShift]
  change
    complexArithmeticScaleResidualCharacter role
        (terminalCAPOccurrence depth next) •
      thetaProfileLogShift a
        (thetaProfileOccurrenceW depth state next) = _
  exact (thetaProfileLogShift a).map_smul _ _ |>.symm

/-- Parent discrepancy between full logarithmic translation and a later
scalar readout multiplier. -/
def thetaProfileArithmeticScaleParentDefect
    (depth : ℕ) (a : ℝ) (scalar : ℂ)
    (state : ThetaProfileParentHilbert depth) :
    ThetaProfileParentHilbert depth :=
  thetaProfileHatLogShiftEquiv depth a state - scalar • state

/-- The mixed occurrence discrepancy is obtained by applying the fixed
role-dependent lift to the complete parent discrepancy. -/
def thetaProfileArithmeticScaleOccurrenceDefect
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (a : ℝ) (scalar : ℂ)
    (state : ThetaProfileParentHilbert depth) :
    ThetaProfileOccurrenceHilbert depth :=
  thetaProfileArithmeticScaleOccurrenceLift depth role
    (thetaProfileArithmeticScaleParentDefect depth a scalar state)

/-- Exact occurrence-level form of the scale defect. -/
theorem thetaProfileArithmeticScaleOccurrenceDefect_eq
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (a : ℝ) (scalar : ℂ)
    (state : ThetaProfileParentHilbert depth) :
    thetaProfileArithmeticScaleOccurrenceDefect
        depth role a scalar state =
      thetaProfileHatLogShiftEquiv depth.succ a
          (thetaProfileArithmeticScaleOccurrenceLift depth role state) -
        scalar •
          thetaProfileArithmeticScaleOccurrenceLift depth role state := by
  unfold thetaProfileArithmeticScaleOccurrenceDefect
    thetaProfileArithmeticScaleParentDefect
  rw [map_sub, map_smul,
    thetaProfileArithmeticScaleOccurrenceLift_logShift]

/-- The desired mismatch is now routed through a genuine positive side
channel.  This identity is unconditional and finite-depth. -/
theorem thetaProfileArithmeticScaleDefect_energyLedger
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (a : ℝ) (scalar : ℂ)
    (state : ThetaProfileParentHilbert depth) :
    ‖thetaProfileArithmeticScaleParentDefect depth a scalar state‖ ^ 2 =
      ‖thetaProfileArithmeticScaleVisibleParent depth role
          (thetaProfileArithmeticScaleParentDefect depth a scalar state)‖ ^ 2 +
        ‖thetaProfileArithmeticScaleReservoir depth role
          (thetaProfileArithmeticScaleParentDefect depth a scalar state)‖ ^ 2 :=
  thetaProfileArithmeticScale_energyLedger depth role _

/-- The three degree-one source roles reduce to the old constant occurrence
lift; their residual scale degree is zero. -/
theorem thetaProfileArithmeticScaleOccurrenceLift_sourceRole
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (hrole : eepRoleResidualScaleDegree role = 0)
    (state : ThetaProfileParentHilbert depth) :
    thetaProfileArithmeticScaleOccurrenceLift depth role state =
      thetaProfileOccurrenceW depth state := by
  apply PiLp.ext
  intro next
  change
    complexArithmeticScaleResidualCharacter role
        (terminalCAPOccurrence depth next) •
      thetaProfileOccurrenceW depth state next =
        thetaProfileOccurrenceW depth state next
  simp [complexArithmeticScaleResidualCharacter, hrole]

/-- Degree-one source roles carry no new scale reservoir: after the public
occurrence phase is removed, they are exactly ordinary legal Hat
refinements.  The new channel is therefore genuinely confined to the Fold
output roles (collar and boundary). -/
theorem thetaProfileArithmeticScaleReservoir_sourceRole
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (hrole : eepRoleResidualScaleDegree role = 0)
    (state : ThetaProfileParentHilbert depth) :
    thetaProfileArithmeticScaleReservoir depth role state = 0 := by
  unfold thetaProfileArithmeticScaleReservoir
  rw [thetaProfileArithmeticScaleOccurrenceLift_sourceRole
    depth role hrole state]
  exact thetaProfileOccurrenceDetail_refined depth state

end

end NativeArithmeticScaleProfileColligation
end AnalyticEEP
end HatHull
end EEPRH
