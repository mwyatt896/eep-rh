import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection

/-!
# Fixed role transport on the fused Euler/Hat occurrence carrier

The collar and boundary occurrence lifts live on the same authenticated Hat
occurrences but carry different residual arithmetic--scale characters.  This
file constructs the missing typed comparison before coarsening: a fixed
diagonal unitary transports the complete source-role fibre to the target-role
fibre on every occurrence.

The transport is derived only from the two authenticated role characters. It
is parameter independent, preserves the full positive profile norm, commutes
with logarithmic translation, and maps the source occurrence lift exactly to
the target occurrence lift.  No Mellin scalar, Xi zero, passivity, admission,
critical-line, or RH premise enters the construction.

This closes the isometric/intertwining part of H4.  It does not assert that a
Green boundary form has a particular sign; that requires the subsequent
physical incidence calculation.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeRoleTransport

open scoped BigOperators
open NativeArithmeticScaleProfileColligation
open NativeCanonicalEulerFusedHodgeArithmeticScaleOccurrence
open NativeCanonicalEulerFusedHodgeCarrier
open NativeContinuousThetaCAPHilbertCarrier
open NativeEEPRoleLabelledHyperseam
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSynthesis
open NativeThetaProfileLogShift
open NativeThetaProfileOccurrenceScaleAction

noncomputable section

/-! ## Fixed occurrence-wise role connection -/

/-- Unitary coefficient transporting one authenticated occurrence from a
source arithmetic role to a target arithmetic role. -/
def arithmeticScaleRoleTransportCoefficient
    (source target : EEPPortRole)
    (occurrence : NativeEulerCAPOccurrencePorts.CAPOccurrence) : ℂ :=
  complexArithmeticScaleResidualCharacter target occurrence *
    star (complexArithmeticScaleResidualCharacter source occurrence)

@[simp] theorem norm_arithmeticScaleRoleTransportCoefficient
    (source target : EEPPortRole)
    (occurrence : NativeEulerCAPOccurrencePorts.CAPOccurrence) :
    ‖arithmeticScaleRoleTransportCoefficient source target occurrence‖ = 1 := by
  unfold arithmeticScaleRoleTransportCoefficient
  rw [norm_mul, norm_star,
    norm_complexArithmeticScaleResidualCharacter,
    norm_complexArithmeticScaleResidualCharacter, one_mul]

/-- The role connection converts the source character into the target
character at each exact occurrence. -/
theorem arithmeticScaleRoleTransportCoefficient_mul_source
    (source target : EEPPortRole)
    (occurrence : NativeEulerCAPOccurrencePorts.CAPOccurrence) :
    arithmeticScaleRoleTransportCoefficient source target occurrence *
        complexArithmeticScaleResidualCharacter source occurrence =
      complexArithmeticScaleResidualCharacter target occurrence := by
  unfold arithmeticScaleRoleTransportCoefficient
  rw [mul_assoc]
  have hunit :
      star (complexArithmeticScaleResidualCharacter source occurrence) *
          complexArithmeticScaleResidualCharacter source occurrence = 1 := by
    rw [show star (complexArithmeticScaleResidualCharacter source occurrence) =
        starRingEnd ℂ
          (complexArithmeticScaleResidualCharacter source occurrence) by rfl]
    rw [Complex.conj_mul', norm_complexArithmeticScaleResidualCharacter]
    norm_num
  rw [hunit, mul_one]

/-- Linear occurrence-wise role transport before any coarsening or readout. -/
def thetaProfileArithmeticScaleRoleTransportLinear
    (depth : ℕ) (source target : EEPPortRole) :
    ThetaProfileOccurrenceHilbert depth →ₗ[ℂ]
      ThetaProfileOccurrenceHilbert depth where
  toFun state :=
    WithLp.toLp 2 fun next =>
      arithmeticScaleRoleTransportCoefficient source target
          (terminalCAPOccurrence depth next) • state next
  map_add' left right := by
    apply PiLp.ext
    intro next
    simp [smul_add]
  map_smul' scalar state := by
    apply PiLp.ext
    intro next
    simp [smul_smul, mul_comm]

set_option maxHeartbeats 1000000 in
/-- The fixed role transport preserves the complete occurrence norm. -/
theorem norm_thetaProfileArithmeticScaleRoleTransportLinear
    (depth : ℕ) (source target : EEPPortRole)
    (state : ThetaProfileOccurrenceHilbert depth) :
    ‖thetaProfileArithmeticScaleRoleTransportLinear
        depth source target state‖ = ‖state‖ := by
  have hsquare :
      ‖thetaProfileArithmeticScaleRoleTransportLinear
          depth source target state‖ ^ 2 = ‖state‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro next _
    change
      ‖arithmeticScaleRoleTransportCoefficient source target
          (terminalCAPOccurrence depth next) • state next‖ ^ 2 =
        ‖state next‖ ^ 2
    rw [norm_smul,
      norm_arithmeticScaleRoleTransportCoefficient, one_mul]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · nlinarith [norm_nonneg
        (thetaProfileArithmeticScaleRoleTransportLinear
          depth source target state), norm_nonneg state]

/-- Bundled parameter-independent isometric role connection. -/
def thetaProfileArithmeticScaleRoleTransport
    (depth : ℕ) (source target : EEPPortRole) :
    ThetaProfileOccurrenceHilbert depth →ₗᵢ[ℂ]
      ThetaProfileOccurrenceHilbert depth :=
  LinearIsometry.mk
    (thetaProfileArithmeticScaleRoleTransportLinear depth source target)
    (norm_thetaProfileArithmeticScaleRoleTransportLinear
      depth source target)

/-! ## The two required commuting squares -/

/-- Role transport maps the complete source-role lift exactly to the
target-role lift.  No coordinate or profile component is discarded. -/
theorem thetaProfileArithmeticScaleRoleTransport_occurrenceLift
    (depth : ℕ) (source target : EEPPortRole)
    (state : ThetaProfileParentHilbert depth) :
    thetaProfileArithmeticScaleRoleTransport depth source target
        (thetaProfileArithmeticScaleOccurrenceLift depth source state) =
      thetaProfileArithmeticScaleOccurrenceLift depth target state := by
  apply PiLp.ext
  intro next
  change
    arithmeticScaleRoleTransportCoefficient source target
        (terminalCAPOccurrence depth next) •
      (complexArithmeticScaleResidualCharacter source
          (terminalCAPOccurrence depth next) •
        thetaProfileOccurrenceW depth state next) =
      complexArithmeticScaleResidualCharacter target
          (terminalCAPOccurrence depth next) •
        thetaProfileOccurrenceW depth state next
  rw [smul_smul,
    arithmeticScaleRoleTransportCoefficient_mul_source]

/-- The role connection commutes with the full logarithmic-scale action. -/
theorem thetaProfileArithmeticScaleRoleTransport_logShift
    (depth : ℕ) (source target : EEPPortRole) (a : ℝ)
    (state : ThetaProfileOccurrenceHilbert depth) :
    thetaProfileArithmeticScaleRoleTransport depth source target
        (thetaProfileHatLogShiftEquiv depth.succ a state) =
      thetaProfileHatLogShiftEquiv depth.succ a
        (thetaProfileArithmeticScaleRoleTransport
          depth source target state) := by
  apply PiLp.ext
  intro next
  change
    arithmeticScaleRoleTransportCoefficient source target
        (terminalCAPOccurrence depth next) •
      thetaProfileLogShift a (state next) =
    thetaProfileLogShift a
      (arithmeticScaleRoleTransportCoefficient source target
        (terminalCAPOccurrence depth next) • state next)
  exact (thetaProfileLogShift a).map_smul _ _ |>.symm

/-! ## Specialization to the fused collar/boundary current -/

/-- The corrected fused boundary occurrence is the fixed role transport of
the corrected fused collar occurrence. -/
theorem fusedBoundaryOccurrence_eq_roleTransport_collar
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ) :
    fusedArithmeticScaleOccurrence cutoff depth .boundary =
      thetaProfileArithmeticScaleRoleTransport depth .collar .boundary
        (fusedArithmeticScaleOccurrence cutoff depth .collar) := by
  exact (thetaProfileArithmeticScaleRoleTransport_occurrenceLift
    depth .collar .boundary
    (fusedArithmeticScaleProfileState cutoff depth)).symm

/-- The fused collar-to-boundary role transport preserves the full current
energy. -/
theorem norm_fusedBoundaryOccurrence_eq_collar
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ) :
    ‖fusedArithmeticScaleOccurrence cutoff depth .boundary‖ =
      ‖fusedArithmeticScaleOccurrence cutoff depth .collar‖ := by
  rw [fusedBoundaryOccurrence_eq_roleTransport_collar]
  exact (thetaProfileArithmeticScaleRoleTransport
    depth .collar .boundary).norm_map _

/-- Constructive certificate for the fixed role connection.  It contains no
terminal sign or zero-set field. -/
structure FusedHodgeRoleTransportCertificate : Prop where
  parameterIndependent :
    ∀ depth, ∀ source target : EEPPortRole,
      ∀ state : ThetaProfileOccurrenceHilbert depth,
      ‖thetaProfileArithmeticScaleRoleTransport
          depth source target state‖ = ‖state‖
  transportsCanonicalLift :
    ∀ depth, ∀ source target : EEPPortRole,
      ∀ state : ThetaProfileParentHilbert depth,
      thetaProfileArithmeticScaleRoleTransport depth source target
          (thetaProfileArithmeticScaleOccurrenceLift depth source state) =
        thetaProfileArithmeticScaleOccurrenceLift depth target state
  commutesWithLogShift :
    ∀ depth, ∀ source target : EEPPortRole, ∀ a : ℝ,
      ∀ state : ThetaProfileOccurrenceHilbert depth,
      thetaProfileArithmeticScaleRoleTransport depth source target
          (thetaProfileHatLogShiftEquiv depth.succ a state) =
        thetaProfileHatLogShiftEquiv depth.succ a
          (thetaProfileArithmeticScaleRoleTransport
            depth source target state)

theorem fusedHodgeRoleTransportCertificate :
    FusedHodgeRoleTransportCertificate where
  parameterIndependent := fun depth source target state =>
    (thetaProfileArithmeticScaleRoleTransport
      depth source target).norm_map state
  transportsCanonicalLift :=
    thetaProfileArithmeticScaleRoleTransport_occurrenceLift
  commutesWithLogShift :=
    thetaProfileArithmeticScaleRoleTransport_logShift

end

end NativeCanonicalEulerFusedHodgeRoleTransport
end AnalyticEEP
end HatHull
end EEPRH
