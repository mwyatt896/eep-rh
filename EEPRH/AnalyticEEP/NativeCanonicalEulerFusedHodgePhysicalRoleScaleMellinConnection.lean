import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeArithmeticScaleOccurrence
import EEPRH.AnalyticEEP.NativeCenteredThetaGaugePencil
import EEPRH.AnalyticEEP.NativeCriticalStripDependency
import EEPRH.AnalyticEEP.NativeFiniteThetaMellinTranslationCovariance
import EEPRH.AnalyticEEP.NativeThetaProfileScaleGreenAudit
import EEPRH.HatHull.CAPQECCPhysicalHBacktrack

/-!
# Physical role--scale Mellin connection on the fused Euler/Hat carrier

The corrected fused carrier and the arithmetic--scale occurrence isometry
retain the complete theta profile before coarsening.  Independently, the
QECC H-panel certificate identifies the two Green roles with opposite
traversals of one exact physical phase-5 belt segment.  This file joins those
facts at the finite analytic readout.

The physical segment has one fixed CAP orientation.  The collar and boundary
roles nevertheless acquire different residual sixth-root characters because
their Fold degrees are different.  We therefore define the role-coloured
profile first and apply the vector-valued Mellin port only afterwards.

The main theorem is an exact, unconditional decomposition of the resulting
connection into

* an interior role--scale coefficient multiplying the complete finite Mellin
  current; and
* the two explicit oriented cutoff collars from logarithmic translation.

No Xi zero, sign, passivity, admission, critical-line, or RH premise is used.
In particular, this file does not declare the interior coefficient positive;
it exposes the precise finite expression which the physical Green metric must
evaluate in the next H4 gate.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection

open CAPQECCPhysicalHBacktrack
open NativeArithmeticScaleIncidenceCell
open NativeArithmeticScaleProfileColligation
open NativeCanonicalEulerFusedHodgeArithmeticScaleOccurrence
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeCenteredThetaGaugePencil
open NativeContinuousThetaCAPHilbertCarrier
open NativeCriticalStripDependency
open NativeEEPRoleLabelledHyperseam
open NativeFiniteThetaMellinTranslationCovariance
open NativeInfinitePoissonRenormalization

noncomputable section

/-! ## The fixed physical role character -/

/-- Residual arithmetic--scale character attached to the exact physical
phase-5 belt occurrence.  Only authenticated role degree and physical CAP
orientation enter this definition. -/
def physicalHMiddleArithmeticScaleCharacter (role : EEPPortRole) : ℂ :=
  complexCAPSixthRoot ^
    (eepRoleResidualScaleDegree role *
      physicalHMiddlePositiveStep.carrierOrientation.1)

/-- The physical carrier orientation is the phase-5 orientation `2`. -/
@[simp] theorem physicalHMiddlePositive_orientation :
    physicalHMiddlePositiveStep.carrierOrientation.1 = 2 :=
  rfl

/-- The collar role has residual degree one on the physical occurrence. -/
@[simp] theorem physicalHMiddleArithmeticScaleCharacter_collar :
    physicalHMiddleArithmeticScaleCharacter .collar =
      complexCAPSixthRoot ^ 2 := by
  rfl

/-- The exterior-boundary role has residual degree two on the same physical
occurrence. -/
@[simp] theorem physicalHMiddleArithmeticScaleCharacter_boundary :
    physicalHMiddleArithmeticScaleCharacter .boundary =
      complexCAPSixthRoot ^ 4 := by
  rfl

/-- Every physical role character is unitary. -/
@[simp] theorem norm_physicalHMiddleArithmeticScaleCharacter
    (role : EEPPortRole) :
    ‖physicalHMiddleArithmeticScaleCharacter role‖ = 1 := by
  unfold physicalHMiddleArithmeticScaleCharacter
  rw [norm_pow, norm_complexCAPSixthRoot, one_pow]

/-! ## Colour first, read Mellin second -/

/-- Complete canonical Euler--theta profile with its physical role colour
attached before any Mellin integration. -/
def physicalRoleScaleEulerThetaProfile
    (role : EEPPortRole) (alpha : ℂ) :
    ℝ → ContinuousThetaCAPCoefficientFiber :=
  fun t => physicalHMiddleArithmeticScaleCharacter role •
    canonicalEulerThetaEnergyFunction alpha t

theorem continuous_physicalRoleScaleEulerThetaProfile
    (role : EEPPortRole) (alpha : ℂ) :
    Continuous (physicalRoleScaleEulerThetaProfile role alpha) := by
  unfold physicalRoleScaleEulerThetaProfile
  exact (continuous_canonicalEulerThetaEnergyFunction alpha).const_smul
    (physicalHMiddleArithmeticScaleCharacter role)

/-- Finite vector-valued Mellin port of a physical role-coloured current. -/
def finitePhysicalRoleScaleMellinPort
    (radius : ℝ) (role : EEPPortRole) (alpha : ℂ) :
    ContinuousThetaCAPCoefficientFiber :=
  finiteThetaMellinPort radius (Complex.I * alpha)
    (physicalRoleScaleEulerThetaProfile role alpha)

/-- Role colouring commutes with the finite vector-valued Mellin integral.
This is a linearity theorem, not a scalar compression of the current. -/
theorem finitePhysicalRoleScaleMellinPort_eq_character_smul
    (radius : ℝ) (role : EEPPortRole) (alpha : ℂ) :
    finitePhysicalRoleScaleMellinPort radius role alpha =
      physicalHMiddleArithmeticScaleCharacter role •
        finiteThetaMellinPort radius (Complex.I * alpha)
          (canonicalEulerThetaEnergyFunction alpha) := by
  unfold finitePhysicalRoleScaleMellinPort finiteThetaMellinPort
    physicalRoleScaleEulerThetaProfile
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t _
  module

/-- Mellin port of the role-coloured logarithmically translated profile. -/
def finitePhysicalRoleScaleTranslatedMellinPort
    (radius a : ℝ) (role : EEPPortRole) (alpha : ℂ) :
    ContinuousThetaCAPCoefficientFiber :=
  finiteThetaMellinPort radius (Complex.I * alpha)
    (fun t => physicalHMiddleArithmeticScaleCharacter role •
      canonicalEulerThetaEnergyFunction alpha (t - a))

/-- Exact role-coloured finite Mellin covariance.  The geometric character
is fixed; the spectral multiplier appears only after the Mellin readout, and
the two cutoff collars remain explicit. -/
theorem finitePhysicalRoleScaleTranslatedMellinPort_eq
    (radius a : ℝ) (role : EEPPortRole) (alpha : ℂ) :
    finitePhysicalRoleScaleTranslatedMellinPort radius a role alpha =
      physicalHMiddleArithmeticScaleCharacter role •
        centeredThetaLogMellinMultiplier alpha a •
          (finiteThetaMellinLowerCollar radius a (Complex.I * alpha)
              (canonicalEulerThetaEnergyFunction alpha) +
            finiteThetaMellinPort radius (Complex.I * alpha)
              (canonicalEulerThetaEnergyFunction alpha) +
            finiteThetaMellinUpperCollar radius a (Complex.I * alpha)
              (canonicalEulerThetaEnergyFunction alpha)) := by
  unfold finitePhysicalRoleScaleTranslatedMellinPort finiteThetaMellinPort
  have hintegrand :
      (fun t : ℝ =>
        thetaLogMellinWeight (Complex.I * alpha) t •
          (physicalHMiddleArithmeticScaleCharacter role •
            canonicalEulerThetaEnergyFunction alpha (t - a))) =
        fun t : ℝ =>
          physicalHMiddleArithmeticScaleCharacter role •
            (thetaLogMellinWeight (Complex.I * alpha) t •
              canonicalEulerThetaEnergyFunction alpha (t - a)) := by
    funext t
    module
  rw [hintegrand, intervalIntegral.integral_smul]
  have hcovariance := canonicalEulerTheta_finiteMellin_covariance
    radius a alpha
  change physicalHMiddleArithmeticScaleCharacter role •
      finiteThetaMellinPort radius (Complex.I * alpha)
        (fun t => canonicalEulerThetaEnergyFunction alpha (t - a)) = _
  rw [hcovariance]
  rfl

/-! ## One physical collar/boundary connection -/

/-- The same-segment role--scale connection: translate the boundary-coloured
current through scale and subtract the unshifted collar-coloured current. -/
def physicalRoleScaleMellinConnection
    (radius a : ℝ) (alpha : ℂ) :
    ContinuousThetaCAPCoefficientFiber :=
  finitePhysicalRoleScaleTranslatedMellinPort
      radius a .boundary alpha -
    finitePhysicalRoleScaleMellinPort radius .collar alpha

/-- Interior coefficient left after the same physical seam compares the
boundary and collar roles. -/
def physicalRoleScaleInteriorCoefficient
    (a : ℝ) (alpha : ℂ) : ℂ :=
  physicalHMiddleArithmeticScaleCharacter .boundary *
      centeredThetaLogMellinMultiplier alpha a -
    physicalHMiddleArithmeticScaleCharacter .collar

/-- Explicit translated endpoint collars of the physical connection. -/
def physicalRoleScaleMellinTail
    (radius a : ℝ) (alpha : ℂ) :
    ContinuousThetaCAPCoefficientFiber :=
  (physicalHMiddleArithmeticScaleCharacter .boundary *
      centeredThetaLogMellinMultiplier alpha a) •
    (finiteThetaMellinLowerCollar radius a (Complex.I * alpha)
        (canonicalEulerThetaEnergyFunction alpha) +
      finiteThetaMellinUpperCollar radius a (Complex.I * alpha)
        (canonicalEulerThetaEnergyFunction alpha))

/-- Exact finite physical role--scale decomposition.  This is the new H4
commuting square at the vector-valued Mellin boundary: one fixed physical
connection equals its interior term plus the two actual cutoff collars. -/
theorem physicalRoleScaleMellinConnection_eq_interior_add_tail
    (radius a : ℝ) (alpha : ℂ) :
    physicalRoleScaleMellinConnection radius a alpha =
      physicalRoleScaleInteriorCoefficient a alpha •
          finiteThetaMellinPort radius (Complex.I * alpha)
            (canonicalEulerThetaEnergyFunction alpha) +
        physicalRoleScaleMellinTail radius a alpha := by
  unfold physicalRoleScaleMellinConnection
    physicalRoleScaleInteriorCoefficient physicalRoleScaleMellinTail
  rw [finitePhysicalRoleScaleTranslatedMellinPort_eq,
    finitePhysicalRoleScaleMellinPort_eq_character_smul]
  module

/-- Positive finite energy of the full physical role--scale connection. -/
def physicalRoleScaleMellinConnectionEnergy
    (radius a : ℝ) (alpha : ℂ) : ℝ :=
  ‖physicalRoleScaleMellinConnection radius a alpha‖ ^ 2

theorem physicalRoleScaleMellinConnectionEnergy_nonnegative
    (radius a : ℝ) (alpha : ℂ) :
    0 ≤ physicalRoleScaleMellinConnectionEnergy radius a alpha := by
  unfold physicalRoleScaleMellinConnectionEnergy
  positivity

/-! ## The analytic scale is the native Hat scale -/

/-- One primitive logarithmic hierarchy step.  This is fixed by Hat
inflation and is independent of the spectral parameter. -/
def physicalHierarchyLogStep : ℝ :=
  Real.log etaReal

theorem physicalHierarchyLogStep_pos :
    0 < physicalHierarchyLogStep := by
  exact Real.log_pos one_lt_etaReal

theorem physicalHierarchyLogStep_ne_zero :
    physicalHierarchyLogStep ≠ 0 :=
  ne_of_gt physicalHierarchyLogStep_pos

/-- The norm of the centered Mellin transport over one physical Hat
log-inflation step is exactly the hierarchy multiplier already carried by
the corrected Euler packet.  This is an unconditional normalization bridge,
not an eigenmode or passivity assertion. -/
theorem norm_centeredThetaLogMellinMultiplier_physicalHierarchyLogStep
    (sigma tau : ℝ) :
    ‖centeredThetaLogMellinMultiplier
        (centeredSpectralParameter sigma tau)
        physicalHierarchyLogStep‖ =
      hierarchyMultiplier (sigma, tau) := by
  rw [NativeThetaProfileScaleGreenAudit.norm_centeredThetaLogMellinMultiplier]
  rw [centeredSpectralParameter_im]
  unfold physicalHierarchyLogStep hierarchyMultiplier
  rw [Real.rpow_def_of_pos etaReal_pos]
  congr 1
  ring

/-! ## Specialization to one fused cutoff -/

/-- Same physical connection read from one fused arithmetic--geometry--
topology cutoff. -/
def fusedPhysicalRoleScaleMellinConnection
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (a : ℝ) :
    ContinuousThetaCAPCoefficientFiber :=
  physicalRoleScaleMellinConnection cutoff.radius a
    (cutoffCenteredParameter cutoff.toThetaCutoff)

/-- Exact fused cutoff decomposition, inherited without changing carrier or
adding a spectral premise. -/
theorem fusedPhysicalRoleScaleMellinConnection_eq
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) (a : ℝ) :
    fusedPhysicalRoleScaleMellinConnection cutoff a =
      physicalRoleScaleInteriorCoefficient a
          (cutoffCenteredParameter cutoff.toThetaCutoff) •
        finiteThetaMellinPort cutoff.radius
          (Complex.I * cutoffCenteredParameter cutoff.toThetaCutoff)
          (canonicalEulerThetaEnergyFunction
            (cutoffCenteredParameter cutoff.toThetaCutoff)) +
      physicalRoleScaleMellinTail cutoff.radius a
        (cutoffCenteredParameter cutoff.toThetaCutoff) := by
  exact physicalRoleScaleMellinConnection_eq_interior_add_tail
    cutoff.radius a (cutoffCenteredParameter cutoff.toThetaCutoff)

/-- This checkpoint records the fixed physical owner, vector-valued Mellin
covariance, exact finite connection decomposition, and positivity of the
uncompressed connection norm.  It deliberately contains no terminal-sign
claim. -/
structure FusedPhysicalRoleScaleMellinConnectionCertificate : Prop where
  samePhysicalSegment :
    physicalHMiddleNegativeStep.physicalSegmentId =
      physicalHMiddlePositiveStep.physicalSegmentId
  oppositeOrientation :
    physicalHMiddleNegativeStep.start =
        physicalHMiddlePositiveStep.finish ∧
      physicalHMiddleNegativeStep.finish =
        physicalHMiddlePositiveStep.start
  exactFiniteDecomposition :
    ∀ radius a : ℝ, ∀ alpha : ℂ,
      physicalRoleScaleMellinConnection radius a alpha =
        physicalRoleScaleInteriorCoefficient a alpha •
            finiteThetaMellinPort radius (Complex.I * alpha)
              (canonicalEulerThetaEnergyFunction alpha) +
          physicalRoleScaleMellinTail radius a alpha
  positiveConnectionEnergy :
    ∀ radius a : ℝ, ∀ alpha : ℂ,
      0 ≤ physicalRoleScaleMellinConnectionEnergy radius a alpha

theorem fusedPhysicalRoleScaleMellinConnectionCertificate :
    FusedPhysicalRoleScaleMellinConnectionCertificate where
  samePhysicalSegment := physicalHMiddle_same_segment
  oppositeOrientation := physicalHMiddle_opposite_endpoints
  exactFiniteDecomposition :=
    physicalRoleScaleMellinConnection_eq_interior_add_tail
  positiveConnectionEnergy :=
    physicalRoleScaleMellinConnectionEnergy_nonnegative

end

end NativeCanonicalEulerFusedHodgePhysicalRoleScaleMellinConnection
end AnalyticEEP
end HatHull
end EEPRH
