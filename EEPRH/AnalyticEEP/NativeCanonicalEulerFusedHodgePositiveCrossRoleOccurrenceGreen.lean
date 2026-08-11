import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen

/-!
# Positive-metric cross-role occurrence Green block

The first fused cross-role occurrence block retained the complete Hat address,
role transport, logarithmic profile, and theta-source injection, but formed
its endpoint Gram energy in the ordinary coefficient Hilbert norm.  The
continuous CAP Green theory uses the nontrivial positive chiral metric
instead.

This file performs that missing metric promotion *occurrence by occurrence*.
No Hat address is coarsened away: every profile at every legal refined Hat
occurrence is mapped into the closed positive CAP image, and only then is the
physical two-ended incidence energy formed.  The resulting finite block has
an exact positive Gram expansion with the cross-role source/normal
correlation retained.

No Xi zero, admission, desired sign, critical-line statement, or RH premise
is used.  Identifying the retained positive correlation with the canonical
Euler--theta/Xi boundary-and-tail expression is the subsequent finite
Green--Stokes theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen

open scoped RealInnerProductSpace
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeFullThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeRoleTransportGreenAudit
open NativeCanonicalEulerFusedHodgeRoleTransportIncidenceGreen
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeContinuousThetaCAPHilbertCarrier
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open MetaTile

noncomputable section

/-! ## Occurrence-faithful positive CAP promotion -/

/-- Every legal refined Hat occurrence carries the closed positive chiral
image of its complete continuous CAP profile. -/
abbrev PositiveThetaProfileOccurrenceHilbert (depth : ℕ) :=
  PiLp 2
    (fun _ : hierarchySystem.LegalPatch depth.succ.succ =>
      ContinuousThetaCAPPositiveHilbert)

/-- Promote the coefficient profile at every Hat occurrence into the
authenticated positive CAP metric.  This is pointwise in the occurrence
address, so it performs no conditional-expectation coarsening. -/
def positiveThetaProfileOccurrence
    (depth : ℕ) (state : ThetaProfileOccurrenceHilbert depth) :
    PositiveThetaProfileOccurrenceHilbert depth :=
  WithLp.toLp 2 fun occurrence =>
    continuousThetaCAPPositiveEmbedding (state occurrence)

@[simp]
theorem positiveThetaProfileOccurrence_zero (depth : ℕ) :
    positiveThetaProfileOccurrence depth 0 = 0 := by
  apply PiLp.ext
  intro occurrence
  simp [positiveThetaProfileOccurrence]

@[simp]
theorem positiveThetaProfileOccurrence_add
    (depth : ℕ) (left right : ThetaProfileOccurrenceHilbert depth) :
    positiveThetaProfileOccurrence depth (left + right) =
      positiveThetaProfileOccurrence depth left +
        positiveThetaProfileOccurrence depth right := by
  apply PiLp.ext
  intro occurrence
  simp [positiveThetaProfileOccurrence]

@[simp]
theorem positiveThetaProfileOccurrence_smul
    (depth : ℕ) (scalar : ℂ)
    (state : ThetaProfileOccurrenceHilbert depth) :
    positiveThetaProfileOccurrence depth (scalar • state) =
      scalar • positiveThetaProfileOccurrence depth state := by
  apply PiLp.ext
  intro occurrence
  simp [positiveThetaProfileOccurrence]

@[simp]
theorem positiveThetaProfileOccurrence_sub
    (depth : ℕ) (left right : ThetaProfileOccurrenceHilbert depth) :
    positiveThetaProfileOccurrence depth (left - right) =
      positiveThetaProfileOccurrence depth left -
        positiveThetaProfileOccurrence depth right := by
  apply PiLp.ext
  intro occurrence
  simp [positiveThetaProfileOccurrence]

/-! ## The same physical current in the positive metric -/

/-- Homogeneous transported current after occurrence-wise positive CAP
promotion. -/
def fusedPositiveRoleTransportIncidenceCurrent
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) :
    PhysicalRoleScaleCurrent (PositiveThetaProfileOccurrenceHilbert 0) :=
  fun role => positiveThetaProfileOccurrence 0
    (fusedRoleTransportIncidenceCurrent cutoff 0 a scalar role)

/-- Source-aware transported current after occurrence-wise positive CAP
promotion. -/
def fusedPositiveCrossRoleThetaSourceIncidenceCurrent
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) :
    PhysicalRoleScaleCurrent (PositiveThetaProfileOccurrenceHilbert 0) :=
  fun role => positiveThetaProfileOccurrence 0
    (fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
      cutoff a scalar role)

/-- Positive-metric image of the transported scale defect. -/
def fusedPositiveRoleTransportScaleDefect
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  positiveThetaProfileOccurrence 0
    (fusedRoleTransportScaleDefect cutoff 0 a scalar)

/-- Positive-metric image of the cross-role theta-source occurrence. -/
def fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau) : PositiveThetaProfileOccurrenceHilbert 0 :=
  positiveThetaProfileOccurrence 0
    (fusedBoundaryRoleCrossRoleThetaSourceOccurrence cutoff)

/-- The source-aware physical boundary is exactly the positive-metric scale
defect minus the positive-metric cross-role source. -/
theorem fusedPositiveCrossRoleThetaSource_boundaryDifference
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) :
    fusedPositiveCrossRoleThetaSourceIncidenceCurrent
          cutoff a scalar .scale -
        fusedPositiveCrossRoleThetaSourceIncidenceCurrent
          cutoff a scalar .boundaryReturn =
      fusedPositiveRoleTransportScaleDefect cutoff a scalar -
        fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence cutoff := by
  have hcoefficient :
      fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
            cutoff a scalar .scale -
          fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
            cutoff a scalar .boundaryReturn =
        fusedRoleTransportScaleDefect cutoff 0 a scalar -
          fusedBoundaryRoleCrossRoleThetaSourceOccurrence cutoff := by
    unfold fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
      fusedRoleTransportScaleDefect
    module
  calc
    fusedPositiveCrossRoleThetaSourceIncidenceCurrent
          cutoff a scalar .scale -
        fusedPositiveCrossRoleThetaSourceIncidenceCurrent
          cutoff a scalar .boundaryReturn =
      positiveThetaProfileOccurrence 0
        (fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
              cutoff a scalar .scale -
          fusedCrossRoleThetaSourceOccurrenceIncidenceCurrent
              cutoff a scalar .boundaryReturn) := by
        rw [positiveThetaProfileOccurrence_sub]
        rfl
    _ = positiveThetaProfileOccurrence 0
        (fusedRoleTransportScaleDefect cutoff 0 a scalar -
          fusedBoundaryRoleCrossRoleThetaSourceOccurrence cutoff) := by
        rw [hcoefficient]
    _ = fusedPositiveRoleTransportScaleDefect cutoff a scalar -
        fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence cutoff := by
        rw [positiveThetaProfileOccurrence_sub]
        rfl

/-! ## Exact positive Gram expansion -/

/-- The retained source/normal correlation in the authenticated positive CAP
metric. -/
def fusedPositiveCrossRoleThetaSourceNormalCorrelation
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) : ℝ :=
  4 * (inner ℂ
    (fusedPositiveRoleTransportScaleDefect cutoff a scalar)
    (fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence cutoff)).re

/-- Exact two-ended physical incidence energy in the positive CAP metric. -/
theorem physicalIncidenceEnergy_fusedPositiveCrossRoleThetaSource_eq
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleIncidenceEnergy
        (fusedPositiveCrossRoleThetaSourceIncidenceCurrent
          cutoff a scalar) =
      2 * ‖fusedPositiveRoleTransportScaleDefect cutoff a scalar -
        fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence cutoff‖ ^ 2 := by
  rw [physicalRoleScaleIncidenceEnergy_eq,
    fusedPositiveCrossRoleThetaSource_boundaryDifference]

set_option maxHeartbeats 1000000 in
/-- Exact positive-metric polarization.  Unlike the earlier diagnostic
coefficient-norm formula, every norm and inner product here is computed only
after the closed positive chiral CAP promotion. -/
theorem physicalIncidenceEnergy_fusedPositiveCrossRoleThetaSource_expansion
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleIncidenceEnergy
        (fusedPositiveCrossRoleThetaSourceIncidenceCurrent
          cutoff a scalar) =
      2 * ‖fusedPositiveRoleTransportScaleDefect cutoff a scalar‖ ^ 2 +
        2 * ‖fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence
          cutoff‖ ^ 2 -
        fusedPositiveCrossRoleThetaSourceNormalCorrelation
          cutoff a scalar := by
  rw [physicalIncidenceEnergy_fusedPositiveCrossRoleThetaSource_eq]
  unfold fusedPositiveCrossRoleThetaSourceNormalCorrelation
  simp only [pow_two]
  rw [norm_sub_mul_self (𝕜 := ℂ)]
  rw [RCLike.re_eq_complex_re]
  ring

/-- The promoted two-ended incidence energy is genuinely nonnegative. -/
theorem physicalIncidenceEnergy_fusedPositiveCrossRoleThetaSource_nonnegative
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) :
    0 ≤ physicalRoleScaleIncidenceEnergy
      (fusedPositiveCrossRoleThetaSourceIncidenceCurrent
        cutoff a scalar) := by
  exact physicalRoleScaleIncidenceEnergy_nonnegative _

/-! ## Constructive checkpoint -/

structure FusedHodgePositiveCrossRoleOccurrenceGreenCertificate : Prop where
  exactBoundary :
    ∀ {sigma tau : ℝ}
      (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
        sigma tau)
      (a : ℝ) (scalar : ℂ),
      fusedPositiveCrossRoleThetaSourceIncidenceCurrent
            cutoff a scalar .scale -
          fusedPositiveCrossRoleThetaSourceIncidenceCurrent
            cutoff a scalar .boundaryReturn =
        fusedPositiveRoleTransportScaleDefect cutoff a scalar -
          fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence cutoff
  exactPolarization :
    ∀ {sigma tau : ℝ}
      (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
        sigma tau)
      (a : ℝ) (scalar : ℂ),
      physicalRoleScaleIncidenceEnergy
          (fusedPositiveCrossRoleThetaSourceIncidenceCurrent
            cutoff a scalar) =
        2 * ‖fusedPositiveRoleTransportScaleDefect cutoff a scalar‖ ^ 2 +
          2 * ‖fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence
            cutoff‖ ^ 2 -
          fusedPositiveCrossRoleThetaSourceNormalCorrelation
            cutoff a scalar
  positive :
    ∀ {sigma tau : ℝ}
      (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
        sigma tau)
      (a : ℝ) (scalar : ℂ),
      0 ≤ physicalRoleScaleIncidenceEnergy
        (fusedPositiveCrossRoleThetaSourceIncidenceCurrent
          cutoff a scalar)

theorem fusedHodgePositiveCrossRoleOccurrenceGreenCertificate :
    FusedHodgePositiveCrossRoleOccurrenceGreenCertificate where
  exactBoundary :=
    fusedPositiveCrossRoleThetaSource_boundaryDifference
  exactPolarization :=
    physicalIncidenceEnergy_fusedPositiveCrossRoleThetaSource_expansion
  positive :=
    physicalIncidenceEnergy_fusedPositiveCrossRoleThetaSource_nonnegative

end

end NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
end AnalyticEEP
end HatHull
end EEPRH
