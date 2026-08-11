import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeRoleTransportIncidenceGreen
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceSystemNode

/-!
# The theta-source amplitude on the fused physical occurrence

The homogeneous role-transport incidence block carries the full Euler--theta
profile but no affine source.  This file inserts the already constructed
theta-source occurrence detail into the **same** boundary-role occurrence,
before coarsening, and computes the resulting physical Gram block.

The source is first placed at the authenticated stationary-`H` child and is
then moved from the Archimedean role to the boundary role by the fixed
parameter-independent role transport.  Hence no scalar readout or external
carrier is introduced.

The main identity is the exact polarization

`source-aware energy = homogeneous energy + source energy - correlation`.

It isolates the one remaining arithmetic--geometric comparison as an
explicit correlation term.  No Xi zero, desired sign, admission,
critical-line, or RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeThetaSourceOccurrenceGreen

open scoped RealInnerProductSpace
open NativeArithmeticScaleProfileColligation
open NativeCanonicalEulerFusedHodgeArithmeticScaleOccurrence
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerFusedHodgeRoleTransportGreenAudit
open NativeCanonicalEulerFusedHodgeRoleTransportIncidenceGreen
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeEEPRoleLabelledHyperseam
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceSystemNode
open NativeThetaProfileOccurrenceScaleAction
open MetaTile

noncomputable section

/-! ## The retained affine source on the physical boundary occurrence -/

/-- The canonical finite theta source, kept as an occurrence detail and
transported from its Archimedean role to the physical boundary role. -/
def fusedBoundaryRoleThetaSourceOccurrence
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
    (thetaSourceOccurrenceDetail (fusedThetaSourceProfile cutoff))

/-- Role transport does not change the source amplitude. -/
theorem norm_fusedBoundaryRoleThetaSourceOccurrence
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ‖fusedBoundaryRoleThetaSourceOccurrence cutoff‖ =
      ‖thetaSourceOccurrenceDetail (fusedThetaSourceProfile cutoff)‖ := by
  exact (thetaProfileArithmeticScaleRoleTransport
    0 .archimedean .boundary).norm_map _

/-- Exact positive source energy inherited from the authenticated
stationary-`H` source occurrence. -/
theorem fusedBoundaryRoleThetaSourceOccurrence_energy
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ‖fusedBoundaryRoleThetaSourceOccurrence cutoff‖ ^ 2 =
      (1 - slotProbability H NativeHilbertFoldObstruction.hSlotZero) *
        ‖fusedThetaSourceProfile cutoff‖ ^ 2 := by
  rw [norm_fusedBoundaryRoleThetaSourceOccurrence]
  exact thetaSourceOccurrenceDetail_energy _

/-- A positive cutoff retains a nonzero physical source occurrence. -/
theorem fusedBoundaryRoleThetaSourceOccurrence_ne_zero_of_radius_pos
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (hradius : 0 < cutoff.radius) :
    fusedBoundaryRoleThetaSourceOccurrence cutoff ≠ 0 := by
  intro hzero
  have hnorm : ‖fusedBoundaryRoleThetaSourceOccurrence cutoff‖ = 0 := by
    rw [hzero, norm_zero]
  rw [norm_fusedBoundaryRoleThetaSourceOccurrence] at hnorm
  have hsource : fusedThetaSourceProfile cutoff ≠ 0 :=
    thetaKernelSourceCutoffProfile_ne_zero hradius
  exact thetaSourceOccurrenceDetail_ne_zero hsource
    (norm_eq_zero.mp hnorm)

/-! ## The orthogonal-detail kill gate -/

/-- The homogeneous scale defect before its fixed Archimedean-to-boundary
role transport. -/
def fusedUncolouredThetaScaleDefect
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) : ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileHatLogShiftEquiv 1 a
      (thetaProfileOccurrenceW 0
        (fusedArithmeticScaleProfileState cutoff 0)) -
    scalar • thetaProfileOccurrenceW 0
      (fusedArithmeticScaleProfileState cutoff 0)

/-- The uncoloured defect remains in the coherent visible refinement
range. -/
theorem fusedUncolouredThetaScaleDefect_eq_refined
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    fusedUncolouredThetaScaleDefect cutoff a scalar =
      thetaProfileOccurrenceW 0
        (thetaProfileHatLogShiftEquiv 0 a
            (fusedArithmeticScaleProfileState cutoff 0) -
          scalar • fusedArithmeticScaleProfileState cutoff 0) := by
  unfold fusedUncolouredThetaScaleDefect
  calc
    thetaProfileHatLogShiftEquiv 1 a
          (thetaProfileOccurrenceW 0
            (fusedArithmeticScaleProfileState cutoff 0)) -
        scalar • thetaProfileOccurrenceW 0
          (fusedArithmeticScaleProfileState cutoff 0) =
      thetaProfileOccurrenceW 0
          (thetaProfileHatLogShiftEquiv 0 a
            (fusedArithmeticScaleProfileState cutoff 0)) -
        scalar • thetaProfileOccurrenceW 0
          (fusedArithmeticScaleProfileState cutoff 0) := by
            rw [thetaProfileOccurrenceW_logShift]
    _ = thetaProfileOccurrenceW 0
        (thetaProfileHatLogShiftEquiv 0 a
            (fusedArithmeticScaleProfileState cutoff 0) -
          scalar • fusedArithmeticScaleProfileState cutoff 0) := by
            rw [map_sub, map_smul]

/-- The complete boundary-role defect is exactly the fixed role transport
of the uncoloured coherent defect. -/
theorem fusedRoleTransportScaleDefect_eq_transport_uncoloured
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    fusedRoleTransportScaleDefect cutoff 0 a scalar =
      thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
        (fusedUncolouredThetaScaleDefect cutoff a scalar) := by
  have hboundary :
      fusedArithmeticScaleOccurrence cutoff 0 .boundary =
        thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
          (thetaProfileOccurrenceW 0
            (fusedArithmeticScaleProfileState cutoff 0)) := by
    calc
      fusedArithmeticScaleOccurrence cutoff 0 .boundary =
          thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
            (thetaProfileArithmeticScaleOccurrenceLift 0 .archimedean
              (fusedArithmeticScaleProfileState cutoff 0)) :=
        (thetaProfileArithmeticScaleRoleTransport_occurrenceLift
          0 .archimedean .boundary
          (fusedArithmeticScaleProfileState cutoff 0)).symm
      _ = thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
            (thetaProfileOccurrenceW 0
              (fusedArithmeticScaleProfileState cutoff 0)) := by
        rw [thetaProfileArithmeticScaleOccurrenceLift_sourceRole
          0 .archimedean (by rfl)]
  unfold fusedRoleTransportScaleDefect
  rw [← fusedBoundaryOccurrence_eq_roleTransport_collar, hboundary]
  calc
    thetaProfileHatLogShiftEquiv 1 a
          (thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
            (thetaProfileOccurrenceW 0
              (fusedArithmeticScaleProfileState cutoff 0))) -
        scalar •
          thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
            (thetaProfileOccurrenceW 0
              (fusedArithmeticScaleProfileState cutoff 0)) =
      thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
          (thetaProfileHatLogShiftEquiv 1 a
            (thetaProfileOccurrenceW 0
              (fusedArithmeticScaleProfileState cutoff 0))) -
        scalar •
          thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
            (thetaProfileOccurrenceW 0
              (fusedArithmeticScaleProfileState cutoff 0)) := by
            rw [thetaProfileArithmeticScaleRoleTransport_logShift]
    _ = thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
        (fusedUncolouredThetaScaleDefect cutoff a scalar) := by
          unfold fusedUncolouredThetaScaleDefect
          rw [map_sub, map_smul]

/-- A coherent visible scale defect is orthogonal to the old source-detail
inlet.  This is the exact reason the formerly used detail-only source channel
cannot create the required source/normal correlation. -/
theorem inner_fusedUncolouredThetaScaleDefect_sourceDetail_eq_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    inner ℂ (fusedUncolouredThetaScaleDefect cutoff a scalar)
        (thetaSourceOccurrenceDetail (fusedThetaSourceProfile cutoff)) = 0 := by
  rw [fusedUncolouredThetaScaleDefect_eq_refined]
  have horth := thetaProfileOccurrence_visible_orthogonal_detail_cross 0
    (thetaProfileOccurrenceW 0
      (thetaProfileHatLogShiftEquiv 0 a
          (fusedArithmeticScaleProfileState cutoff 0) -
        scalar • fusedArithmeticScaleProfileState cutoff 0))
    (thetaSourceOccurrenceSeed (fusedThetaSourceProfile cutoff))
  simpa [thetaSourceOccurrenceDetail] using horth

/-- Role transport preserves that orthogonality on the physical boundary
occurrence. -/
theorem inner_fusedRoleTransportScaleDefect_sourceOccurrence_eq_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    inner ℂ (fusedRoleTransportScaleDefect cutoff 0 a scalar)
        (fusedBoundaryRoleThetaSourceOccurrence cutoff) = 0 := by
  rw [fusedRoleTransportScaleDefect_eq_transport_uncoloured]
  unfold fusedBoundaryRoleThetaSourceOccurrence
  rw [(thetaProfileArithmeticScaleRoleTransport
    0 .archimedean .boundary).inner_map_map]
  exact inner_fusedUncolouredThetaScaleDefect_sourceDetail_eq_zero
    cutoff a scalar

/-! ## One source-aware current on the authenticated two-ended segment -/

/-- Add the retained theta source at the boundary-return end of the same
physical role-transport current.  All three summands inhabit the same
occurrence Hilbert carrier. -/
def fusedThetaSourceOccurrenceIncidenceCurrent
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    PhysicalRoleScaleCurrent (ThetaProfileOccurrenceHilbert 0)
  | .scale =>
      thetaProfileHatLogShiftEquiv 1 a
        (fusedArithmeticScaleOccurrence cutoff 0 .boundary)
  | .boundaryReturn =>
      scalar •
          thetaProfileArithmeticScaleRoleTransport 0 .collar .boundary
            (fusedArithmeticScaleOccurrence cutoff 0 .collar) +
        fusedBoundaryRoleThetaSourceOccurrence cutoff

/-- The initial endpoint is the homogeneous transported defect minus the
retained source occurrence. -/
theorem fusedThetaSourceOccurrenceBoundary_initial
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleBoundaryOperator
        (fusedThetaSourceOccurrenceIncidenceCurrent cutoff a scalar) .initial =
      fusedRoleTransportScaleDefect cutoff 0 a scalar -
        fusedBoundaryRoleThetaSourceOccurrence cutoff := by
  rw [physicalRoleScaleBoundaryOperator_initial]
  unfold fusedThetaSourceOccurrenceIncidenceCurrent
    fusedRoleTransportScaleDefect
  module

/-- Orientation reversal gives the negative of the same source-aware
normal at the terminal endpoint. -/
theorem fusedThetaSourceOccurrenceBoundary_terminal
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleBoundaryOperator
        (fusedThetaSourceOccurrenceIncidenceCurrent cutoff a scalar) .terminal =
      -(fusedRoleTransportScaleDefect cutoff 0 a scalar -
        fusedBoundaryRoleThetaSourceOccurrence cutoff) := by
  rw [physicalRoleScaleBoundaryOperator_terminal]
  unfold fusedThetaSourceOccurrenceIncidenceCurrent
    fusedRoleTransportScaleDefect
  module

/-! ## Exact finite Gram expansion -/

/-- The exposed off-diagonal source/normal correlation.  It is computed on
the full occurrence carrier, before conditional-expectation coarsening. -/
def fusedThetaSourceNormalOccurrenceCorrelation
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) : ℝ :=
  4 * inner ℝ
    (fusedRoleTransportScaleDefect cutoff 0 a scalar)
    (fusedBoundaryRoleThetaSourceOccurrence cutoff)

/-- The detail-only source channel has identically zero source/normal
correlation.  This is a derived obstruction, not an assumption. -/
theorem fusedThetaSourceNormalOccurrenceCorrelation_eq_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    fusedThetaSourceNormalOccurrenceCorrelation cutoff a scalar = 0 := by
  have hcomplex :=
    inner_fusedRoleTransportScaleDefect_sourceOccurrence_eq_zero
      cutoff a scalar
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (fusedRoleTransportScaleDefect cutoff 0 a scalar)
    (fusedBoundaryRoleThetaSourceOccurrence cutoff) hcomplex
  have hreal :=
    (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero
      (fusedRoleTransportScaleDefect cutoff 0 a scalar)
      (fusedBoundaryRoleThetaSourceOccurrence cutoff)).mp hpyth
  unfold fusedThetaSourceNormalOccurrenceCorrelation
  rw [hreal]
  norm_num

/-- Physical incidence reads twice the norm square of the source-aware
normal. -/
theorem physicalIncidenceEnergy_fusedThetaSourceOccurrence_eq
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleIncidenceEnergy
        (fusedThetaSourceOccurrenceIncidenceCurrent cutoff a scalar) =
      2 * ‖fusedRoleTransportScaleDefect cutoff 0 a scalar -
        fusedBoundaryRoleThetaSourceOccurrence cutoff‖ ^ 2 := by
  have hnormal :
      fusedThetaSourceOccurrenceIncidenceCurrent cutoff a scalar .scale -
          fusedThetaSourceOccurrenceIncidenceCurrent cutoff a scalar
            .boundaryReturn =
        fusedRoleTransportScaleDefect cutoff 0 a scalar -
          fusedBoundaryRoleThetaSourceOccurrence cutoff := by
    simpa only [physicalRoleScaleBoundaryOperator_initial] using
      fusedThetaSourceOccurrenceBoundary_initial cutoff a scalar
  rw [physicalRoleScaleIncidenceEnergy_eq]
  rw [hnormal]

set_option maxHeartbeats 1000000 in
/-- Complete finite polarization of the source-aware physical block.  The
correlation is obtained by calculation; it is not defined to equal a root
trace or a desired boundary sign. -/
theorem physicalIncidenceEnergy_fusedThetaSourceOccurrence_expansion
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleIncidenceEnergy
        (fusedThetaSourceOccurrenceIncidenceCurrent cutoff a scalar) =
      physicalRoleScaleIncidenceEnergy
          (fusedRoleTransportIncidenceCurrent cutoff 0 a scalar) +
        2 * ‖fusedBoundaryRoleThetaSourceOccurrence cutoff‖ ^ 2 -
        fusedThetaSourceNormalOccurrenceCorrelation cutoff a scalar := by
  rw [physicalIncidenceEnergy_fusedThetaSourceOccurrence_eq,
    physicalIncidenceEnergy_fusedRoleTransport_eq]
  unfold fusedThetaSourceNormalOccurrenceCorrelation
  rw [norm_sub_sq_real]
  ring

/-- Therefore the detail-only insertion merely adds a separate positive
source norm to the homogeneous block; it does not couple source amplitude to
the physical normal. -/
theorem physicalIncidenceEnergy_fusedThetaSourceOccurrence_eq_directSum
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleIncidenceEnergy
        (fusedThetaSourceOccurrenceIncidenceCurrent cutoff a scalar) =
      physicalRoleScaleIncidenceEnergy
          (fusedRoleTransportIncidenceCurrent cutoff 0 a scalar) +
        2 * ‖fusedBoundaryRoleThetaSourceOccurrence cutoff‖ ^ 2 := by
  rw [physicalIncidenceEnergy_fusedThetaSourceOccurrence_expansion,
    fusedThetaSourceNormalOccurrenceCorrelation_eq_zero]
  ring

theorem physicalIncidenceEnergy_fusedThetaSourceOccurrence_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    0 ≤ physicalRoleScaleIncidenceEnergy
      (fusedThetaSourceOccurrenceIncidenceCurrent cutoff a scalar) := by
  exact physicalRoleScaleIncidenceEnergy_nonnegative _

/-! ## Constructive source-aware finite certificate -/

structure FusedHodgeThetaSourceOccurrenceGreenCertificate : Prop where
  initialTrace :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      physicalRoleScaleBoundaryOperator
          (fusedThetaSourceOccurrenceIncidenceCurrent cutoff a scalar) .initial =
        fusedRoleTransportScaleDefect cutoff 0 a scalar -
          fusedBoundaryRoleThetaSourceOccurrence cutoff
  terminalTrace :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      physicalRoleScaleBoundaryOperator
          (fusedThetaSourceOccurrenceIncidenceCurrent cutoff a scalar) .terminal =
        -(fusedRoleTransportScaleDefect cutoff 0 a scalar -
          fusedBoundaryRoleThetaSourceOccurrence cutoff)
  exactPolarization :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      physicalRoleScaleIncidenceEnergy
          (fusedThetaSourceOccurrenceIncidenceCurrent cutoff a scalar) =
        physicalRoleScaleIncidenceEnergy
            (fusedRoleTransportIncidenceCurrent cutoff 0 a scalar) +
          2 * ‖fusedBoundaryRoleThetaSourceOccurrence cutoff‖ ^ 2 -
          fusedThetaSourceNormalOccurrenceCorrelation cutoff a scalar
  detailChannelDecouples :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      fusedThetaSourceNormalOccurrenceCorrelation cutoff a scalar = 0
  positive :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      0 ≤ physicalRoleScaleIncidenceEnergy
        (fusedThetaSourceOccurrenceIncidenceCurrent cutoff a scalar)

theorem fusedHodgeThetaSourceOccurrenceGreenCertificate :
    FusedHodgeThetaSourceOccurrenceGreenCertificate where
  initialTrace := fusedThetaSourceOccurrenceBoundary_initial
  terminalTrace := fusedThetaSourceOccurrenceBoundary_terminal
  exactPolarization :=
    physicalIncidenceEnergy_fusedThetaSourceOccurrence_expansion
  detailChannelDecouples :=
    fusedThetaSourceNormalOccurrenceCorrelation_eq_zero
  positive := physicalIncidenceEnergy_fusedThetaSourceOccurrence_nonnegative

end

end NativeCanonicalEulerFusedHodgeThetaSourceOccurrenceGreen
end AnalyticEEP
end HatHull
end EEPRH
