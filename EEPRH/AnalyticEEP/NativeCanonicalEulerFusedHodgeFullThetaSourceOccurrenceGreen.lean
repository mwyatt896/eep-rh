import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeThetaSourceOccurrenceGreen

/-!
# Full theta-source occurrence Green block on the fused carrier

The preceding detail-only construction is orthogonal to every coherent
visible scale defect, so its cross term vanishes identically.  This file
tests the next candidate: the full authenticated occurrence seed, containing
both its visible parent contribution and its orthogonal Hat detail.

This file retains that full source occurrence, transports it to the boundary
role on the same phase-5 segment, and computes its exact source/normal
correlation.  The result is a finite, parameter-independent incidence
calculation whose cross term is the continuous theta-profile pairing
multiplied by the fixed stationary-`H` incidence coefficient.

The exact calculation reveals a second, independent orthogonality.  The
finite theta energy profile has its source coordinate erased, whereas the
theta source profile is supported only on that coordinate.  Logarithmic
translation preserves this role separation.  Consequently the full-source
correlation still vanishes.  This is a formal kill gate: a successful mixed
Green row must first apply the already authenticated cross-role source
injection, rather than merely retain more of the Hat occurrence.

No Xi zero, desired sign, admission, critical-line, or RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgeFullThetaSourceOccurrenceGreen

open scoped RealInnerProductSpace
open MeasureTheory Set
open NativeCanonicalEulerFusedHodgeArithmeticScaleOccurrence
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerFusedHodgeRoleTransportGreenAudit
open NativeCanonicalEulerFusedHodgeRoleTransportIncidenceGreen
open NativeCanonicalEulerFusedHodgeThetaSourceOccurrenceGreen
open NativeCanonicalEulerQECCPhysicalRoleScaleIncidence
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaXiZeroSourceCarrier
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeProfileFaithfulHatThetaFiniteIntertwining
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceSystemNode
open NativeProfileFaithfulHatThetaSynthesis
open NativeThetaProfileLogShift
open NativeThetaProfileOccurrenceScaleAction
open MetaTile

noncomputable section

/-! ## The full source occurrence -/

/-- Full authenticated stationary-`H` theta-source seed, transported from
the Archimedean role to the boundary role before any coarsening. -/
def fusedBoundaryRoleFullThetaSourceOccurrence
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ThetaProfileOccurrenceHilbert 0 :=
  thetaProfileArithmeticScaleRoleTransport 0 .archimedean .boundary
    (thetaSourceOccurrenceSeed (fusedThetaSourceProfile cutoff))

theorem norm_fusedBoundaryRoleFullThetaSourceOccurrence
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau) :
    ‖fusedBoundaryRoleFullThetaSourceOccurrence cutoff‖ =
      ‖fusedThetaSourceProfile cutoff‖ := by
  unfold fusedBoundaryRoleFullThetaSourceOccurrence
  rw [(thetaProfileArithmeticScaleRoleTransport
    0 .archimedean .boundary).norm_map]
  exact norm_thetaSourceOccurrenceSeed _

theorem fusedBoundaryRoleFullThetaSourceOccurrence_ne_zero_of_radius_pos
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (hradius : 0 < cutoff.radius) :
    fusedBoundaryRoleFullThetaSourceOccurrence cutoff ≠ 0 := by
  intro hzero
  have hnorm : ‖fusedBoundaryRoleFullThetaSourceOccurrence cutoff‖ = 0 := by
    rw [hzero, norm_zero]
  rw [norm_fusedBoundaryRoleFullThetaSourceOccurrence] at hnorm
  exact NativeProfileFaithfulHatThetaCanonicalSourceCutoff.thetaKernelSourceCutoffProfile_ne_zero
    hradius (norm_eq_zero.mp hnorm)

/-! ## Profile-level normal and its exact occurrence pairing -/

/-- The full continuous theta-energy scale defect before Hat synthesis. -/
def fusedThetaProfileScaleDefect
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) : ContinuousThetaCAPCoefficientHilbert :=
  thetaProfileLogShift a (fusedThetaEnergyProfile cutoff) -
    scalar • fusedThetaEnergyProfile cutoff

/-! ## Coefficient-role orthogonality kill gate -/

/-- A source-erased coefficient fibre is orthogonal to the canonical
source-only theta fibre. -/
theorem inner_eraseThetaSource_thetaKernelSource_eq_zero
    (state : ContinuousThetaCAPCoefficientFiber) (x : ℝ) :
    inner ℂ (eraseThetaSourceCoefficientFiber state)
        (thetaKernelSourceCoefficientFiber x) = 0 := by
  simp [eraseThetaSourceCoefficientFiber, eraseThetaSourceRoleFiber,
    thetaKernelSourceCoefficientFiber, thetaKernelSourceRoleFiber,
    PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_three]

/-- The explicit finite theta energy and source functions are orthogonal at
arbitrary logarithmic points. -/
theorem inner_finiteThetaEnergyFunction_thetaKernelSourceCutoffFunction_eq_zero
    (radius : ℝ) (alpha : ℂ) (x y : ℝ) :
    inner ℂ (finiteThetaEnergyFunction radius alpha x)
        (thetaKernelSourceCutoffFunction radius y) = 0 := by
  by_cases hx : x ∈ Icc (-radius) radius <;>
    by_cases hy : y ∈ Icc (-radius) radius
  · simp [finiteThetaEnergyFunction, thetaKernelSourceCutoffFunction,
      hx, hy, inner_eraseThetaSource_thetaKernelSource_eq_zero]
  · simp [finiteThetaEnergyFunction, thetaKernelSourceCutoffFunction,
      hx, hy]
  · simp [finiteThetaEnergyFunction, thetaKernelSourceCutoffFunction,
      hx, hy]
  · simp [finiteThetaEnergyFunction, thetaKernelSourceCutoffFunction,
      hx, hy]

/-- Logarithmic translation preserves the coefficient-role orthogonality. -/
theorem inner_thetaProfileLogShift_finiteEnergy_sourceCutoff_eq_zero
    (radius a : ℝ) (alpha : ℂ) :
    inner ℂ (thetaProfileLogShift a
        (finiteThetaEnergyProfile radius alpha))
      (thetaKernelSourceCutoffProfile radius) = 0 := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  have henergyAtShift :
      ∀ᵐ t ∂(volume : Measure ℝ),
        finiteThetaEnergyProfile radius alpha (t - a) =
          finiteThetaEnergyFunction radius alpha (t - a) := by
    exact (logScaleTranslateMap_measurePreserving a).quasiMeasurePreserving.ae
      (memLp_two_finiteThetaEnergyFunction radius alpha).coeFn_toLp
  filter_upwards [
      thetaProfileLogShift_ae a (finiteThetaEnergyProfile radius alpha),
      henergyAtShift,
      thetaKernelSourceCutoffProfile_ae radius] with t hshift henergy hsource
  rw [hshift, henergy, hsource]
  exact inner_finiteThetaEnergyFunction_thetaKernelSourceCutoffFunction_eq_zero
    radius alpha (t - a) t

/-- The unshifted profile pairing vanishes as the zero-shift case. -/
theorem inner_finiteThetaEnergyProfile_thetaKernelSourceCutoffProfile_eq_zero
    (radius : ℝ) (alpha : ℂ) :
    inner ℂ (finiteThetaEnergyProfile radius alpha)
      (thetaKernelSourceCutoffProfile radius) = 0 := by
  simpa using
    (inner_thetaProfileLogShift_finiteEnergy_sourceCutoff_eq_zero
      radius 0 alpha)

/-- Hence the proposed full-source profile defect is still orthogonal to
the canonical source profile for every scale and multiplier. -/
theorem inner_fusedThetaProfileScaleDefect_source_eq_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    inner ℂ (fusedThetaProfileScaleDefect cutoff a scalar)
      (fusedThetaSourceProfile cutoff) = 0 := by
  unfold fusedThetaProfileScaleDefect fusedThetaEnergyProfile
    fusedThetaSourceProfile
    NativeCanonicalEulerFullHodgeThetaProfileBridge.cutoffThetaEnergyProfile
    NativeCanonicalEulerFullHodgeThetaProfileBridge.cutoffThetaSourceProfile
  rw [inner_sub_left, inner_smul_left,
    inner_thetaProfileLogShift_finiteEnergy_sourceCutoff_eq_zero,
    inner_finiteThetaEnergyProfile_thetaKernelSourceCutoffProfile_eq_zero]
  simp

/-- The uncoloured occurrence defect is exactly the legal Hat synthesis of
the profile defect. -/
theorem fusedUncolouredThetaScaleDefect_eq_hatJ
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    fusedUncolouredThetaScaleDefect cutoff a scalar =
      thetaProfileHatJ 1
        (fusedThetaProfileScaleDefect cutoff a scalar) := by
  rw [fusedUncolouredThetaScaleDefect_eq_refined]
  change
    thetaProfileOccurrenceW 0
        (thetaProfileHatLogShiftEquiv 0 a
            (thetaProfileHatJ 0 (fusedThetaEnergyProfile cutoff)) -
          scalar • thetaProfileHatJ 0
            (fusedThetaEnergyProfile cutoff)) = _
  unfold fusedThetaProfileScaleDefect
  rw [← thetaProfileHatJ_logShift, ← map_smul, ← map_sub]
  rfl

/-- The stationary-`H` incidence coefficient appearing in the full-source
pairing. -/
def stationaryHSourceIncidenceCoefficient : ℝ :=
  Real.sqrt
    (slotProbability H NativeHilbertFoldObstruction.hSlotZero)

/-- Exact complex source/normal pairing before role transport.  This is the
finite incidence calculation that the detail-only route erased. -/
theorem inner_fusedUncolouredThetaScaleDefect_fullSourceSeed
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    inner ℂ (fusedUncolouredThetaScaleDefect cutoff a scalar)
        (thetaSourceOccurrenceSeed (fusedThetaSourceProfile cutoff)) =
      (stationaryHSourceIncidenceCoefficient : ℂ) *
        inner ℂ (fusedThetaProfileScaleDefect cutoff a scalar)
          (fusedThetaSourceProfile cutoff) := by
  rw [fusedUncolouredThetaScaleDefect_eq_hatJ]
  change
    inner ℂ
        (thetaProfileOccurrenceWCLM 0
          (thetaProfileHatJ 0
            (fusedThetaProfileScaleDefect cutoff a scalar)))
        (thetaSourceOccurrenceSeed (fusedThetaSourceProfile cutoff)) = _
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change
    inner ℂ
        (thetaProfileHatJ 0
          (fusedThetaProfileScaleDefect cutoff a scalar))
        (thetaProfileOccurrenceP 0
          (thetaSourceOccurrenceSeed (fusedThetaSourceProfile cutoff))) = _
  rw [thetaProfileOccurrenceP_sourceSeed]
  rw [inner_smul_right]
  unfold stationaryHSourceIncidenceCoefficient
  rw [(thetaProfileHatJ 0).inner_map_map]

/-- The same formula after both vectors are transported to the physical
boundary role. -/
theorem inner_fusedRoleTransportScaleDefect_fullSourceOccurrence
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    inner ℂ (fusedRoleTransportScaleDefect cutoff 0 a scalar)
        (fusedBoundaryRoleFullThetaSourceOccurrence cutoff) =
      (stationaryHSourceIncidenceCoefficient : ℂ) *
        inner ℂ (fusedThetaProfileScaleDefect cutoff a scalar)
          (fusedThetaSourceProfile cutoff) := by
  rw [fusedRoleTransportScaleDefect_eq_transport_uncoloured]
  unfold fusedBoundaryRoleFullThetaSourceOccurrence
  rw [(thetaProfileArithmeticScaleRoleTransport
    0 .archimedean .boundary).inner_map_map]
  exact inner_fusedUncolouredThetaScaleDefect_fullSourceSeed
    cutoff a scalar

/-! ## The full-source physical incidence block -/

def fusedFullThetaSourceOccurrenceIncidenceCurrent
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
        fusedBoundaryRoleFullThetaSourceOccurrence cutoff

def fusedFullThetaSourceNormalOccurrenceCorrelation
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) : ℝ :=
  4 * (inner ℂ
    (fusedRoleTransportScaleDefect cutoff 0 a scalar)
    (fusedBoundaryRoleFullThetaSourceOccurrence cutoff)).re

/-- The occurrence correlation is the real part of the exact continuous
theta source/normal pairing, with only the fixed Hat incidence coefficient. -/
theorem fusedFullThetaSourceNormalOccurrenceCorrelation_eq_profile
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    fusedFullThetaSourceNormalOccurrenceCorrelation cutoff a scalar =
      4 * stationaryHSourceIncidenceCoefficient *
        (inner ℂ (fusedThetaProfileScaleDefect cutoff a scalar)
          (fusedThetaSourceProfile cutoff)).re := by
  unfold fusedFullThetaSourceNormalOccurrenceCorrelation
  rw [inner_fusedRoleTransportScaleDefect_fullSourceOccurrence]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- The exact profile formula exposes the second kill gate: retaining the
full Hat seed does not by itself mix the erased energy roles with the source
role, so the physical occurrence correlation is still zero. -/
theorem fusedFullThetaSourceNormalOccurrenceCorrelation_eq_zero
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    fusedFullThetaSourceNormalOccurrenceCorrelation cutoff a scalar = 0 := by
  rw [fusedFullThetaSourceNormalOccurrenceCorrelation_eq_profile,
    inner_fusedThetaProfileScaleDefect_source_eq_zero]
  simp

theorem physicalIncidenceEnergy_fusedFullThetaSourceOccurrence_eq
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleIncidenceEnergy
        (fusedFullThetaSourceOccurrenceIncidenceCurrent cutoff a scalar) =
      2 * ‖fusedRoleTransportScaleDefect cutoff 0 a scalar -
        fusedBoundaryRoleFullThetaSourceOccurrence cutoff‖ ^ 2 := by
  have hnormal :
      fusedFullThetaSourceOccurrenceIncidenceCurrent cutoff a scalar .scale -
          fusedFullThetaSourceOccurrenceIncidenceCurrent cutoff a scalar
            .boundaryReturn =
        fusedRoleTransportScaleDefect cutoff 0 a scalar -
          fusedBoundaryRoleFullThetaSourceOccurrence cutoff := by
    unfold fusedFullThetaSourceOccurrenceIncidenceCurrent
      fusedRoleTransportScaleDefect
    module
  rw [physicalRoleScaleIncidenceEnergy_eq]
  rw [hnormal]

set_option maxHeartbeats 1000000 in
/-- Exact finite source-aware Gram expansion.  Unlike the detail-only block,
the cross term is retained and has the explicit profile formula above. -/
theorem physicalIncidenceEnergy_fusedFullThetaSourceOccurrence_expansion
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleIncidenceEnergy
        (fusedFullThetaSourceOccurrenceIncidenceCurrent cutoff a scalar) =
      physicalRoleScaleIncidenceEnergy
          (fusedRoleTransportIncidenceCurrent cutoff 0 a scalar) +
        2 * ‖fusedThetaSourceProfile cutoff‖ ^ 2 -
        fusedFullThetaSourceNormalOccurrenceCorrelation cutoff a scalar := by
  rw [physicalIncidenceEnergy_fusedFullThetaSourceOccurrence_eq,
    physicalIncidenceEnergy_fusedRoleTransport_eq]
  unfold fusedFullThetaSourceNormalOccurrenceCorrelation
  rw [← norm_fusedBoundaryRoleFullThetaSourceOccurrence]
  simp only [pow_two]
  rw [norm_sub_mul_self (𝕜 := ℂ)]
  rw [RCLike.re_eq_complex_re]
  ring

theorem physicalIncidenceEnergy_fusedFullThetaSourceOccurrence_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    0 ≤ physicalRoleScaleIncidenceEnergy
      (fusedFullThetaSourceOccurrenceIncidenceCurrent cutoff a scalar) := by
  exact physicalRoleScaleIncidenceEnergy_nonnegative _

/-- Consequently this candidate is another orthogonal direct sum, now for
the coefficient-role reason rather than the Hat-detail reason. -/
theorem physicalIncidenceEnergy_fusedFullThetaSourceOccurrence_directSum
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (scalar : ℂ) :
    physicalRoleScaleIncidenceEnergy
        (fusedFullThetaSourceOccurrenceIncidenceCurrent cutoff a scalar) =
      physicalRoleScaleIncidenceEnergy
          (fusedRoleTransportIncidenceCurrent cutoff 0 a scalar) +
        2 * ‖fusedThetaSourceProfile cutoff‖ ^ 2 := by
  rw [physicalIncidenceEnergy_fusedFullThetaSourceOccurrence_expansion,
    fusedFullThetaSourceNormalOccurrenceCorrelation_eq_zero, sub_zero]

/-! ## Constructive certificate -/

structure FusedHodgeFullThetaSourceOccurrenceGreenCertificate : Prop where
  sourceNontrivial :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau),
      0 < cutoff.radius →
        fusedBoundaryRoleFullThetaSourceOccurrence cutoff ≠ 0
  correlationFormula :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      fusedFullThetaSourceNormalOccurrenceCorrelation cutoff a scalar =
        4 * stationaryHSourceIncidenceCoefficient *
          (inner ℂ (fusedThetaProfileScaleDefect cutoff a scalar)
            (fusedThetaSourceProfile cutoff)).re
  exactPolarization :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      physicalRoleScaleIncidenceEnergy
          (fusedFullThetaSourceOccurrenceIncidenceCurrent cutoff a scalar) =
        physicalRoleScaleIncidenceEnergy
            (fusedRoleTransportIncidenceCurrent cutoff 0 a scalar) +
          2 * ‖fusedThetaSourceProfile cutoff‖ ^ 2 -
          fusedFullThetaSourceNormalOccurrenceCorrelation cutoff a scalar
  positive :
    ∀ {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
      (a : ℝ) (scalar : ℂ),
      0 ≤ physicalRoleScaleIncidenceEnergy
        (fusedFullThetaSourceOccurrenceIncidenceCurrent cutoff a scalar)

theorem fusedHodgeFullThetaSourceOccurrenceGreenCertificate :
    FusedHodgeFullThetaSourceOccurrenceGreenCertificate where
  sourceNontrivial :=
    fusedBoundaryRoleFullThetaSourceOccurrence_ne_zero_of_radius_pos
  correlationFormula :=
    fusedFullThetaSourceNormalOccurrenceCorrelation_eq_profile
  exactPolarization :=
    physicalIncidenceEnergy_fusedFullThetaSourceOccurrence_expansion
  positive :=
    physicalIncidenceEnergy_fusedFullThetaSourceOccurrence_nonnegative

end

end NativeCanonicalEulerFusedHodgeFullThetaSourceOccurrenceGreen
end AnalyticEEP
end HatHull
end EEPRH
