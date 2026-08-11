import EEPRH.AnalyticEEP.NativeEulerCAPMellinPositiveComparison
import EEPRH.AnalyticEEP.NativeEulerCAPSameCurrentPositiveGreen

/-!
# Primitive positive CAP/Mellin factorization: exact boundary

The same-current comparison constructs the signed scale flux

`(1 - m_s^2) * ‖readout f‖^2`

without a sign assumption.  This file records exactly what a genuinely
positive primitive factorization would have to add.

The first half is carrier-independent: representing the signed flux as the
squared norm of a Hilbert detail is equivalent to nonnegativity.  The reverse
direction is included only as a diagnostic and uses the already-labelled
radial square-root construction; it is not claimed to arise from CAP
incidence.

The second half checks the concrete boundary-detail candidate already
constructed from authenticated Hat occurrences.  When the Euler boundary
closes this detail vanishes.  Hence identifying its energy with the scale
flux on a nonzero visible current is itself equivalent to centeredness.  This
proves that the final positive detail cannot be obtained from that
boundary-only occurrence seed: an additional arithmetic source/collar Gram
row would have to be derived independently.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPPrimitivePositiveFactorizationBoundary

open scoped RealInnerProductSpace
open MeasureTheory
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPMellinPositiveComparison
open NativeEulerCAPPrimitiveBalancedGreenRouting
open NativeEulerCAPSameCurrentPositiveGreen
open NativeEulerCAPSourceFacingColligation
open NativeEulerMellinCrossCarrierFactorization
open NativePhaseHolomorphy
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiMellinProbabilityProjection
open NativeXiMellinSelectionBoundary
open NativeXiMellinWeightedReadout

noncomputable section

/-! ## Abstract positive-square classification -/

/-- A positive-square realization of the already-constructed signed
CAP/Mellin scale flux.  No claim of primitive provenance is built into this
logical classifier. -/
def HasCAPMellinPositiveSquare
    (point : SpectralPoint)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) : Prop :=
  ∃ detail : SpectralHatHilbert,
    parameterWeightedVisibleScaleFlux point state = ‖detail‖ ^ 2

/-- Every positive-square realization makes the signed flux nonnegative. -/
theorem scaleFlux_nonnegative_of_positiveSquare
    {point : SpectralPoint}
    {state : Lp EuclideanPhase 2 weightedLargeTimeMeasure}
    (hfactor : HasCAPMellinPositiveSquare point state) :
    0 ≤ parameterWeightedVisibleScaleFlux point state := by
  rcases hfactor with ⟨detail, hdetail⟩
  rw [hdetail]
  exact sq_nonneg _

/-- Diagnostic converse.  This manufactures a radial square root of the
desired defect and therefore must not be used as the primitive construction. -/
theorem positiveSquare_of_scaleFlux_nonnegative
    {point : SpectralPoint}
    {state : Lp EuclideanPhase 2 weightedLargeTimeMeasure}
    (hflux : 0 ≤ parameterWeightedVisibleScaleFlux point state) :
    HasCAPMellinPositiveSquare point state := by
  refine ⟨radialSpectralDetail
      (parameterWeightedVisibleScaleFlux point state), ?_⟩
  exact (norm_radialSpectralDetail_sq hflux).symm

/-- Logical classification only: existence of some positive square is exactly
nonnegativity of the signed coefficient.  The reverse implication above is
not incidence-derived. -/
theorem hasCAPMellinPositiveSquare_iff_nonnegative
    (point : SpectralPoint)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    HasCAPMellinPositiveSquare point state ↔
      0 ≤ parameterWeightedVisibleScaleFlux point state :=
  ⟨scaleFlux_nonnegative_of_positiveSquare,
    positiveSquare_of_scaleFlux_nonnegative⟩

/-- No positive Hilbert square can represent the scale flux strictly to the
right of the center when the visible readout is nonzero. -/
theorem no_positiveSquare_of_half_lt
    (point : SpectralPoint)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure)
    (hread : weightedMellinReadout state ≠ 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    ¬ HasCAPMellinPositiveSquare point state := by
  intro hfactor
  have hflux : 0 ≤ parameterWeightedVisibleScaleFlux point state :=
    scaleFlux_nonnegative_of_positiveSquare hfactor
  have hleft : point.1 ≤ (1 / 2 : ℝ) :=
    (zero_le_parameterWeightedVisibleScaleFlux_iff
      point state hread).mp hflux
  linarith

/-! ## The authenticated boundary-only detail cannot be the missing square -/

/-- Equality proposed by the boundary-only primitive occurrence candidate:
its authenticated positive detail energy would have to equal the independently
constructed signed CAP/Mellin scale flux. -/
def BoundarySeedRealizesCAPMellinScaleFlux
    (cutoff depth : ℕ)
    (point : SpectralPoint)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) : Prop :=
  parameterWeightedVisibleScaleFlux point state =
    ‖primitiveBalancedGreenDetail cutoff point depth‖ ^ 2

/-- At a closed Euler boundary and a nonzero visible current, the
boundary-seed energy match forces the hierarchy multiplier to be one. -/
theorem multiplier_eq_one_of_boundarySeed_match_of_boundary_zero
    {cutoff depth : ℕ}
    {point : SpectralPoint}
    {state : Lp EuclideanPhase 2 weightedLargeTimeMeasure}
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hread : weightedMellinReadout state ≠ 0)
    (hmatch : BoundarySeedRealizesCAPMellinScaleFlux
      cutoff depth point state) :
    hierarchyMultiplier point = 1 := by
  have hdetail :
      primitiveBalancedGreenDetail cutoff point depth = 0 :=
    primitiveBalancedGreenDetail_eq_zero_of_boundary_zero hboundary
  rw [BoundarySeedRealizesCAPMellinScaleFlux, hdetail, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0)] at hmatch
  unfold parameterWeightedVisibleScaleFlux at hmatch
  have hnorm : 0 < ‖weightedMellinReadout state‖ :=
    norm_pos_iff.mpr hread
  have hnormsq : 0 < ‖weightedMellinReadout state‖ ^ 2 :=
    sq_pos_of_pos hnorm
  have hmpos : 0 < hierarchyMultiplier point :=
    hierarchyMultiplier_pos point
  have hsquare : hierarchyMultiplier point ^ 2 = 1 := by
    nlinarith
  nlinarith

/-- Consequently the boundary-only candidate realizes the scale flux at a
nonzero closed state only on the centered line. -/
theorem centered_of_boundarySeed_match_of_boundary_zero
    {cutoff depth : ℕ}
    {point : SpectralPoint}
    {state : Lp EuclideanPhase 2 weightedLargeTimeMeasure}
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hread : weightedMellinReadout state ≠ 0)
    (hmatch : BoundarySeedRealizesCAPMellinScaleFlux
      cutoff depth point state) :
    point.1 = (1 / 2 : ℝ) := by
  exact (hierarchyMultiplier_eq_one_iff_centered point).mp
    (multiplier_eq_one_of_boundarySeed_match_of_boundary_zero
      hboundary hread hmatch)

/-- In particular, the authenticated boundary-only occurrence seed cannot
supply the requested positive factorization at a strict-right closed state. -/
theorem no_boundarySeed_match_of_boundary_zero_of_half_lt
    {cutoff depth : ℕ}
    {point : SpectralPoint}
    {state : Lp EuclideanPhase 2 weightedLargeTimeMeasure}
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hread : weightedMellinReadout state ≠ 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    ¬ BoundarySeedRealizesCAPMellinScaleFlux
      cutoff depth point state := by
  intro hmatch
  have hcenter : point.1 = (1 / 2 : ℝ) :=
    centered_of_boundarySeed_match_of_boundary_zero
      hboundary hread hmatch
  linarith

/-! ## Universal native-zero boundary -/

/-- Every native Xi zero has some positive-square realization of its
constructed CAP/Mellin scale flux. -/
def EveryNativeXiZeroHasCAPMellinPositiveSquare : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      HasCAPMellinPositiveSquare (sigma, tau)
        (weightedPairedMellinL2State sigma tau)

/-- Universal positive-square realization is exactly universal
nonnegativity.  The reverse direction remains the diagnostic manufactured
square-root route, not a primitive incidence construction. -/
theorem everyPositiveSquare_iff_everyNonnegativeScaleFlux :
    EveryNativeXiZeroHasCAPMellinPositiveSquare ↔
      EveryNativeXiZeroHasNonnegativeCAPMellinScaleFlux := by
  constructor
  · intro hpositive sigma tau hzero
    exact scaleFlux_nonnegative_of_positiveSquare
      (hpositive sigma tau hzero)
  · intro hflux sigma tau hzero
    exact positiveSquare_of_scaleFlux_nonnegative
      (hflux sigma tau hzero)

/-- Exact final classification: universal positive-square realization at
native Xi zeros has the same logical strength as Mellin-mode selection. -/
theorem everyPositiveSquare_iff_nativeXiMellinModeSelection :
    EveryNativeXiZeroHasCAPMellinPositiveSquare ↔
      NativeXiMellinModeSelection := by
  rw [everyPositiveSquare_iff_everyNonnegativeScaleFlux,
    everyNonnegativeCAPMellinScaleFlux_iff_nativeXiMellinModeSelection]

/-- At one native Xi zero, a positive-square factorization of the canonical
Euler--Mellin current is exactly the forward centered-half-plane inequality.
This is a classification theorem, not a primitive construction of the
square. -/
theorem positiveSquare_weightedState_iff_left_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    HasCAPMellinPositiveSquare (sigma, tau)
        (weightedPairedMellinL2State sigma tau) ↔
      sigma ≤ (1 / 2 : ℝ) := by
  rw [hasCAPMellinPositiveSquare_iff_nonnegative]
  exact zero_le_weightedState_scaleFlux_iff_of_nativeXiEEP_eq_zero hzero

/-- Universal positive-square realization has exactly the native
critical-line content.  Reflection supplies the reverse centered inequality;
no primitive CAP factorization is manufactured here. -/
theorem everyPositiveSquare_iff_nativeXiCriticalLine :
    EveryNativeXiZeroHasCAPMellinPositiveSquare ↔
      NativeRiemannReduction.NativeXiCriticalLineLaw := by
  rw [everyPositiveSquare_iff_nativeXiMellinModeSelection]
  exact nativeXiMellinModeSelection_iff_criticalLine

/-- A primitive proof of universal positive-square realization would close
the existing exact reduction to Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_everyPositiveSquare
    (hpositive : EveryNativeXiZeroHasCAPMellinPositiveSquare) :
    RiemannHypothesis :=
  NativeRiemannReduction.riemannHypothesis_of_nativeXiCriticalLine
    (everyPositiveSquare_iff_nativeXiCriticalLine.mp hpositive)

end

end NativeEulerCAPPrimitivePositiveFactorizationBoundary
end AnalyticEEP
end HatHull
end EEPRH
