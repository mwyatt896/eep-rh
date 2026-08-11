import EEPRH.AnalyticEEP.NativeXiMellinProbabilityProjection
import EEPRH.AnalyticEEP.NativeXiMellinBoundedSynthesis
import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedThetaRouter

/-!
# Positive Mellin projection versus parameter-weighted CAP scale transport

The weighted Mellin reservoir is a probability Hilbert space.  Its canonical
constant-current projection therefore gives an exact positive Pythagorean
ledger.  This file compares that *same current* with the parameter-weighted
hierarchy transfer used by the Euler--Mellin zero argument.

The comparison is deliberately an identity valid at every spectral point:

`input energy - weighted visible energy`

is the sum of the genuine orthogonal scale-detail energy and the signed scale
flux `(1 - m^2) * visible energy`, where `m` is the hierarchy multiplier.
No zero, half-plane, passivity, or critical-line premise occurs in the
construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPMellinPositiveComparison

open scoped Classical RealInnerProductSpace
open MeasureTheory
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPAuthenticatedThetaRouter
open NativeIntrinsicEulerCAPCurrent
open NativePhaseHolomorphy
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiHolomorphy
open NativeXiMellinEnergy
open NativeXiMellinBoundedSynthesis
open NativeXiMellinProbabilityProjection
open NativeXiMellinSelectionBoundary
open NativeXiMellinWeightedReadout

noncomputable section

/-! ## The canonical weighted visible current -/

/-- Apply the hierarchy multiplier to the canonical constant-current
projection of a weighted Mellin state. -/
def parameterWeightedVisibleState
    (point : SpectralPoint)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    Lp EuclideanPhase 2 weightedLargeTimeMeasure :=
  hierarchyMultiplier point • weightedMellinMeanProjection state

/-- The signed scale flux carried by the canonical visible coefficient. -/
def parameterWeightedVisibleScaleFlux
    (point : SpectralPoint)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) : ℝ :=
  (1 - hierarchyMultiplier point ^ 2) *
    ‖weightedMellinReadout state‖ ^ 2

/-- Exact norm of the parameter-weighted visible current. -/
theorem norm_parameterWeightedVisibleState
    (point : SpectralPoint)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    ‖parameterWeightedVisibleState point state‖ =
      hierarchyMultiplier point * ‖weightedMellinReadout state‖ := by
  rw [parameterWeightedVisibleState, norm_smul, Real.norm_eq_abs,
    abs_of_pos (hierarchyMultiplier_pos point)]
  unfold weightedMellinMeanProjection
  rw [norm_weightedConstantPhaseState]

/-- The exact positive/signed Green decomposition of the same weighted
current.  The first term is a genuine squared norm; all possible expansion
is exposed in the second, signed, incidence-scale term. -/
theorem parameterWeightedVisible_greenLedger
    (point : SpectralPoint)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    ‖state‖ ^ 2 - ‖parameterWeightedVisibleState point state‖ ^ 2 =
      ‖weightedMellinMeanResidual state‖ ^ 2 +
        parameterWeightedVisibleScaleFlux point state := by
  have hpyth := weightedMellinMeanProjection_pythagorean state
  unfold weightedMellinMeanProjection at hpyth
  rw [norm_weightedConstantPhaseState] at hpyth
  have hvisible := norm_parameterWeightedVisibleState point state
  rw [hvisible]
  unfold parameterWeightedVisibleScaleFlux
  nlinarith

/-! ## Exact specialization to the intrinsic Euler--Mellin current -/

/-- The weighted visible state of the intrinsic Euler--Mellin current is the
parameter-scaled constant state carrying its paired Mellin coefficient. -/
theorem parameterWeightedVisibleState_weightedPairedMellinL2State
    (sigma tau : ℝ) :
    parameterWeightedVisibleState (sigma, tau)
        (weightedPairedMellinL2State sigma tau) =
      hierarchyMultiplier (sigma, tau) •
        weightedConstantPhaseState
          (euclideanPairedMellinIntegral (euclideanMk sigma tau)) := by
  unfold parameterWeightedVisibleState
  rw [weightedMellinMeanProjection_weightedState]

/-- Exact positive/signed ledger for the intrinsic Euler--Mellin current. -/
theorem weightedPairedMellinL2State_parameterWeighted_greenLedger
    (sigma tau : ℝ) :
    ‖weightedPairedMellinL2State sigma tau‖ ^ 2 -
        ‖parameterWeightedVisibleState (sigma, tau)
          (weightedPairedMellinL2State sigma tau)‖ ^ 2 =
      ‖weightedMellinMeanResidual
          (weightedPairedMellinL2State sigma tau)‖ ^ 2 +
        (1 - hierarchyMultiplier (sigma, tau) ^ 2) *
          ‖euclideanPairedMellinIntegral
            (euclideanMk sigma tau)‖ ^ 2 := by
  simpa [parameterWeightedVisibleScaleFlux,
    weightedMellinReadout_weightedState] using
    parameterWeightedVisible_greenLedger (sigma, tau)
      (weightedPairedMellinL2State sigma tau)

/-! ## Cross-carrier comparison -/

/-- The Hat output read from a weighted current and then transported through
the parameter-weighted hierarchy. -/
def parameterWeightedMellinHatOutput
    (point : SpectralPoint)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    SpectralHatHilbert :=
  spectralForwardHierarchyTransfer point
    (weightedMellinHatSynthesis state)

/-- For the intrinsic weighted Euler--Mellin current, the cross-carrier
output is exactly the already defined parameter-weighted paired Mellin Hat
mode. -/
theorem parameterWeightedMellinHatOutput_weightedState
    (sigma tau : ℝ) :
    parameterWeightedMellinHatOutput (sigma, tau)
        (weightedPairedMellinL2State sigma tau) =
      spectralForwardHierarchyTransfer (sigma, tau)
        (pairedMellinHatMode sigma tau) := by
  unfold parameterWeightedMellinHatOutput
  rw [weightedMellinHatSynthesis_weightedState]

/-! ## The CAP coefficient is the same signed scale coefficient -/

/-- The Green gain of the authenticated CAP collar produces exactly the
signed coefficient appearing in the positive Mellin comparison.  This is a
coefficient-level identification derived from the primitive collar
incidence law, not a positivity assertion. -/
theorem capCollarCoefficient_eq_parameterWeightedScaleCoefficient
    (point : SpectralPoint) :
    thetaCAPCollarGreenGain point * hierarchyScaleCoefficient point =
      phaseRealScale
        ((parameterWeightedVisibleScaleFlux point
          (weightedConstantPhaseState (1 : EuclideanPhase))) : ℝ) := by
  rw [thetaCAPCollarGreenGain_mul_scaleCoefficient]
  unfold parameterWeightedVisibleScaleFlux
  rw [weightedMellinReadout_constantPhaseState]
  simp [phaseRealScale]

/-- After applying the real coordinate readout, the authenticated CAP collar
coefficient times the visible Mellin energy is exactly the signed flux in the
probability-space Green ledger. -/
theorem capCollarCoefficient_mul_visibleEnergy_eq_scaleFlux
    (point : SpectralPoint)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure) :
    phaseRe
        (thetaCAPCollarGreenGain point *
          hierarchyScaleCoefficient point) *
        ‖weightedMellinReadout state‖ ^ 2 =
      parameterWeightedVisibleScaleFlux point state := by
  rw [thetaCAPCollarGreenGain_mul_scaleCoefficient]
  simp [parameterWeightedVisibleScaleFlux, phaseRealScale]

/-! ## Exact sign boundary -/

/-- For a current with nonzero visible coefficient, nonnegativity of the CAP
scale flux is *exactly* the centered left-half-plane condition. -/
theorem zero_le_parameterWeightedVisibleScaleFlux_iff
    (point : SpectralPoint)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure)
    (hread : weightedMellinReadout state ≠ 0) :
    0 ≤ parameterWeightedVisibleScaleFlux point state ↔
      point.1 ≤ (1 / 2 : ℝ) := by
  have hnorm : 0 < ‖weightedMellinReadout state‖ :=
    norm_pos_iff.mpr hread
  have hnormsq : 0 < ‖weightedMellinReadout state‖ ^ 2 :=
    sq_pos_of_pos hnorm
  have hmpos : 0 < hierarchyMultiplier point :=
    hierarchyMultiplier_pos point
  constructor
  · intro hflux
    have hcoeff : 0 ≤ 1 - hierarchyMultiplier point ^ 2 := by
      unfold parameterWeightedVisibleScaleFlux at hflux
      nlinarith
    have hmle : hierarchyMultiplier point ≤ 1 := by
      nlinarith
    exact (hierarchyMultiplier_le_one_iff point).mp hmle
  · intro hpoint
    have hmle : hierarchyMultiplier point ≤ 1 :=
      (hierarchyMultiplier_le_one_iff point).mpr hpoint
    unfold parameterWeightedVisibleScaleFlux
    exact mul_nonneg (by nlinarith) (sq_nonneg _)

/-- The intrinsic weighted Euler--Mellin current has nonzero canonical
visible coefficient at every native Xi zero. -/
theorem weightedMellinReadout_weightedState_ne_zero_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    weightedMellinReadout
        (weightedPairedMellinL2State sigma tau) ≠ 0 := by
  rw [weightedMellinReadout_weightedState]
  intro heuclidean
  have hphase := congrArg euclideanToPhase heuclidean
  rw [euclideanToPhase_pairedMellinIntegral] at hphase
  exact pairedMellinIntegral_ne_zero_of_nativeXiEEP_eq_zero hzero hphase

/-- At a native Xi zero, nonnegativity of the concrete CAP/Mellin scale flux
is exactly the forward critical-line inequality.  This is the formal
boundary exposed by the comparison, not an additional assumption hidden in
its construction. -/
theorem zero_le_weightedState_scaleFlux_iff_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    0 ≤ parameterWeightedVisibleScaleFlux (sigma, tau)
        (weightedPairedMellinL2State sigma tau) ↔
      sigma ≤ (1 / 2 : ℝ) :=
  zero_le_parameterWeightedVisibleScaleFlux_iff
    (sigma, tau) (weightedPairedMellinL2State sigma tau)
    (weightedMellinReadout_weightedState_ne_zero_of_nativeXiEEP_eq_zero
      hzero)

/-- Universal nonnegativity of the *constructed* CAP/Mellin scale flux at
native Xi zeros. -/
def EveryNativeXiZeroHasNonnegativeCAPMellinScaleFlux : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      0 ≤ parameterWeightedVisibleScaleFlux (sigma, tau)
        (weightedPairedMellinL2State sigma tau)

/-- Exact classification: universal nonnegative CAP/Mellin scale flux is
equivalent to the concrete Mellin-mode selection statement.  Thus the new
positive projection constructs the current and isolates the coefficient,
but primitive incidence would still have to prove this sign in order to
close the RH reduction. -/
theorem everyNonnegativeCAPMellinScaleFlux_iff_nativeXiMellinModeSelection :
    EveryNativeXiZeroHasNonnegativeCAPMellinScaleFlux ↔
      NativeXiMellinModeSelection := by
  constructor
  · intro hflux sigma tau hzero
    have hsigma : sigma ≤ (1 / 2 : ℝ) :=
      (zero_le_weightedState_scaleFlux_iff_of_nativeXiEEP_eq_zero
        hzero).mp (hflux sigma tau hzero)
    exact
      (norm_spectralForwardHierarchyTransfer_le_iff
        (sigma, tau)
        (pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero hzero)).mpr
          hsigma
  · intro hselection sigma tau hzero
    have hsigma : sigma ≤ (1 / 2 : ℝ) :=
      (norm_spectralForwardHierarchyTransfer_le_iff
        (sigma, tau)
        (pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero hzero)).mp
          (hselection sigma tau hzero)
    exact
      (zero_le_weightedState_scaleFlux_iff_of_nativeXiEEP_eq_zero
        hzero).mpr hsigma

end

end NativeEulerCAPMellinPositiveComparison
end AnalyticEEP
end HatHull
end EEPRH
