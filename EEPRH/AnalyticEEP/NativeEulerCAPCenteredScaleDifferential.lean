import EEPRH.AnalyticEEP.NativeEulerCAPArithmeticPositiveKernelAttempt
import EEPRH.AnalyticEEP.NativeEulerCAPPrimitiveReservoirIncidence

/-!
# The authenticated centered CAP scale differential

Exact source transport cannot be the positive CAP differential: the
authenticated theta router makes every source--target seam mismatch zero.
The nontrivial differential already forced by the Hat/Fold hierarchy is the
vertical side of the Fold-by-scale prism, namely

`Fold-graded hierarchy motion - uniform hierarchy motion`.

This file packages that current as the centered scale differential and proves
the properties needed to distinguish it from the failed transport-seam
candidate:

* it is defined on all `5 * 22 = 110` authenticated role occurrences;
* its Fold coboundary is the forced collar/exterior trace;
* its primitive, Archimedean, and pole coordinates vanish, while its collar
  and exterior coordinates carry the degree excesses `1` and `2`;
* the fixed authenticated occurrence norm is nonnegative and vanishes, for a
  nonzero collar, exactly on the centered line;
* Green pairing its collar with the opposite endpoint factor `1 + m_s`
  produces the exact signed Mellin scale coefficient `1 - m_s^2`; and
* it is strictly different from the raw transport mismatch away from the
  center.

The final comparison is deliberately explicit.  A positive square cannot
equal the signed scale flux on a strict-right nonzero mode.  Therefore this
construction supplies the missing *nontrivial centered differential*, but a
global RH-closing Green theorem would still have to explain, from independent
arithmetic incidence, why only the appropriate oriented flux is presented at
an Euler zero.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPCenteredScaleDifferential

open scoped RealInnerProductSpace
open MeasureTheory
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPArithmeticPositiveKernelAttempt
open NativeEulerCAPArithmeticScaleIncidence
open NativeEulerCAPAuthenticatedThetaRouter
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPMellinPositiveComparison
open NativeEulerCAPPrimitiveReservoirIncidence
open NativeEulerCAPThetaTailGluing
open NativeEulerMellinCrossCarrierFactorization
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeIntrinsicEulerCAPCurrent
open NativePhaseHolomorphy
open NativeSpectralEulerHalfPlane
open NativeXiMellinProbabilityProjection
open NativeXiMellinWeightedReadout

noncomputable section

/-! ## The nontrivial scale/cross-role differential -/

/-- One authenticated coordinate of the centered scale differential. -/
abbrev AuthenticatedCenteredScaleCoordinate := ArithmeticScaleFace

/-- The complete differential carrier has one coordinate for each of the five
Euler roles over each of the twenty-two authenticated CAP occurrences. -/
theorem card_authenticatedCenteredScaleCoordinate :
    Fintype.card AuthenticatedCenteredScaleCoordinate = 110 := by
  exact card_arithmeticScaleFace

/-- The centered scale differential is the vertical side current of the
Fold-by-scale prism: Fold-graded motion minus uniform motion. -/
def centeredScaleDifferential
    (cutoff : ℕ) (point : SpectralPoint) :
    AuthenticatedCenteredScaleCoordinate → PhaseScalar :=
  primitiveReservoirSideCurrent cutoff point

/-- Its cellular boundary is the forced source/collar trace at every one of
the forty-four authenticated Fold cells. -/
theorem centeredScaleDifferential_coboundary
    (cutoff : ℕ) (point : SpectralPoint) :
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (centeredScaleDifferential cutoff point) =
      fun cell => primitiveReservoirBoundaryTrace cutoff point cell.1 := by
  exact primitiveReservoir_coboundary_eq_trace cutoff point

@[simp]
theorem centeredScaleDifferential_prime
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    centeredScaleDifferential cutoff point (0, occurrence) = 0 := by
  exact primitiveReservoirSideCurrent_prime cutoff point occurrence

@[simp]
theorem centeredScaleDifferential_archimedean
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    centeredScaleDifferential cutoff point (1, occurrence) = 0 := by
  exact primitiveReservoirSideCurrent_archimedean cutoff point occurrence

@[simp]
theorem centeredScaleDifferential_pole
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    centeredScaleDifferential cutoff point (2, occurrence) = 0 := by
  exact primitiveReservoirSideCurrent_pole cutoff point occurrence

/-- The degree-two Fold contributes one excess copy to the collar. -/
@[simp]
theorem centeredScaleDifferential_collar
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    centeredScaleDifferential cutoff point (3, occurrence) =
      hierarchyScaleCoefficient point *
        junctionCollarSource cutoff (spectralPointComplex point) := by
  exact primitiveReservoirSideCurrent_collar cutoff point occurrence

/-- The degree-three Fold contributes two excess copies to the exterior. -/
@[simp]
theorem centeredScaleDifferential_boundary
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    centeredScaleDifferential cutoff point (4, occurrence) =
      (hierarchyScaleCoefficient point + hierarchyScaleCoefficient point) *
        junctionBoundarySource cutoff (spectralPointComplex point) := by
  exact primitiveReservoirSideCurrent_boundary cutoff point occurrence

/-! ## Fixed positive energy and exact centeredness -/

/-- Fixed positive occurrence energy of the centered differential.  The
metric is the authenticated reciprocal-child-count Hilbert metric and is not
chosen from a desired spectral defect. -/
def centeredScaleDifferentialEnergy
    (cutoff : ℕ) (point : SpectralPoint) : ℝ :=
  primitiveReservoirPositiveEnergy cutoff point

theorem centeredScaleDifferentialEnergy_nonnegative
    (cutoff : ℕ) (point : SpectralPoint) :
    0 ≤ centeredScaleDifferentialEnergy cutoff point := by
  exact primitiveReservoirPositiveEnergy_nonnegative cutoff point

/-- A centered hierarchy has no vertical Fold-by-scale side. -/
theorem centeredScaleDifferentialEnergy_eq_zero_of_centered
    (cutoff : ℕ) {point : SpectralPoint}
    (hcenter : point.1 = (1 / 2 : ℝ)) :
    centeredScaleDifferentialEnergy cutoff point = 0 := by
  exact primitiveReservoirPositiveEnergy_eq_zero_of_centered cutoff hcenter

/-- With a nonzero native collar, vanishing of the centered differential is
equivalent to the centered line. -/
theorem centeredScaleDifferentialEnergy_eq_zero_iff_centered
    {cutoff : ℕ} {point : SpectralPoint}
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0) :
    centeredScaleDifferentialEnergy cutoff point = 0 ↔
      point.1 = (1 / 2 : ℝ) := by
  exact primitiveReservoirPositiveEnergy_eq_zero_iff_centered hcollar

/-- Equivalently, the authenticated centered differential carries strictly
positive energy at every noncentered parameter with nonzero collar. -/
theorem centeredScaleDifferentialEnergy_pos_iff_not_centered
    {cutoff : ℕ} {point : SpectralPoint}
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0) :
    0 < centeredScaleDifferentialEnergy cutoff point ↔
      point.1 ≠ (1 / 2 : ℝ) := by
  exact primitiveReservoirPositiveEnergy_pos_iff_not_centered hcollar

/-! ## Green endpoint pairing -/

/-- Pairing the first-order centered differential with the opposite endpoint
factor produces the exact degree-two signed scale coefficient. -/
theorem centeredScaleDifferential_greenPair_collar
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    thetaCAPCollarGreenGain point *
        centeredScaleDifferential cutoff point (3, occurrence) =
      phaseRealScale (1 - hierarchyMultiplier point ^ 2) *
        junctionCollarSource cutoff (spectralPointComplex point) := by
  exact thetaCAPCollarGreenGain_mul_primitiveCollar
    cutoff point occurrence

/-- The same construction retains the degree-three endpoint polynomial at
the exterior boundary. -/
theorem centeredScaleDifferential_greenPair_boundary
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    thetaCAPBoundaryGreenGain point *
        centeredScaleDifferential cutoff point (4, occurrence) =
      phaseRealScale (1 - hierarchyMultiplier point ^ 3) *
        junctionBoundarySource cutoff (spectralPointComplex point) := by
  exact thetaCAPBoundaryGreenGain_mul_primitiveBoundary
    cutoff point occurrence

/-! ## Separation from the failed transport-seam differential -/

/-- Exact source transport has zero mismatch, whereas the centered scale
differential has positive energy away from the center. -/
theorem rawSeamEnergy_lt_centeredScaleDifferentialEnergy_of_not_centered
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus)
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0)
    (hnotcentered : point.1 ≠ (1 / 2 : ℝ)) :
    authenticatedThetaCAPSeamMismatchEnergy cutoff point annulus <
      centeredScaleDifferentialEnergy cutoff point := by
  rw [authenticatedThetaCAPSeamMismatchEnergy_eq_zero]
  exact
    (centeredScaleDifferentialEnergy_pos_iff_not_centered hcollar).2
      hnotcentered

/-! ## Exact remaining positive-Green boundary -/

/-- On a strict-right nonzero Mellin mode, the centered differential's fixed
positive energy cannot equal the signed parameter-weighted scale flux.  This
is the exact orientation boundary a global Green/colligation theorem must
resolve; it is not a failure of the differential itself. -/
theorem centeredScaleDifferentialEnergy_ne_scaleFlux_of_half_lt
    (cutoff : ℕ) (point : SpectralPoint)
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure)
    (hread : weightedMellinReadout state ≠ 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    centeredScaleDifferentialEnergy cutoff point ≠
      parameterWeightedVisibleScaleFlux point state := by
  intro hmatch
  have henergy : 0 ≤ centeredScaleDifferentialEnergy cutoff point :=
    centeredScaleDifferentialEnergy_nonnegative cutoff point
  have hflux : 0 ≤ parameterWeightedVisibleScaleFlux point state := by
    rw [← hmatch]
    exact henergy
  have hleft : point.1 ≤ (1 / 2 : ℝ) :=
    (zero_le_parameterWeightedVisibleScaleFlux_iff
      point state hread).mp hflux
  linarith

/-- On the centered line both the primitive centered-differential energy and
the signed scale flux vanish. -/
theorem centeredScaleDifferentialEnergy_eq_scaleFlux_of_centered
    (cutoff : ℕ) {point : SpectralPoint}
    (state : Lp EuclideanPhase 2 weightedLargeTimeMeasure)
    (hcenter : point.1 = (1 / 2 : ℝ)) :
    centeredScaleDifferentialEnergy cutoff point =
      parameterWeightedVisibleScaleFlux point state := by
  rw [centeredScaleDifferentialEnergy_eq_zero_of_centered cutoff hcenter]
  have hm : hierarchyMultiplier point = 1 :=
    (hierarchyMultiplier_eq_one_iff_centered point).2 hcenter
  simp [parameterWeightedVisibleScaleFlux, hm]

end

end NativeEulerCAPCenteredScaleDifferential
end AnalyticEEP
end HatHull
end EEPRH
