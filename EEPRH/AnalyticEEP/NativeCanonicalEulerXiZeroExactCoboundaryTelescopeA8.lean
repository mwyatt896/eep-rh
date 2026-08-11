import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroAllDepthContractionA7

/-!
# Gate A8: exact coboundary telescope feasibility

The horizontal affine radius cocycle lives in the positive occurrence
Hilbert space.  The A6 augmented boundary lands first in the complex
2,430-edge/source carrier, while the A5 transport lands in the unpromoted
occurrence carrier.  This file inserts the already authenticated boundary
role transport and positive CAP promotion explicitly; no scalar-ring cast is
missing because all maps involved are already complex linear.

The resulting A8 boundary read is still source-only.  Its exact normal form
shows that the horizontal cocycle is the sum of

* the coherent Duhamel coefficient increment; and
* the oriented stationary-H source coboundary.

The coherent occurrence range and the stationary-H singleton range intersect
only at zero.  Consequently an A6 exact-coboundary witness exists only if the
consecutive Duhamel coefficient defects are equal.  Conversely that equality
does provide the source-only witness.  Thus the proposed A8 construction is
reduced to one explicit analytic-radius equality not supplied by the A6
geometric square.

The purely algebraic horizontal sum is also telescoped by induction.  Its
result is the endpoint difference, not zero.  Vanishing still requires an
endpoint or annihilation theorem.  No asymptotic Stokes closure or RH result
is asserted here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroExactCoboundaryTelescopeA8

open CAPDirectedEdgeCollarAmbiguity
open NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61
open NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64
open NativeCanonicalEulerCollaredAPDuhamelEnergyK63
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeDuhamelFiniteCarrier
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerXiZeroAffineSourceOrbit
open NativeCanonicalEulerXiZeroAllDepthContractionA7
open NativeCanonicalEulerXiZeroAugmentedAffineContinuousPromotionA5
open NativeCanonicalEulerXiZeroAugmentedAffineEdgeCarrier
open NativeCanonicalEulerXiZeroAugmentedCommutingSquareA6
open NativeCanonicalEulerXiZeroCrossClockIncidence
open NativeCanonicalEulerXiZeroMainStokesLocalIncidenceGate
open NativeContinuousThetaCAPHilbertCarrier
open NativeProfileFaithfulHatThetaScaleMemoryColligation

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

/-! ## The correctly typed positive A8 boundary read -/

/-- Promote the A5 occurrence transport through the authenticated boundary
role character and positive CAP metric.  This is the type-correct comparison
map from the augmented complex edge carrier to the horizontal cocycle's
positive occurrence carrier. -/
def a8PositiveAugmentedEdgeRead
    (phase : HMiddleReversePhase) :
    AugmentedAffineEdgeState →L[ℂ]
      PositiveThetaProfileOccurrenceHilbert 0 :=
  (positiveThetaProfileOccurrenceCLM 0).comp
    ((thetaProfileArithmeticScaleRoleTransport
        0 .archimedean .boundary).toContinuousLinearMap.comp
      (stationaryHAffineContinuousPromotion phase))

/-- Despite the positive promotion, the A8 read still depends only on the
independent source fibre. -/
@[simp]
theorem a8PositiveAugmentedEdgeRead_apply
    (phase : HMiddleReversePhase)
    (state : AugmentedAffineEdgeState) :
    a8PositiveAugmentedEdgeRead phase state =
      stationaryHPositiveBoundaryRead state.2 := by
  rw [show a8PositiveAugmentedEdgeRead phase state =
      positiveThetaProfileOccurrenceCLM 0
        (thetaProfileArithmeticScaleRoleTransport
          0 .archimedean .boundary
            (stationaryHAffineContinuousPromotion phase state)) from rfl,
    stationaryHAffineContinuousPromotion_apply,
    positiveThetaProfileOccurrenceCLM_apply]
  rfl

/-- The A6 augmented boundary preserves the source coordinate, so its A8
read has the same source-only normal form. -/
@[simp]
theorem a8PositiveAugmentedBoundaryRead_apply
    (phase : HMiddleReversePhase)
    (state : A6AugmentedFaceState) :
    a8PositiveAugmentedEdgeRead phase
        (a6AugmentedCollaredBoundaryLinear state) =
      stationaryHPositiveBoundaryRead state.2 := by
  rw [a8PositiveAugmentedEdgeRead_apply,
    a6AugmentedCollaredBoundaryLinear_source]

/-! ## Canonical oriented source seam and its exact remainder -/

/-- The continuous stationary-H coefficient stored at one analytic radius. -/
def a8CanonicalStationaryHSourceProfile
    (sigma tau : ℝ) (radius : ℕ) :
    StationaryHSourceEdgeFiber :=
  fusedCrossRoleThetaSourceProfile
    (canonicalFusedHodgeThetaCutoffNat sigma tau radius)

theorem a8CanonicalStationaryHSourceProfile_read
    (sigma tau : ℝ) (radius : ℕ) :
    stationaryHPositiveBoundaryRead
        (a8CanonicalStationaryHSourceProfile sigma tau radius) =
      canonicalK64PositiveThetaSourceOccurrence sigma tau radius := by
  exact stationaryHPositiveBoundaryRead_canonical _

/-- The canonical A8 face seam uses the literal 180-face horizontal
increment and the outward-oriented source difference `source_r-source_(r+1)`.
The first coordinate is retained even though the current A6 read is blind to
it. -/
def a8CanonicalOrientedSourceSeam
    (sigma tau : ℝ) (radius depth : ℕ) :
    A6AugmentedFaceState :=
  (canonicalCrossClockRadiusFaceIncrement sigma tau radius depth,
    a8CanonicalStationaryHSourceProfile sigma tau radius -
      a8CanonicalStationaryHSourceProfile sigma tau (radius + 1))

theorem a8CanonicalOrientedSourceSeam_read
    (phase : HMiddleReversePhase)
    (sigma tau : ℝ) (radius depth : ℕ) :
    a8PositiveAugmentedEdgeRead phase
        (a6AugmentedCollaredBoundaryLinear
          (a8CanonicalOrientedSourceSeam sigma tau radius depth)) =
      canonicalK64PositiveThetaSourceOccurrence sigma tau radius -
        canonicalK64PositiveThetaSourceOccurrence
          sigma tau (radius + 1) := by
  rw [a8PositiveAugmentedBoundaryRead_apply]
  change stationaryHPositiveBoundaryRead
      (a8CanonicalStationaryHSourceProfile sigma tau radius -
        a8CanonicalStationaryHSourceProfile sigma tau (radius + 1)) = _
  rw [map_sub, a8CanonicalStationaryHSourceProfile_read,
    a8CanonicalStationaryHSourceProfile_read]

/-- Exact finite A8 normal form.  The A6 source coboundary accounts for the
affine-source part, leaving the complete coherent Duhamel increment as an
explicit remainder. -/
theorem canonicalRadiusCocycle_eq_duhamelIncrement_add_a8SourceCoboundary
    (phase : HMiddleReversePhase)
    (sigma tau : ℝ) (radius depth : ℕ) :
    canonicalSourceAwareAffineRadiusCocycle sigma tau radius depth =
      (canonicalFusedThetaDuhamelFinitePositiveScaleDefect
          sigma tau (radius + 1) -
        canonicalFusedThetaDuhamelFinitePositiveScaleDefect
          sigma tau radius) +
      a8PositiveAugmentedEdgeRead phase
        (a6AugmentedCollaredBoundaryLinear
          (a8CanonicalOrientedSourceSeam sigma tau radius depth)) := by
  rw [canonicalSourceAwareAffineRadiusCocycle_normalForm,
    a8CanonicalOrientedSourceSeam_read]
  abel

/-! ## The coherent/singleton intersection -/

/-- A coherent K6.1 occurrence and an authenticated stationary-H singleton
can be equal only when both coefficient profiles vanish. -/
theorem coherent_eq_stationaryHPositiveBoundaryRead_iff_zero
    (coherentProfile sourceProfile :
      ContinuousThetaCAPCoefficientHilbert)
    (heq : k61CoherentPositiveOccurrenceSynthesis coherentProfile =
      stationaryHPositiveBoundaryRead sourceProfile) :
    coherentProfile = 0 ∧ sourceProfile = 0 := by
  have hsource : sourceProfile = 0 := by
    by_contra hsource
    exact
      (positiveRoleTransportSourceSeed_not_mem_coherentRange
        sourceProfile hsource) ⟨coherentProfile, heq⟩
  constructor
  · apply k61CoherentPositiveOccurrenceSynthesis_injective
    rw [map_zero, heq, hsource, map_zero]
  · exact hsource

/-! ## Exact-coboundary feasibility equivalence -/

/-- A type-correct A8 exact-coboundary witness through the compiled A6
augmented boundary. -/
def A8ExactCoboundaryAt
    (phase : HMiddleReversePhase)
    (sigma tau : ℝ) (radius depth : ℕ) : Prop :=
  ∃ seam : A6AugmentedFaceState,
    a8PositiveAugmentedEdgeRead phase
        (a6AugmentedCollaredBoundaryLinear seam) =
      canonicalSourceAwareAffineRadiusCocycle
        sigma tau radius depth

/-- Any A6 exact-coboundary witness forces the consecutive coefficient-level
Duhamel defects to be equal.  This is the exact missing remainder exposed by
the finite incidence calculation. -/
theorem a8ExactCoboundaryAt_implies_coefficientDefect_eq
    (phase : HMiddleReversePhase)
    (sigma tau : ℝ) (radius depth : ℕ)
    (hexact : A8ExactCoboundaryAt phase sigma tau radius depth) :
    canonicalK63CoefficientDefect sigma tau (radius + 1) =
      canonicalK63CoefficientDefect sigma tau radius := by
  rcases hexact with ⟨seam, hseam⟩
  let nextSource :=
    a8CanonicalStationaryHSourceProfile sigma tau (radius + 1)
  let previousSource :=
    a8CanonicalStationaryHSourceProfile sigma tau radius
  have hseam' :
      stationaryHPositiveBoundaryRead seam.2 =
        canonicalSourceAwareAffineRadiusCocycle
          sigma tau radius depth := by
    simpa using hseam
  have hcoherent :
      k61CoherentPositiveOccurrenceSynthesis
          (canonicalK63CoefficientDefect sigma tau (radius + 1) -
            canonicalK63CoefficientDefect sigma tau radius) =
        stationaryHPositiveBoundaryRead
          (seam.2 + nextSource - previousSource) := by
    rw [map_sub,
      k61CoherentPositiveOccurrenceSynthesis_canonicalK63Defect,
      k61CoherentPositiveOccurrenceSynthesis_canonicalK63Defect,
      map_sub, map_add,
      a8CanonicalStationaryHSourceProfile_read,
      a8CanonicalStationaryHSourceProfile_read]
    rw [hseam', canonicalSourceAwareAffineRadiusCocycle_normalForm]
    abel
  have hzero :=
    (coherent_eq_stationaryHPositiveBoundaryRead_iff_zero
      (canonicalK63CoefficientDefect sigma tau (radius + 1) -
        canonicalK63CoefficientDefect sigma tau radius)
      (seam.2 + nextSource - previousSource) hcoherent).1
  exact sub_eq_zero.mp hzero

/-- Conversely, equality of consecutive Duhamel coefficient defects makes
the canonical oriented source seam an exact A6 witness. -/
theorem a8ExactCoboundaryAt_of_coefficientDefect_eq
    (phase : HMiddleReversePhase)
    (sigma tau : ℝ) (radius depth : ℕ)
    (hdefect : canonicalK63CoefficientDefect sigma tau (radius + 1) =
      canonicalK63CoefficientDefect sigma tau radius) :
    A8ExactCoboundaryAt phase sigma tau radius depth := by
  refine ⟨a8CanonicalOrientedSourceSeam sigma tau radius depth, ?_⟩
  rw [canonicalSourceAwareAffineRadiusCocycle_normalForm,
    a8CanonicalOrientedSourceSeam_read]
  have hduhamel :
      canonicalFusedThetaDuhamelFinitePositiveScaleDefect
          sigma tau (radius + 1) =
        canonicalFusedThetaDuhamelFinitePositiveScaleDefect
          sigma tau radius := by
    rw [← k61CoherentPositiveOccurrenceSynthesis_canonicalK63Defect,
      ← k61CoherentPositiveOccurrenceSynthesis_canonicalK63Defect,
      hdefect]
  rw [hduhamel]
  abel

theorem a8ExactCoboundaryAt_iff_coefficientDefect_eq
    (phase : HMiddleReversePhase)
    (sigma tau : ℝ) (radius depth : ℕ) :
    A8ExactCoboundaryAt phase sigma tau radius depth ↔
      canonicalK63CoefficientDefect sigma tau (radius + 1) =
        canonicalK63CoefficientDefect sigma tau radius := by
  constructor
  · exact a8ExactCoboundaryAt_implies_coefficientDefect_eq
      phase sigma tau radius depth
  · exact a8ExactCoboundaryAt_of_coefficientDefect_eq
      phase sigma tau radius depth

/-! ## Bound-free algebraic telescope -/

/-- The horizontal radius cocycles telescope structurally to the difference
of the endpoint affine occurrence defects.  This theorem performs no
coordinate expansion and uses no norm estimate. -/
theorem sum_canonicalSourceAwareAffineRadiusCocycle
    (sigma tau : ℝ) (terminalRadius depth : ℕ) :
    (∑ radius ∈ Finset.range terminalRadius,
      canonicalSourceAwareAffineRadiusCocycle
        sigma tau radius depth) =
      sourceAwareAffineOccurrenceDefect
          (canonicalSourceAwareAffineOrbitCurrent
            sigma tau terminalRadius depth) -
        sourceAwareAffineOccurrenceDefect
          (canonicalSourceAwareAffineOrbitCurrent sigma tau 0 depth) := by
  induction terminalRadius with
  | zero => simp
  | succ terminalRadius ih =>
      rw [Finset.sum_range_succ, ih]
      unfold canonicalSourceAwareAffineRadiusCocycle
      abel

/-- Stop-condition form: if one can separately certify that a consecutive
coefficient defect changes, then no exact A6 coboundary witness exists at
that radius. -/
theorem no_a8ExactCoboundaryAt_of_coefficientDefect_ne
    (phase : HMiddleReversePhase)
    (sigma tau : ℝ) (radius depth : ℕ)
    (hdefect : canonicalK63CoefficientDefect sigma tau (radius + 1) ≠
      canonicalK63CoefficientDefect sigma tau radius) :
    ¬ A8ExactCoboundaryAt phase sigma tau radius depth := by
  intro hexact
  exact hdefect
    (a8ExactCoboundaryAt_implies_coefficientDefect_eq
      phase sigma tau radius depth hexact)

end

end NativeCanonicalEulerXiZeroExactCoboundaryTelescopeA8
end AnalyticEEP
end HatHull
end EEPRH
