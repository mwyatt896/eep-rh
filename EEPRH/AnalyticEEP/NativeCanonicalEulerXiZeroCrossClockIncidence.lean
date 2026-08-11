import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroAffineSourceOrbit

/-!
# Primitive cross-clock incidence feasibility gate

The source-aware affine carrier separates two clocks:

* collared AP substitution depth; and
* analytic theta-cutoff radius.

This file constructs the literal horizontal face increment and its 2,430-edge
collared boundary coboundary.  It then tests whether the requested
cross-clock occurrence read can be assembled from the repository's existing
coherent K6.1 synthesis.

The result is a finite no-go theorem at the first radius step.  The horizontal
affine cocycle is not in the coherent occurrence range.  Therefore no
boundary read which factors through that range can satisfy the primitive
cross-clock incidence equation, even at radius zero.  The proof ultimately
uses the already authenticated alternate-H-child separation theorem; it does
not rely on dimension counting or a numerical approximation.

This does not rule out a new genuinely affine boundary read.  It proves that
such a read must retain the stationary-H source fibre outside the K6.1 linear
range.  No telescope, closure, or RH conclusion is asserted here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroCrossClockIncidence

open NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61
open NativeCanonicalEulerCollaredAPDuhamelEnergyK63
open NativeCanonicalEulerCollaredAPDuhamelShallowCarrierK60B
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerFusedHodgeDuhamelFiniteCarrier
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerXiZeroAffineSourceOrbit
open NativeCanonicalEulerXiZeroMainStokesLocalIncidenceGate
open NativeContinuousThetaCAPHilbertCarrier

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-! ## The literal horizontal cellular increment -/

/-- Change in the canonical 180-face parent profile when the analytic cutoff
radius advances once while collared depth is held fixed. -/
def canonicalCrossClockRadiusFaceIncrement
    (sigma tau : ℝ) (radius depth : ℕ) :
    CollaredAPSourceProfileState :=
  (canonicalSourceAwareAffineOrbitCurrent
      sigma tau (radius + 1) depth).shallow.parentProfile -
    (canonicalSourceAwareAffineOrbitCurrent
      sigma tau radius depth).shallow.parentProfile

/-- The associated literal oriented 2,430-edge boundary coboundary. -/
def canonicalCrossClockRadiusEdgeCoboundary
    (sigma tau : ℝ) (radius depth : ℕ) :
    CollaredAPEdgeProfileState :=
  collaredAPBoundaryLinear
    (canonicalCrossClockRadiusFaceIncrement sigma tau radius depth)

/-- A possible read from the complete collared edge carrier into the common
positive occurrence Hilbert space. -/
abbrev CrossClockBoundaryRead :=
  CollaredAPEdgeProfileState →L[ℂ]
    PositiveThetaProfileOccurrenceHilbert 0

/-- The primitive incidence equation at one radius and collared depth. -/
def CrossClockIncidenceAt
    (read : CrossClockBoundaryRead)
    (sigma tau : ℝ) (radius depth : ℕ) : Prop :=
  read (canonicalCrossClockRadiusEdgeCoboundary
      sigma tau radius depth) =
    canonicalSourceAwareAffineRadiusCocycle
      sigma tau radius depth

/-! ## Existing coherent factorization cannot satisfy the equation -/

/-- Existing occurrence reads factor through one continuous coefficient
profile and then the coherent K6.1 occurrence synthesis. -/
def FactorsThroughK61CoherentRange
    (read : CrossClockBoundaryRead) : Prop :=
  ∃ analysis : CollaredAPEdgeProfileState →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert,
    read = k61CoherentPositiveOccurrenceSynthesis.comp analysis

/-- Every canonical finite Duhamel defect belongs to the coherent K6.1
range. -/
theorem canonicalDuhamelDefect_mem_coherentRange
    (sigma tau : ℝ) (radius : ℕ) :
    canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau radius ∈
      Set.range k61CoherentPositiveOccurrenceSynthesis := by
  refine ⟨canonicalK63CoefficientDefect sigma tau radius, ?_⟩
  exact
    k61CoherentPositiveOccurrenceSynthesis_canonicalK63Defect
      sigma tau radius

/-- The first horizontal affine radius cocycle is outside the coherent K6.1
range at every collared depth.  If it were coherent, linearity together with
the coherent Duhamel increments and the coherent zero-radius source would
force the noncoherent radius-one stationary-H source into the same range,
contradicting the compiled alternate-H-child separation theorem. -/
theorem canonicalSourceAwareAffineRadiusCocycle_zero_not_mem_coherentRange
    (sigma tau : ℝ) (depth : ℕ) :
    canonicalSourceAwareAffineRadiusCocycle sigma tau 0 depth ∉
      Set.range k61CoherentPositiveOccurrenceSynthesis := by
  intro hcocycle
  rcases canonicalDuhamelDefect_mem_coherentRange sigma tau 1 with
    ⟨duhamelOne, hduhamelOne⟩
  rcases canonicalDuhamelDefect_mem_coherentRange sigma tau 0 with
    ⟨duhamelZero, hduhamelZero⟩
  rcases
      canonicalK64PositiveThetaSourceOccurrence_zero_mem_coherentRange
        sigma tau with
    ⟨sourceZero, hsourceZero⟩
  rcases hcocycle with ⟨cocycleProfile, hcocycleProfile⟩
  apply
    canonicalK64PositiveThetaSourceOccurrence_one_not_mem_coherentRange
      sigma tau
  refine
    ⟨duhamelOne - duhamelZero + sourceZero - cocycleProfile, ?_⟩
  rw [map_sub, map_add, map_sub, hduhamelOne, hduhamelZero,
    hsourceZero, hcocycleProfile]
  rw [canonicalSourceAwareAffineRadiusCocycle_normalForm]
  norm_num
  abel

/-- Consequently no cross-clock boundary read assembled from the existing
coherent K6.1 occurrence channel can satisfy the primitive incidence law at
the first radius step. -/
theorem no_coherentFactorized_crossClockIncidenceAt_zero
    (read : CrossClockBoundaryRead)
    (hfactor : FactorsThroughK61CoherentRange read)
    (sigma tau : ℝ) (depth : ℕ) :
    ¬ CrossClockIncidenceAt read sigma tau 0 depth := by
  intro hincidence
  apply
    canonicalSourceAwareAffineRadiusCocycle_zero_not_mem_coherentRange
      sigma tau depth
  rcases hfactor with ⟨analysis, hread⟩
  refine
    ⟨analysis
      (canonicalCrossClockRadiusEdgeCoboundary sigma tau 0 depth), ?_⟩
  rw [← hincidence, hread]
  rfl

/-- In particular, a valid primitive cross-clock bridge cannot be obtained
by merely postcomposing the collared boundary with another coefficient-level
analysis map.  It must add an independently authenticated affine
stationary-H edge-to-occurrence channel. -/
theorem crossClockBridge_requires_noncoherent_affine_channel
    (read : CrossClockBoundaryRead)
    (sigma tau : ℝ) (depth : ℕ)
    (hincidence : CrossClockIncidenceAt read sigma tau 0 depth) :
    ¬ FactorsThroughK61CoherentRange read := by
  intro hfactor
  exact
    no_coherentFactorized_crossClockIncidenceAt_zero
      read hfactor sigma tau depth hincidence

end

end NativeCanonicalEulerXiZeroCrossClockIncidence
end AnalyticEEP
end HatHull
end EEPRH
