import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroExactCoboundaryTelescopeA8

/-!
# Gate A9: endpoint-vanishing audit

Gate A8 telescopes the horizontal affine-radius cocycles to an endpoint
difference.  This file compares that endpoint difference with the strong
K6.4 Duhamel limit without identifying it with the independently vanishing
K6.4 endpoint collar.

The comparison is exact: the A8 endpoint difference tends to zero if and
only if the full-radius affine theta-source occurrence tends to the completed
Duhamel interior minus the fixed radius-zero affine defect.  K6.4 proves the
Duhamel half of this statement and projective persistence on every fixed
source window, but it does not provide this full-radius source limit.

Consequently endpoint-collar decay alone cannot close A8.  No asymptotic
Stokes closure or RH result is asserted here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroEndpointVanishingAuditA9

open Filter
open NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerXiZeroAffineSourceOrbit
open NativeCanonicalEulerXiZeroExactCoboundaryTelescopeA8
open NativeCompletedXiEEP

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

/-! ## The literal A8 endpoint difference -/

/-- The endpoint difference left by the exact A8 horizontal telescope. -/
def a9EndpointDifference
    (sigma tau : ℝ) (terminalRadius depth : ℕ) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  sourceAwareAffineOccurrenceDefect
      (canonicalSourceAwareAffineOrbitCurrent
        sigma tau terminalRadius depth) -
    sourceAwareAffineOccurrenceDefect
      (canonicalSourceAwareAffineOrbitCurrent sigma tau 0 depth)

/-- The source limit which would be necessary and sufficient for the A8
endpoint difference to vanish, after using the compiled K6.4 Duhamel limit. -/
def a9RequiredAffineSourceLimit
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) (depth : ℕ) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence hzero -
    sourceAwareAffineOccurrenceDefect
      (canonicalSourceAwareAffineOrbitCurrent sigma tau 0 depth)

/-- Same-current normal form for the entire bundled endpoint difference. -/
theorem a9EndpointDifference_normalForm
    (sigma tau : ℝ) (terminalRadius depth : ℕ) :
    a9EndpointDifference sigma tau terminalRadius depth =
      canonicalK64RecoveredPhysicalCurrent sigma tau terminalRadius -
        canonicalK64PositiveThetaSourceOccurrence
          sigma tau terminalRadius -
        sourceAwareAffineOccurrenceDefect
          (canonicalSourceAwareAffineOrbitCurrent sigma tau 0 depth) := by
  rw [a9EndpointDifference,
    sourceAwareAffineOccurrenceDefect_canonical,
    canonicalK64RecoveredPhysicalCurrent_eq_finite]

/-- Rearrangement used in the forward half of the limit equivalence. -/
theorem a9Source_eq_recovered_sub_endpoint_sub_base
    (sigma tau : ℝ) (terminalRadius depth : ℕ) :
    canonicalK64PositiveThetaSourceOccurrence sigma tau terminalRadius =
      canonicalK64RecoveredPhysicalCurrent sigma tau terminalRadius -
        a9EndpointDifference sigma tau terminalRadius depth -
        sourceAwareAffineOccurrenceDefect
          (canonicalSourceAwareAffineOrbitCurrent sigma tau 0 depth) := by
  rw [a9EndpointDifference_normalForm]
  abel

/-! ## Exact limit reduction -/

/-- The A8 endpoint vanishes exactly when the growing affine source has the
specific full-radius limit forced by the completed K6.4 Duhamel current.

This is deliberately an equivalence, rather than a new premise hidden in a
structure field.  It records the exact theorem still absent from K6.4. -/
theorem a9EndpointDifference_tendsto_zero_iff_source_tendsto_required
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) (depth : ℕ) :
    Tendsto
        (fun terminalRadius : ℕ =>
          a9EndpointDifference sigma tau terminalRadius depth)
        atTop (nhds 0) ↔
      Tendsto
        (canonicalK64PositiveThetaSourceOccurrence sigma tau)
        atTop (nhds (a9RequiredAffineSourceLimit hzero depth)) := by
  let base : PositiveThetaProfileOccurrenceHilbert 0 :=
    sourceAwareAffineOccurrenceDefect
      (canonicalSourceAwareAffineOrbitCurrent sigma tau 0 depth)
  have hbase : Tendsto (fun _ : ℕ => base) atTop (nhds base) :=
    tendsto_const_nhds
  constructor
  · intro hendpoint
    have hlimit :=
      ((canonicalK64RecoveredPhysicalCurrent_tendsto hzero).sub hendpoint).sub
        hbase
    have hsource :
        Tendsto
          (canonicalK64PositiveThetaSourceOccurrence sigma tau)
          atTop
          (nhds
            ((canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence
                hzero - 0) - base)) := by
      apply hlimit.congr'
      filter_upwards with terminalRadius
      exact (a9Source_eq_recovered_sub_endpoint_sub_base
        sigma tau terminalRadius depth).symm
    simpa [a9RequiredAffineSourceLimit, base] using hsource
  · intro hsource
    have hlimit :=
      ((canonicalK64RecoveredPhysicalCurrent_tendsto hzero).sub hsource).sub
        hbase
    have hendpoint :
        Tendsto
          (fun terminalRadius : ℕ =>
            a9EndpointDifference sigma tau terminalRadius depth)
          atTop
          (nhds
            ((canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence
                hzero - a9RequiredAffineSourceLimit hzero depth) - base)) := by
      apply hlimit.congr'
      filter_upwards with terminalRadius
      exact (a9EndpointDifference_normalForm
        sigma tau terminalRadius depth).symm
    have htarget :
        (canonicalFusedThetaDuhamelPositiveCompletedInteriorOccurrence
              hzero - a9RequiredAffineSourceLimit hzero depth) - base =
            (0 : PositiveThetaProfileOccurrenceHilbert 0) := by
      simp only [a9RequiredAffineSourceLimit, base]
      abel
    simpa [htarget] using hendpoint

/-! ## What K6.4 does and does not discharge -/

/-- K6.4's exposed endpoint collar does vanish, while the complete A8
endpoint is equivalent to a separate affine-source limit.  The conjunction
prevents those two statements from being conflated. -/
theorem a9_endpointCollar_and_exact_remaining_gate
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) (depth : ℕ) :
    Tendsto
        (fun n : ℕ =>
          canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero)
        atTop (nhds 0) ∧
      (Tendsto
          (fun terminalRadius : ℕ =>
            a9EndpointDifference sigma tau terminalRadius depth)
          atTop (nhds 0) ↔
        Tendsto
          (canonicalK64PositiveThetaSourceOccurrence sigma tau)
          atTop (nhds (a9RequiredAffineSourceLimit hzero depth))) :=
  ⟨canonicalK64EndpointCollar_tendsto_zero hzero,
    a9EndpointDifference_tendsto_zero_iff_source_tendsto_required
      hzero depth⟩

/-- The A8 finite cocycle sum is definitionally the A9 endpoint sequence. -/
theorem a9_sumRadiusCocycle_eq_endpointDifference
    (sigma tau : ℝ) (terminalRadius depth : ℕ) :
    (∑ radius ∈ Finset.range terminalRadius,
      canonicalSourceAwareAffineRadiusCocycle
        sigma tau radius depth) =
      a9EndpointDifference sigma tau terminalRadius depth := by
  exact sum_canonicalSourceAwareAffineRadiusCocycle
    sigma tau terminalRadius depth

/-- Exact asymptotic reduction of the finite A8 telescope. -/
theorem a9_sumRadiusCocycle_tendsto_zero_iff_source_tendsto_required
    {sigma tau : ℝ} (hzero : nativeXiEEP sigma tau = 0) (depth : ℕ) :
    Tendsto
        (fun terminalRadius : ℕ =>
          ∑ radius ∈ Finset.range terminalRadius,
            canonicalSourceAwareAffineRadiusCocycle
              sigma tau radius depth)
        atTop (nhds 0) ↔
      Tendsto
        (canonicalK64PositiveThetaSourceOccurrence sigma tau)
        atTop (nhds (a9RequiredAffineSourceLimit hzero depth)) := by
  rw [← a9EndpointDifference_tendsto_zero_iff_source_tendsto_required
    hzero depth]
  constructor <;> intro h
  · apply h.congr'
    filter_upwards with terminalRadius
    exact a9_sumRadiusCocycle_eq_endpointDifference
      sigma tau terminalRadius depth
  · apply h.congr'
    filter_upwards with terminalRadius
    exact (a9_sumRadiusCocycle_eq_endpointDifference
      sigma tau terminalRadius depth).symm

end

end NativeCanonicalEulerXiZeroEndpointVanishingAuditA9
end AnalyticEEP
end HatHull
end EEPRH
