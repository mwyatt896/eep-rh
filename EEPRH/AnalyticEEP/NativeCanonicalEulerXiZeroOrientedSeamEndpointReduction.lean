import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeOrientedEndpointNormalForm

/-!
# Exact endpoint reduction for the Xi-zero oriented seam

This file tests the proposed shortcut from the already proved Duhamel
endpoint decay to the oriented asymptotic Stokes closure.  The calculation
is performed on the existing source-aware positive occurrence carrier.

At a native-Xi zero, write the transported scale defect as

`scale defect = Duhamel interior + exposed endpoint`.

After subtracting the retained affine theta source, the oriented Stokes
residual splits into two terms:

* a main same-current interior/source Stokes gap; and
* an explicit endpoint polarization error.

The endpoint collar tending to zero controls only the second term.  The
first term is not an endpoint contribution and is deliberately retained.
No closure, passivity, critical-line statement, or RH theorem is assumed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroOrientedSeamEndpointReduction

open Filter Topology
open NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64
open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerFusedHodgeOrientedEndpointNormalForm
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileNormal
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFusedHodgeStokesOrientationCorrection
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCompletedXiEEP
open NativeEulerCAPAugmentedSignedGreen

noncomputable section

/-! ## The exact source-aware Duhamel partition -/

/-- Duhamel interior after subtracting the affine theta-source occurrence
on the same positive collared-Hat carrier. -/
def canonicalXiZeroInteriorSourceDefect
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  canonicalFusedThetaDuhamelPositiveInteriorOccurrence n hzero -
    canonicalK64PositiveThetaSourceOccurrence sigma tau n

/-- The exact endpoint polarization left after the affine source is
subtracted before expanding the Duhamel partition. -/
def canonicalXiZeroSourceAwareEndpointError
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) : ℝ :=
  2 * ‖canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero‖ ^ 2 +
    4 * (inner ℂ
      (canonicalXiZeroInteriorSourceDefect n hzero)
      (canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero)).re

/-- Exact source-aware norm polarization.  This is the finite identity
which must precede any Cauchy--Schwarz estimate. -/
theorem two_norm_sq_sourceAwareScaleDefect_eq_interior_add_endpoint
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    2 * ‖canonicalFusedThetaDuhamelPositiveScaleDefect n hzero -
          canonicalK64PositiveThetaSourceOccurrence sigma tau n‖ ^ 2 =
      2 * ‖canonicalXiZeroInteriorSourceDefect n hzero‖ ^ 2 +
        canonicalXiZeroSourceAwareEndpointError n hzero := by
  rw [canonicalFusedThetaDuhamelPositiveScaleDefect_eq_interior_add_endpoint]
  have hreassociate :
      canonicalFusedThetaDuhamelPositiveInteriorOccurrence n hzero +
          canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero -
          canonicalK64PositiveThetaSourceOccurrence sigma tau n =
        canonicalXiZeroInteriorSourceDefect n hzero +
          canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero := by
    unfold canonicalXiZeroInteriorSourceDefect
    abel
  rw [hreassociate]
  unfold canonicalXiZeroSourceAwareEndpointError
  rw [@norm_add_sq ℂ (PositiveThetaProfileOccurrenceHilbert 0) _ _ _]
  change _ = _ +
    (2 * ‖canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero‖ ^ 2 +
      4 * RCLike.re (inner ℂ
        (canonicalXiZeroInteriorSourceDefect n hzero)
        (canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero)))
  ring_nf

/-! ## What the oriented residual actually reduces to -/

/-- The non-endpoint part of the finite comparison: profile Fold flux
minus the source-aware Duhamel interior energy on the same radius. -/
def canonicalXiZeroMainStokesGap
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) : ℝ :=
  signedGreenFlux
      (fusedThetaProfileScalePort
        (canonicalFusedHodgeThetaCutoffNat sigma tau n)) -
    2 * ‖canonicalXiZeroInteriorSourceDefect n hzero‖ ^ 2

/-- Kernel-checked finite normal form of the oriented residual.  Endpoint
decay can remove the second summand, but it does not identify the first
summand with zero. -/
theorem orientedTerminalResidual_eq_mainGap_sub_endpointError
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    fusedHodgeCanonicalOrientedTerminalResidual
        (canonicalFusedHodgeThetaCutoffNat sigma tau n) n =
      canonicalXiZeroMainStokesGap n hzero -
        canonicalXiZeroSourceAwareEndpointError n hzero := by
  rw [fusedHodgeCanonicalOrientedTerminalResidual_of_nativeXi_zero
    (canonicalFusedHodgeThetaCutoffNat sigma tau n) n hzero]
  change
    signedGreenFlux
          (fusedThetaProfileScalePort
            (canonicalFusedHodgeThetaCutoffNat sigma tau n)) -
        2 * ‖canonicalFusedThetaDuhamelPositiveScaleDefect n hzero -
          canonicalK64PositiveThetaSourceOccurrence sigma tau n‖ ^ 2 = _
  rw [two_norm_sq_sourceAwareScaleDefect_eq_interior_add_endpoint n hzero]
  unfold canonicalXiZeroMainStokesGap
  ring

/-- The same theorem with every endpoint sign displayed.  In particular,
the pure endpoint energy and the interior/source--endpoint correlation both
occur with a minus sign in the residual because the complete endpoint error
is subtracted from the main gap. -/
theorem orientedTerminalResidual_eq_mainGap_sub_endpointNorm_sub_correlation
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    fusedHodgeCanonicalOrientedTerminalResidual
        (canonicalFusedHodgeThetaCutoffNat sigma tau n) n =
      canonicalXiZeroMainStokesGap n hzero -
        2 * ‖canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero‖ ^ 2 -
        4 * (inner ℂ
          (canonicalXiZeroInteriorSourceDefect n hzero)
          (canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero)).re := by
  rw [orientedTerminalResidual_eq_mainGap_sub_endpointError n hzero]
  unfold canonicalXiZeroSourceAwareEndpointError
  ring

/-! ## The exact Cauchy--Schwarz envelope -/

/-- Cauchy--Schwarz bounds the endpoint polarization by the endpoint norm
times the norm of the main interior/source defect.  Thus endpoint decay is
sufficient only after a uniform bound (or a stronger convergence theorem)
for that main defect has been supplied. -/
theorem abs_canonicalXiZeroSourceAwareEndpointError_le
    {sigma tau : ℝ} (n : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    |canonicalXiZeroSourceAwareEndpointError n hzero| ≤
      2 * ‖canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero‖ ^ 2 +
        4 * ‖canonicalXiZeroInteriorSourceDefect n hzero‖ *
          ‖canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero‖ := by
  let main := canonicalXiZeroInteriorSourceDefect n hzero
  let endpoint := canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero
  have hre : |(inner ℂ main endpoint).re| ≤ ‖main‖ * ‖endpoint‖ := by
    calc
      |(inner ℂ main endpoint).re| ≤ ‖inner ℂ main endpoint‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ‖main‖ * ‖endpoint‖ := by
        simpa using norm_inner_le_norm main endpoint
  have htriangle :
      |2 * ‖endpoint‖ ^ 2 + 4 * (inner ℂ main endpoint).re| ≤
        |2 * ‖endpoint‖ ^ 2| + |4 * (inner ℂ main endpoint).re| :=
    abs_add_le _ _
  have hnonneg : 0 ≤ 2 * ‖endpoint‖ ^ 2 := by positivity
  calc
    |canonicalXiZeroSourceAwareEndpointError n hzero| =
        |2 * ‖endpoint‖ ^ 2 + 4 * (inner ℂ main endpoint).re| := by
          rfl
    _ ≤ |2 * ‖endpoint‖ ^ 2| + |4 * (inner ℂ main endpoint).re| :=
      htriangle
    _ = 2 * ‖endpoint‖ ^ 2 + 4 * |(inner ℂ main endpoint).re| := by
      rw [abs_of_nonneg hnonneg, abs_mul]
      norm_num
    _ ≤ 2 * ‖endpoint‖ ^ 2 + 4 * (‖main‖ * ‖endpoint‖) := by
      gcongr
    _ = 2 * ‖canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero‖ ^ 2 +
        4 * ‖canonicalXiZeroInteriorSourceDefect n hzero‖ *
          ‖canonicalFusedThetaDuhamelPositiveEndpointOccurrence n hzero‖ := by
      simp only [main, endpoint]
      ring

/-! ## Honest closure interface exposed by the reduction -/

/-- The main, non-endpoint Stokes comparison which remains after the
already proved collar decay is applied. -/
def HasCanonicalXiZeroMainStokesGapClosure : Prop :=
  ∀ (sigma tau : ℝ), ∀ hzero : nativeXiEEP sigma tau = 0,
    Tendsto
      (fun n : ℕ => canonicalXiZeroMainStokesGap n hzero)
      atTop (nhds 0)

end

end NativeCanonicalEulerXiZeroOrientedSeamEndpointReduction
end AnalyticEEP
end HatHull
end EEPRH
