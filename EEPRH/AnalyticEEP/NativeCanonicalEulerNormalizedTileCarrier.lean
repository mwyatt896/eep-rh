import EEPRH.AnalyticEEP.NativeCanonicalEulerCAPNormalizedCoordinates
import EEPRH.AnalyticEEP.NativeCanonicalEulerTileCarrier

/-!
# The normalized all-depth canonical Euler tile carrier

The underlying completed CAP current already refines legally at every depth.
This file adds the corrected semantic projection: decode each concrete layer
and trivialize its expanding and contracting channels by the opposite Hat
root.  The result is exactly the carrier's unique root source at every depth,
so the corrected collar Fold and additive boundary law hold at every depth as
well.

Normalization is only a derived readout.  It does not alter a face current,
an occurrence table, the current coherence law, or the canonical gluing
predicate.  No zero condition, passivity condition, Green identity, spectral
admission, critical-line statement, or RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerNormalizedTileCarrier

open NativeCanonicalEulerAnalyticPacket
open NativeCanonicalEulerCAPCoordinates
open NativeCanonicalEulerCAPNormalizedCoordinates
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeEulerCAPTileFirst
open NativePhaseRationalReservoir
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Raw and normalized semantic sources -/

/-- Raw semantic decoding of the actual carrier layer, with no inverse scale
transport. -/
def rawDecodedSourceAt
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    EulerCAPCellKind → Fin 2 → PhaseScalar :=
  fun kind =>
    closedCAPCoordinatesToReciprocal
      (((completedCurrent carrier).coordinateLayer depth).coordinate kind)

/-- Every raw layer has the exact expanding/contracting scale weights forced
by the authenticated coordinate substitution. -/
@[simp]
theorem rawDecodedSourceAt_eq_scaledRootSource
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) (kind : EulerCAPCellKind) :
    rawDecodedSourceAt carrier depth kind =
      ![
        phaseRealScale (etaReal ^ depth) * rootSource carrier kind 0,
        phaseRealScale (etaConjReal ^ depth) * rootSource carrier kind 1
      ] := by
  change
    closedCAPCoordinatesToReciprocal
        (((completedCurrent carrier).coordinateLayer depth).coordinate kind) =
      _
  rw [completedCurrent_coordinateLayer]
  unfold closedSourceAt
  rw [closedCAPCoordinatesToReciprocal_refine_iterate,
    closedCAPCoordinatesToReciprocal_roundtrip]

/-- The depth-normalized semantic source derived from the concrete completed
carrier layer. -/
def normalizedSourceAt
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    EulerCAPCellKind → Fin 2 → PhaseScalar :=
  fun kind =>
    normalizedClosedCAPDecoder depth
      (((completedCurrent carrier).coordinateLayer depth).coordinate kind)

/-- Exact all-depth recovery of the unique carrier source. -/
@[simp]
theorem normalizedSourceAt_eq_rootSource
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    normalizedSourceAt carrier depth = rootSource carrier := by
  funext kind
  change
    normalizedClosedCAPDecoder depth
        (((completedCurrent carrier).coordinateLayer depth).coordinate kind) =
      rootSource carrier kind
  rw [completedCurrent_coordinateLayer]
  unfold closedSourceAt
  rw [normalizedClosedCAPDecoder_refine_iterate,
    closedCAPCoordinatesToReciprocal_roundtrip]

/-! ## Corrected all-depth nonlinear legality and readouts -/

/-- The corrected nonlinear Fold/addition packet is legal at every CAP
depth. -/
theorem normalizedSourceAt_legal
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    SatisfiesCanonicalEulerAnalyticJunction sigma tau
      (normalizedSourceAt carrier depth) := by
  rw [normalizedSourceAt_eq_rootSource]
  exact rootSource_legal carrier

/-- The corrected collar Fold equation itself, exposed directly at every
depth. -/
theorem normalizedSourceAt_collar_fold
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    normalizedSourceAt carrier depth collarCell 1 =
      normalizedSourceAt carrier depth archimedeanCell 1 *
        normalizedSourceAt carrier depth primeCell 1 := by
  rw [normalizedSourceAt_eq_rootSource, rootSource_eq]
  simp [canonicalEulerAnalyticSource,
    collarCell, archimedeanCell, primeCell,
    analyticEulerCollarSource]

/-- The corrected additive boundary junction itself, exposed directly at
every depth. -/
theorem normalizedSourceAt_boundary_sum
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    normalizedSourceAt carrier depth boundaryCell 0 =
      normalizedSourceAt carrier depth poleCell 1 +
        normalizedSourceAt carrier depth collarCell 1 := by
  rw [normalizedSourceAt_eq_rootSource, rootSource_eq]
  simp [canonicalEulerAnalyticSource,
    boundaryCell, poleCell, collarCell,
    analyticEulerBoundarySource]

/-- The normalized outer-boundary readout is native completed Xi at every
depth. -/
@[simp]
theorem normalizedSourceAt_boundary
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    normalizedSourceAt carrier depth boundaryCell 0 =
      nativeXiEEP sigma tau := by
  rw [normalizedSourceAt_eq_rootSource, rootSource_eq]
  simp [canonicalEulerAnalyticSource, boundaryCell,
    analyticEulerBoundarySource_eq_nativeXiEEP]

/-- The normalized arithmetic readout is the paired Mellin current at every
depth. -/
@[simp]
theorem normalizedSourceAt_mellin
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    normalizedSourceAt carrier depth primeCell 1 =
      pairedMellinIntegral sigma tau := by
  rw [normalizedSourceAt_eq_rootSource, rootSource_eq]
  simp [canonicalEulerAnalyticSource, primeCell,
    analyticEulerMellinSource]

/-! ## All-depth provenance certificate -/

/-- Proposition-valued certificate that the existing tile-native carrier has
one source, one completed current, and corrected Fold-legal normalized
semantics at every finite depth. -/
structure HasNormalizedAllDepthCarrier
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : Prop where
  tileNativeProvenance :
    HasTileNativeSourceProvenance carrier
  decodeRoot :
    ∀ depth : ℕ,
      normalizedSourceAt carrier depth = rootSource carrier
  foldLegal :
    ∀ depth : ℕ,
      SatisfiesCanonicalEulerAnalyticJunction sigma tau
        (normalizedSourceAt carrier depth)
  boundaryRead :
    ∀ depth : ℕ,
      normalizedSourceAt carrier depth boundaryCell 0 =
        nativeXiEEP sigma tau
  mellinRead :
    ∀ depth : ℕ,
      normalizedSourceAt carrier depth primeCell 1 =
        pairedMellinIntegral sigma tau

/-- The canonical carrier has full normalized all-depth provenance without
an analytic or spectral-selection assumption. -/
theorem normalizedAllDepthCarrier
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    HasNormalizedAllDepthCarrier carrier where
  tileNativeProvenance := tileNativeSourceProvenance carrier
  decodeRoot := normalizedSourceAt_eq_rootSource carrier
  foldLegal := normalizedSourceAt_legal carrier
  boundaryRead := normalizedSourceAt_boundary carrier
  mellinRead := normalizedSourceAt_mellin carrier

/-! ## Regression: raw depth one is not the corrected Fold packet -/

@[simp]
theorem analyticEulerWeightSource_zero_zero :
    analyticEulerWeightSource 0 0 = 0 := by
  simp [analyticEulerWeightSource, nativeS]

@[simp]
theorem analyticEulerCollarSource_zero_zero :
    analyticEulerCollarSource 0 0 = 0 := by
  simp [analyticEulerCollarSource]

@[simp]
theorem analyticEulerBoundarySource_zero_zero :
    analyticEulerBoundarySource 0 0 = analyticEulerNeutralSource := by
  simp [analyticEulerBoundarySource]

/-- The two real Hat roots remain distinct after embedding in the native
phase field. -/
theorem phaseRealScale_etaReal_ne_etaConjReal :
    phaseRealScale etaReal ≠ phaseRealScale etaConjReal := by
  intro hscale
  apply etaReal_ne_etaConjReal
  have hre := congrArg phaseRe hscale
  simpa [phaseRealScale, realToPhaseHom_apply] using hre

/-- At the concrete endpoint `(0,0)`, raw depth-one decoding violates the
corrected additive boundary equation.  This is an algebraic scale obstruction,
not a Xi-zero or admission assumption. -/
theorem rawDecodedCanonicalSourceAt_one_boundary_failure :
    rawDecodedSourceAt (canonicalCarrier 0 0) 1 boundaryCell 0 ≠
      rawDecodedSourceAt (canonicalCarrier 0 0) 1 poleCell 1 +
        rawDecodedSourceAt (canonicalCarrier 0 0) 1 collarCell 1 := by
  have hscaled :
      phaseRealScale etaReal * analyticEulerNeutralSource ≠
        phaseRealScale etaConjReal * analyticEulerNeutralSource := by
    intro heq
    have hzero :
        (phaseRealScale etaReal - phaseRealScale etaConjReal) *
            analyticEulerNeutralSource = 0 := by
      rw [sub_mul]
      exact sub_eq_zero.mpr heq
    exact
      (mul_ne_zero
        (sub_ne_zero.mpr phaseRealScale_etaReal_ne_etaConjReal)
        analyticEulerNeutralSource_ne_zero) hzero
  intro hraw
  apply hscaled
  have hxi :
      nativeXiEEP 0 0 = analyticEulerNeutralSource := by
    rw [← analyticEulerBoundarySource_eq_nativeXiEEP]
    exact analyticEulerBoundarySource_zero_zero
  simpa [rawDecodedSourceAt_eq_scaledRootSource,
    rootSource_eq, canonicalEulerAnalyticSource,
    boundaryCell, poleCell, collarCell, pow_one, hxi] using hraw

/-- Consequently the raw depth-one decoded canonical source is not a legal
corrected analytic junction. -/
theorem rawDecodedCanonicalSourceAt_one_not_legal :
    ¬ SatisfiesCanonicalEulerAnalyticJunction 0 0
      (rawDecodedSourceAt (canonicalCarrier 0 0) 1) := by
  intro hlegal
  have hboundary :
      rawDecodedSourceAt (canonicalCarrier 0 0) 1 boundaryCell 0 -
          (rawDecodedSourceAt (canonicalCarrier 0 0) 1 poleCell 1 +
            rawDecodedSourceAt (canonicalCarrier 0 0) 1 collarCell 1) = 0 := by
    simpa [canonicalEulerAnalyticDefect,
      boundaryCell, poleCell, collarCell] using
        congrFun hlegal.1 4
  exact rawDecodedCanonicalSourceAt_one_boundary_failure
    (sub_eq_zero.mp hboundary)

end

end NativeCanonicalEulerNormalizedTileCarrier
end AnalyticEEP
end HatHull
end EEPRH
