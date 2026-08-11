import EEPRH.AnalyticEEP.NativeCanonicalEulerPhase5AlgebraicCollarBridge
import EEPRH.AnalyticEEP.NativeRiemannReduction
import EEPRH.AnalyticEEP.NativeEEPSourceAddressedTwoCarrierIntertwiner

/-!
# The exact corrected coloured-Green selection boundary

The phase-5 convention and its algebraic pointed-polygon recurrence now
authenticate the two differently coloured occurrences in the middle `H`
backtrack.  The corrected carrier evaluates those occurrences by the scale
and boundary-return Green ports of one canonical Euler current.

The remaining analytic input is deliberately stated only as the
nonnegativity which the intended finite Green--Stokes identity would supply.
It is weaker than gluing the two ports or forcing their flux difference to
vanish.  This file proves exactly what that sign gives at a completed-Xi zero
and records its logical strength without pretending that the sign has already
been obtained from local CAP incidence.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerColouredGreenSelectionBoundary

open NativeCanonicalEulerAnalyticPacket
open NativeCanonicalEulerTileCarrier
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerRoleScaleColouredOccurrenceGreen
open NativeCriticalStripDependency
open NativeCompletedXiEEP
open NativeRiemannReduction
open NativeEEPSourceAddressedTwoCarrierIntertwiner
open NativePhaseRationalReservoir
open NativeSplitMellinContinuation
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling

noncomputable section

/-! ## Nondegeneracy of the corrected collar at a completed-Xi zero -/

/-- At a completed-Xi zero the collar is the negative of the nonzero neutral
half reservoir, so the collar carried by the canonical tile current cannot
vanish. -/
theorem carrierCollarSource_ne_zero_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    carrierCollarSource carrier ≠ 0 := by
  intro hcollar
  have hboundary : carrierBoundarySource carrier = 0 := by
    rw [carrierBoundarySource_eq_nativeXiEEP, hzero]
  have hcollar' : analyticEulerCollarSource sigma tau = 0 := by
    simpa using hcollar
  have hneutral : analyticEulerNeutralSource = 0 := by
    rw [carrierBoundarySource_eq, analyticEulerBoundarySource,
      hcollar', add_zero] at hboundary
    exact hboundary
  exact analyticEulerNeutralSource_ne_zero hneutral

/-- Faithfulness of `traceMode` transports collar nondegeneracy to the
positive spectral Hat carrier. -/
theorem carrierCollarMode_ne_zero_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    carrierCollarMode carrier ≠ 0 := by
  have hsource :=
    carrierCollarSource_ne_zero_of_nativeXiEEP_eq_zero carrier hzero
  intro hmode
  have hnormZero : ‖carrierCollarMode carrier‖ = 0 :=
    norm_eq_zero.mpr hmode
  have hnorm : ‖carrierCollarMode carrier‖ ^ 2 = 0 := by
    rw [hnormZero]
    norm_num
  rw [carrierCollarMode, norm_sq_traceMode] at hnorm
  have hpos : 0 < nativePhaseNormSq (carrierCollarSource carrier) :=
    nativePhaseNormSq_pos hsource
  nlinarith

/-! ## The one-sided consequence of corrected Green nonnegativity -/

/-- At a native Xi zero, nonnegativity of the corrected coloured Green
boundary forces the hierarchy multiplier to be passive. -/
theorem hierarchyMultiplier_le_one_of_colouredGreen_nonnegative_at_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0)
    (hgreen :
      0 ≤ roleScaleGreenPairing
        (correctedCarrierRoleScaleGreenLocalSystem carrier)
        hMiddleRoleScaleBoundary) :
    hierarchyMultiplier (sigma, tau) ≤ 1 := by
  rw [correctedCarrier_colouredGreenBoundary_of_nativeXiEEP_eq_zero
    carrier hzero] at hgreen
  have hmpos : 0 < hierarchyMultiplier (sigma, tau) :=
    hierarchyMultiplier_pos (sigma, tau)
  have hmode : carrierCollarMode carrier ≠ 0 :=
    carrierCollarMode_ne_zero_of_nativeXiEEP_eq_zero carrier hzero
  have hnorm : 0 < ‖carrierCollarMode carrier‖ ^ 2 := by
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hmode)
  by_contra hnot
  have hmgt : 1 < hierarchyMultiplier (sigma, tau) :=
    lt_of_not_ge hnot
  have hcoefficient :
      0 < 2 * hierarchyMultiplier (sigma, tau) *
        ‖carrierCollarMode carrier‖ ^ 2 := by
    positivity
  have honeMinus : 1 - hierarchyMultiplier (sigma, tau) < 0 :=
    sub_neg.mpr hmgt
  have hnegative :
      2 * hierarchyMultiplier (sigma, tau) *
          (1 - hierarchyMultiplier (sigma, tau)) *
          ‖carrierCollarMode carrier‖ ^ 2 < 0 := by
    calc
      _ =
          (2 * hierarchyMultiplier (sigma, tau) *
            ‖carrierCollarMode carrier‖ ^ 2) *
            (1 - hierarchyMultiplier (sigma, tau)) := by ring
      _ < 0 := mul_neg_of_pos_of_neg hcoefficient honeMinus
  exact (not_lt_of_ge hgreen) hnegative

/-- The same sign statement gives the forward half of the critical-line
inequality. -/
theorem sigma_le_half_of_colouredGreen_nonnegative_at_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0)
    (hgreen :
      0 ≤ roleScaleGreenPairing
        (correctedCarrierRoleScaleGreenLocalSystem carrier)
        hMiddleRoleScaleBoundary) :
    sigma ≤ (1 / 2 : ℝ) := by
  exact (hierarchyMultiplier_le_one_iff (sigma, tau)).1
    (hierarchyMultiplier_le_one_of_colouredGreen_nonnegative_at_zero
      carrier hzero hgreen)

/-! ## Exact global strength of the missing sign theorem -/

/-- The sign theorem which a finite positive coloured Green--Stokes identity
must provide after telescoping and completed-Xi boundary closure. -/
def EveryNativeXiZeroHasNonnegativeCorrectedColouredGreen : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      0 ≤ roleScaleGreenPairing
        (correctedCarrierRoleScaleGreenLocalSystem
          (canonicalCarrier sigma tau))
        hMiddleRoleScaleBoundary

/-- Forward corrected Green nonnegativity plus the already-proved native Xi
reflection gives the full native critical-line law. -/
theorem nativeXiCriticalLineLaw_of_everyZero_colouredGreen_nonnegative
    (hgreen : EveryNativeXiZeroHasNonnegativeCorrectedColouredGreen) :
    NativeXiCriticalLineLaw := by
  intro sigma tau hzero
  have hupper : sigma ≤ (1 / 2 : ℝ) :=
    sigma_le_half_of_colouredGreen_nonnegative_at_zero
      (canonicalCarrier sigma tau) hzero (hgreen sigma tau hzero)
  have hrefZero :
      nativeXiEEP (reflectedSigma sigma) (-tau) = 0 := by
    rw [nativeXiEEP_reflection, hzero]
  have hrefUpper : reflectedSigma sigma ≤ (1 / 2 : ℝ) :=
    sigma_le_half_of_colouredGreen_nonnegative_at_zero
      (canonicalCarrier (reflectedSigma sigma) (-tau)) hrefZero
      (hgreen (reflectedSigma sigma) (-tau) hrefZero)
  change 1 - sigma ≤ (1 / 2 : ℝ) at hrefUpper
  linarith

/-- Conversely, the critical-line law makes the corrected zero-boundary
pairing exactly zero and hence nonnegative.  This records the precise logical
strength of the outstanding sign theorem. -/
theorem everyZero_colouredGreen_nonnegative_of_nativeXiCriticalLineLaw
    (hcritical : NativeXiCriticalLineLaw) :
    EveryNativeXiZeroHasNonnegativeCorrectedColouredGreen := by
  intro sigma tau hzero
  have hsigma : sigma = (1 / 2 : ℝ) := hcritical sigma tau hzero
  rw [correctedCarrier_colouredGreenBoundary_of_nativeXiEEP_eq_zero
    (canonicalCarrier sigma tau) hzero]
  simp [hierarchyMultiplier, hsigma]

/-- Exact equivalence: the final global sign statement is sufficient for and
implied by native critical-line selection.  Therefore it must be derived from
the finite incidence/Green construction, not inserted as a definition. -/
theorem everyZero_colouredGreen_nonnegative_iff_nativeXiCriticalLineLaw :
    EveryNativeXiZeroHasNonnegativeCorrectedColouredGreen ↔
      NativeXiCriticalLineLaw := by
  constructor
  · exact nativeXiCriticalLineLaw_of_everyZero_colouredGreen_nonnegative
  · exact everyZero_colouredGreen_nonnegative_of_nativeXiCriticalLineLaw

/-- Conditional terminal theorem with the exact remaining premise visible. -/
theorem riemannHypothesis_of_everyZero_colouredGreen_nonnegative
    (hgreen : EveryNativeXiZeroHasNonnegativeCorrectedColouredGreen) :
    RiemannHypothesis :=
  riemannHypothesis_of_nativeXiCriticalLine
    (nativeXiCriticalLineLaw_of_everyZero_colouredGreen_nonnegative hgreen)

end

end NativeCanonicalEulerColouredGreenSelectionBoundary
end AnalyticEEP
end HatHull
end EEPRH
