import EEPRH.AnalyticEEP.NativeCanonicalEulerNormalizedTileCarrier
import EEPRH.AnalyticEEP.NativeEulerCAPClosingRoute

/-!
# Normalized canonical carrier interface to the Euler CAP closing current

The corrected carrier owns a concrete CAP coordinate layer at every finite
depth.  Its semantic arithmetic is obtained by the proved inverse scale
normalization, not by reading the raw expanding and contracting amplitudes as
though they were unscaled.

This file proves that the two normalized readouts of that one carrier are
exactly the two components of the already constructed Euler CAP current:

* the expanding component is the completed native Xi boundary;
* the contracting component is the paired theta--Mellin mode.

The result is a provenance/interface theorem.  It contains no zero,
passivity, admission, critical-line, or Riemann-hypothesis premise, and it
does not assert that native CAP substitution is the parameter-weighted
Mellin transfer.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerNormalizedClosingInterface

open NativeAnalyticEEP
open NativeAnalyticEEPPoint
open NativeCanonicalEulerNormalizedTileCarrier
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeEulerCAPClosingRoute
open NativeEulerCAPTileFirst
open NativePaperCAPMellinLedger
open NativeSpectralHatCoupling
open NativeXiHatOperator
open NativeXiMellinEnergy

noncomputable section

/-- The normalized two-port CAP readout of one canonical carrier at a finite
depth.  Both components are decoded from the carrier's concrete coordinate
layer before being synthesized in the Hat Hilbert space. -/
def normalizedCarrierCAPCurrentAt
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) : CAPReciprocalCurrent :=
  ![
    spectralHatMultiplicationOperator
      (normalizedSourceAt carrier depth boundaryCell 0) xiOperatorTestState,
    spectralHatMultiplicationOperator
      (normalizedSourceAt carrier depth primeCell 1) xiOperatorTestState
  ]

@[simp]
theorem expandingCAPComponent_normalizedCarrierCAPCurrentAt
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    expandingCAPComponent (normalizedCarrierCAPCurrentAt carrier depth) =
      spectralHatMultiplicationOperator
        (nativeXiEEP sigma tau) xiOperatorTestState := by
  simp [normalizedCarrierCAPCurrentAt, expandingCAPComponent]

@[simp]
theorem contractingCAPComponent_normalizedCarrierCAPCurrentAt
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    contractingCAPComponent (normalizedCarrierCAPCurrentAt carrier depth) =
      pairedMellinHatMode sigma tau := by
  simp [normalizedCarrierCAPCurrentAt, pairedMellinHatMode,
    pairedMellinHatTransfer, contractingCAPComponent]

/-- At every normalized depth the corrected carrier and the explicit Euler
CAP closing current are the same full two-channel Hilbert state. -/
theorem normalizedCarrierCAPCurrentAt_eq_eulerCAPCurrent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (depth : ℕ) :
    normalizedCarrierCAPCurrentAt carrier depth =
      eulerCAPCurrent (intrinsicEulerCurrent sigma tau) := by
  funext channel
  fin_cases channel
  · change
      expandingCAPComponent
          (normalizedCarrierCAPCurrentAt carrier depth) =
        expandingCAPComponent
          (eulerCAPCurrent (intrinsicEulerCurrent sigma tau))
    rw [expandingCAPComponent_normalizedCarrierCAPCurrentAt,
      expandingCAPComponent_eulerCAPCurrent,
      proposition_3_2_boundary_identification]
  · change
      contractingCAPComponent
          (normalizedCarrierCAPCurrentAt carrier depth) =
        contractingCAPComponent
          (eulerCAPCurrent (intrinsicEulerCurrent sigma tau))
    rw [contractingCAPComponent_normalizedCarrierCAPCurrentAt,
      contractingCAPComponent_eulerCAPCurrent]
    rfl

/-- One certificate bundles normalized all-depth Fold legality with exact
agreement with the existing two-channel Euler CAP current. -/
structure HasNormalizedClosingInterface
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : Prop where
  normalizedCarrier : HasNormalizedAllDepthCarrier carrier
  capCurrentAgreement :
    ∀ depth : ℕ,
      normalizedCarrierCAPCurrentAt carrier depth =
        eulerCAPCurrent (intrinsicEulerCurrent sigma tau)

/-- The corrected carrier has the normalized closing interface for every
parameter, without a spectral-selection premise. -/
theorem normalizedClosingInterface
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    HasNormalizedClosingInterface carrier where
  normalizedCarrier := normalizedAllDepthCarrier carrier
  capCurrentAgreement :=
    normalizedCarrierCAPCurrentAt_eq_eulerCAPCurrent carrier

end

end NativeCanonicalEulerNormalizedClosingInterface
end AnalyticEEP
end HatHull
end EEPRH
