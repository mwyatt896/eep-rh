import EEPRH.AnalyticEEP.NativeCanonicalEulerSameCurrentFoldGreen

/-!
# Corrected boundary-return and scale flux on one canonical Euler carrier

The corrected all-strip Euler packet has the additive outer-boundary law

`C = W * M`, `B = N + C`.

There are consequently two different Fold tangents attached to one and the
same tile-native carrier.

* The hierarchy finite-difference tangent varies `M` and produces the scale
  collar port already constructed in
  `NativeCanonicalEulerSameCurrentFoldGreen`.
* The boundary-return tangent varies only the additive neutral input by the
  carrier's own completed boundary value `B`.  Its collar variation is zero
  and its boundary variation is `B`.

The latter tangent is the corrected all-strip analogue of the old finite
multiplicative boundary-return tangent.  Both of its exterior Hilbert traces
are the same native Xi boundary mode, and therefore both close at a native Xi
zero.

The final section keeps the scale port and boundary-return port distinct.  It
defines their oriented signed-flux mismatch and computes its exact normal
form at `hierarchyMultiplier (sigma, tau)`.  No theorem below asserts that
this mismatch vanishes.  Such a theorem
would require an additional authenticated incidence/gluing law identifying
the hierarchy scale seam with the oppositely oriented exterior-return seam.
No zero admission, passivity, critical-line law, or RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCorrectedBoundaryScaleFlux

open scoped RealInnerProductSpace
open NativeCanonicalEulerAnalyticFoldSector
open NativeCanonicalEulerAnalyticPacket
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPFoldTangent
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiHatOperator

noncomputable section

/-! ## The additive boundary-return tangent -/

/--
Vary only the additive neutral input by the completed boundary value read
from this carrier.  The Fold inputs do not vary, hence `delta C = 0`, while
additive completion gives `delta B = B`.
-/
def carrierBoundaryReturnTangent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    EulerCAPJunctionVariation :=
  canonicalAnalyticFoldTangent sigma tau 0 0
    (carrierBoundarySource carrier)

@[simp]
theorem carrierBoundaryReturnTangent_prime
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    (carrierBoundaryReturnTangent carrier).prime = 0 :=
  rfl

@[simp]
theorem carrierBoundaryReturnTangent_archimedean
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    (carrierBoundaryReturnTangent carrier).archimedean = 0 :=
  rfl

@[simp]
theorem carrierBoundaryReturnTangent_pole
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    (carrierBoundaryReturnTangent carrier).pole =
      carrierBoundarySource carrier :=
  rfl

/-- The additive return does not create a Fold-collar variation. -/
@[simp]
theorem carrierBoundaryReturnTangent_collar
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    (carrierBoundaryReturnTangent carrier).collar = 0 := by
  simp [carrierBoundaryReturnTangent]

/-- The full boundary return is retained at the additive outer port. -/
@[simp]
theorem carrierBoundaryReturnTangent_boundary
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    (carrierBoundaryReturnTangent carrier).boundary =
      carrierBoundarySource carrier := by
  simp [carrierBoundaryReturnTangent]

/-- The boundary-return tangent is legal for the corrected additive Fold. -/
theorem carrierBoundaryReturnTangent_legal
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    SatisfiesAnalyticFoldTangent sigma tau
      (carrierBoundaryReturnTangent carrier) := by
  exact canonicalAnalyticFoldTangent_legal sigma tau 0 0
    (carrierBoundarySource carrier)

/-! ## Both exterior traces are the same carrier Xi mode -/

/-- The completed boundary mode projected from this carrier. -/
def carrierBoundaryReturnMode
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : SpectralHatHilbert :=
  traceMode (carrierBoundarySource carrier)

/-- Source uniqueness identifies the return mode with native completed Xi. -/
@[simp]
theorem carrierBoundaryReturnMode_eq_nativeXi
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierBoundaryReturnMode carrier = traceMode (nativeXiEEP sigma tau) := by
  rw [carrierBoundaryReturnMode,
    carrierBoundarySource_eq_nativeXiEEP]

/-- The exterior Dirichlet trace is the carrier's completed boundary mode. -/
theorem outerCAPBoundaryValueMode_carrierBoundaryReturnTangent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    outerCAPBoundaryValueMode (carrierBoundaryReturnTangent carrier) =
      carrierBoundaryReturnMode carrier := by
  change traceMode (carrierBoundaryReturnTangent carrier).boundary =
    carrierBoundaryReturnMode carrier
  rw [carrierBoundaryReturnTangent_boundary]
  rfl

/-- The oriented exterior incidence is `B - 0`, so the normal trace is also
the carrier's completed boundary. -/
theorem outerCAPNormalFlux_carrierBoundaryReturnTangent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    outerCAPNormalFlux (carrierBoundaryReturnTangent carrier) =
      carrierBoundarySource carrier := by
  rw [outerCAPNormalFlux_eq,
    carrierBoundaryReturnTangent_boundary,
    carrierBoundaryReturnTangent_collar, sub_zero]

/-- The exterior Neumann/normal Hilbert trace is the same carrier Xi mode. -/
theorem outerCAPNormalFluxMode_carrierBoundaryReturnTangent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    outerCAPNormalFluxMode (carrierBoundaryReturnTangent carrier) =
      carrierBoundaryReturnMode carrier := by
  change traceMode (outerCAPNormalFlux
    (carrierBoundaryReturnTangent carrier)) = carrierBoundaryReturnMode carrier
  rw [outerCAPNormalFlux_carrierBoundaryReturnTangent]
  rfl

/-- The exterior-facing return port. -/
def carrierBoundaryReturnPort
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    SignedBoundaryPort SpectralHatHilbert :=
  tangentOuterBoundaryPort (carrierBoundaryReturnTangent carrier)

/-- Both exterior port traces are exactly the same native Xi mode. -/
theorem carrierBoundaryReturnPort_traces
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    (carrierBoundaryReturnPort carrier).value =
        carrierBoundaryReturnMode carrier ∧
      (carrierBoundaryReturnPort carrier).normalFlux =
        carrierBoundaryReturnMode carrier := by
  constructor
  · exact outerCAPBoundaryValueMode_carrierBoundaryReturnTangent carrier
  · exact outerCAPNormalFluxMode_carrierBoundaryReturnTangent carrier

/-- Equivalent formulation with the native completed Xi coefficient exposed. -/
theorem carrierBoundaryReturnPort_traces_eq_nativeXi
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    (carrierBoundaryReturnPort carrier).value =
        traceMode (nativeXiEEP sigma tau) ∧
      (carrierBoundaryReturnPort carrier).normalFlux =
        traceMode (nativeXiEEP sigma tau) := by
  simpa only [carrierBoundaryReturnMode_eq_nativeXi] using
    carrierBoundaryReturnPort_traces carrier

/-- A native Xi zero erases the boundary-return mode. -/
theorem carrierBoundaryReturnMode_eq_zero_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    carrierBoundaryReturnMode carrier = 0 := by
  rw [carrierBoundaryReturnMode_eq_nativeXi, hzero]
  unfold traceMode
  rw [spectralHatMultiplicationOperator_zero]
  rfl

/-- At a native Xi zero both exterior traces close, with no additional
admission hypothesis. -/
theorem carrierBoundaryReturnPort_closed_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    (carrierBoundaryReturnPort carrier).value = 0 ∧
      (carrierBoundaryReturnPort carrier).normalFlux = 0 := by
  obtain ⟨hvalue, hnormal⟩ := carrierBoundaryReturnPort_traces carrier
  have hmode :=
    carrierBoundaryReturnMode_eq_zero_of_nativeXiEEP_eq_zero carrier hzero
  exact ⟨hvalue.trans hmode, hnormal.trans hmode⟩

/-- The exterior-facing boundary-return flux is its positive Xi norm term. -/
theorem signedGreenFlux_carrierBoundaryReturnPort
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    signedGreenFlux (carrierBoundaryReturnPort carrier) =
      2 * ‖carrierBoundaryReturnMode carrier‖ ^ 2 := by
  obtain ⟨hvalue, hnormal⟩ := carrierBoundaryReturnPort_traces carrier
  rw [signedGreenFlux, hvalue, hnormal,
    real_inner_self_eq_norm_sq]

/-- A closed native Xi return port carries no signed exterior flux. -/
theorem signedGreenFlux_carrierBoundaryReturnPort_eq_zero_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    signedGreenFlux (carrierBoundaryReturnPort carrier) = 0 := by
  obtain ⟨hvalue, hnormal⟩ :=
    carrierBoundaryReturnPort_closed_of_nativeXiEEP_eq_zero carrier hzero
  rw [signedGreenFlux, hvalue, hnormal]
  simp

/-! ## The honest scale/exterior flux mismatch -/

/--
The oriented mismatch between the corrected Fold scale port and the
exterior boundary-return port.  Equivalently this is the total flux after
the return port is glued with reversed orientation.

This is a measured quantity, not a premise and not a declared zero.
-/
def correctedBoundaryScaleFluxMismatch
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : ℝ :=
  signedGreenFlux
      (carrierFoldScaleCollarBoundaryPort carrier) -
    signedGreenFlux (carrierBoundaryReturnPort carrier)

/-- The mismatch is exactly the total oriented flux of the proposed glued
scale/return interface. -/
theorem correctedBoundaryScaleFluxMismatch_eq_gluedFlux
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    correctedBoundaryScaleFluxMismatch carrier =
      signedGreenFlux
          (carrierFoldScaleCollarBoundaryPort carrier) +
        signedGreenFlux (carrierBoundaryReturnPort carrier).reverse := by
  rw [correctedBoundaryScaleFluxMismatch,
    signedGreenFlux_reverse]
  ring

/-- Exact normal form: the Fold scale cross-flux minus the positive exterior
Xi-return flux. -/
theorem correctedBoundaryScaleFluxMismatch_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    correctedBoundaryScaleFluxMismatch carrier =
      2 * hierarchyMultiplier (sigma, tau) *
          (1 - hierarchyMultiplier (sigma, tau)) *
          ‖carrierCollarMode carrier‖ ^ 2 -
        2 * ‖carrierBoundaryReturnMode carrier‖ ^ 2 := by
  rw [correctedBoundaryScaleFluxMismatch,
    signedGreenFlux_carrierFoldScaleCollarBoundaryPort,
    signedGreenFlux_carrierBoundaryReturnPort]

/-- Closing the mismatch is exactly equality of the two independently
constructed signed fluxes.  This theorem does not establish either side. -/
theorem correctedBoundaryScaleFluxMismatch_eq_zero_iff
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    correctedBoundaryScaleFluxMismatch carrier = 0 ↔
      signedGreenFlux
          (carrierFoldScaleCollarBoundaryPort carrier) =
        signedGreenFlux (carrierBoundaryReturnPort carrier) := by
  unfold correctedBoundaryScaleFluxMismatch
  exact sub_eq_zero

/-- At a native Xi zero only the independently constructed Fold scale flux
remains in the mismatch. -/
theorem correctedBoundaryScaleFluxMismatch_of_nativeXiEEP_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    correctedBoundaryScaleFluxMismatch carrier =
      2 * hierarchyMultiplier (sigma, tau) *
          (1 - hierarchyMultiplier (sigma, tau)) *
        ‖carrierCollarMode carrier‖ ^ 2 := by
  rw [correctedBoundaryScaleFluxMismatch_eq,
    carrierBoundaryReturnMode_eq_zero_of_nativeXiEEP_eq_zero carrier hzero]
  norm_num

/-- Therefore, at a native Xi zero, proposed scale/return gluing is
equivalent to vanishing of the Fold scale flux.  Xi closure alone has not
proved this equation. -/
theorem correctedBoundaryScaleFluxMismatch_eq_zero_iff_scaleFlux_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    correctedBoundaryScaleFluxMismatch carrier = 0 ↔
      signedGreenFlux
          (carrierFoldScaleCollarBoundaryPort carrier) = 0 := by
  rw [correctedBoundaryScaleFluxMismatch_eq_zero_iff,
    signedGreenFlux_carrierBoundaryReturnPort_eq_zero_of_nativeXiEEP_eq_zero
      carrier hzero]

/-- Fully expanded version of the preceding valid equivalence. -/
theorem correctedBoundaryScaleFluxMismatch_eq_zero_iff_factor_eq_zero
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau)
    (hzero : nativeXiEEP sigma tau = 0) :
    correctedBoundaryScaleFluxMismatch carrier = 0 ↔
      2 * hierarchyMultiplier (sigma, tau) *
          (1 - hierarchyMultiplier (sigma, tau)) *
        ‖carrierCollarMode carrier‖ ^ 2 = 0 := by
  rw [correctedBoundaryScaleFluxMismatch_of_nativeXiEEP_eq_zero
    carrier hzero]

/-! ## The honest flux-closure predicate -/

/--
The bare closure equation for the Fold scale flux and oppositely oriented
exterior-return flux.  This proposition contains no cell, path, incidence,
or authentication data.  A future geometric gluing theorem may imply it,
but an inhabitant of this predicate alone does not authenticate such a
gluing.
-/
def HasCorrectedBoundaryScaleFluxClosure
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : Prop :=
  signedGreenFlux
      (carrierFoldScaleCollarBoundaryPort carrier) +
    signedGreenFlux (carrierBoundaryReturnPort carrier).reverse = 0

/-- Flux closure is exactly vanishing of the measured mismatch.  This is an
algebraic equivalence, not a construction of a geometric gluing certificate. -/
theorem hasCorrectedBoundaryScaleFluxClosure_iff
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    HasCorrectedBoundaryScaleFluxClosure carrier ↔
      correctedBoundaryScaleFluxMismatch carrier = 0 := by
  rw [HasCorrectedBoundaryScaleFluxClosure,
    ← correctedBoundaryScaleFluxMismatch_eq_gluedFlux]

/-! ## One-record same-current provenance -/

/-- All data in this boundary/scale comparison are projections of the same
generated carrier.  The record deliberately contains no gluing field. -/
structure HasSameCurrentCorrectedBoundaryScaleFluxProvenance
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : Prop where
  tileNative : HasTileNativeSourceProvenance carrier
  foldGreen : HasSameCurrentFoldGreenProvenance carrier
  returnLegal :
    SatisfiesAnalyticFoldTangent sigma tau
      (carrierBoundaryReturnTangent carrier)
  returnBoundary :
    (carrierBoundaryReturnTangent carrier).boundary =
      carrierBoundarySource carrier
  returnTraces :
    (carrierBoundaryReturnPort carrier).value =
        carrierBoundaryReturnMode carrier ∧
      (carrierBoundaryReturnPort carrier).normalFlux =
        carrierBoundaryReturnMode carrier
  mismatchNormalForm :
    correctedBoundaryScaleFluxMismatch carrier =
      2 * hierarchyMultiplier (sigma, tau) *
          (1 - hierarchyMultiplier (sigma, tau)) *
          ‖carrierCollarMode carrier‖ ^ 2 -
        2 * ‖carrierBoundaryReturnMode carrier‖ ^ 2

/-- Unconditional same-current provenance for the corrected comparison. -/
theorem sameCurrentCorrectedBoundaryScaleFluxProvenance
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    HasSameCurrentCorrectedBoundaryScaleFluxProvenance
      carrier where
  tileNative := tileNativeSourceProvenance carrier
  foldGreen := sameCurrentFoldGreenProvenance carrier
  returnLegal := carrierBoundaryReturnTangent_legal carrier
  returnBoundary := carrierBoundaryReturnTangent_boundary carrier
  returnTraces := carrierBoundaryReturnPort_traces carrier
  mismatchNormalForm :=
    correctedBoundaryScaleFluxMismatch_eq carrier

end

end NativeCanonicalEulerCorrectedBoundaryScaleFlux
end AnalyticEEP
end HatHull
end EEPRH
