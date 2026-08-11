import EEPRH.AnalyticEEP.NativeCanonicalEulerTileCarrier
import EEPRH.AnalyticEEP.NativeCanonicalEulerAnalyticFoldSignedGreen

/-!
# Same-current Fold--Green provenance for the canonical Euler carrier

The corrected analytic carrier is a generated tile-native object, rather
than an arbitrary scalar payload placed in an unrelated hierarchy.  This
file makes that dependency explicit for the Fold--Green layer.

For a single `CanonicalEulerTileCarrier`, it projects the Mellin, collar,
and completed-boundary roles from the carrier's root source, constructs the
correct additive Fold finite difference from that same collar, and builds
the signed scale port from that same tangent.  Source uniqueness then
identifies each projection with the previously proved corrected analytic
object.  The exact signed Green identity and augmented lossless balance are
therefore re-exported as statements about one carrier.

The imported analytic Fold--Green layer remains generic in a real multiplier.
Every API in this file whose name begins with `carrierScale` or
`carrierFoldScale`, however, uses the carrier-owned value
`hierarchyMultiplier (sigma, tau)` and accepts no free scale parameter.

There is no zero, admission, passivity, residual-vanishing, critical-line,
or Riemann-hypothesis premise in this file.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerSameCurrentFoldGreen

open scoped RealInnerProductSpace
open NativeCanonicalEulerAnalyticPacket
open NativeCanonicalEulerAnalyticFoldSector
open NativeCanonicalEulerAnalyticFoldSignedGreen
open NativeCanonicalEulerCAPCoordinates
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPFoldTangent
open NativeEulerCAPScaleCollarGreenFactorization
open NativeEulerCAPTileFirst
open NativeEulerCAPTileFirstLedger
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiHatOperator

noncomputable section

/-! ## Carrier-projected arithmetic roles -/

/-- The Mellin role read from the root of this carrier. -/
def carrierMellinSource
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : PhaseScalar :=
  rootSource carrier primeCell 1

/-- The Fold weight read from the root of this carrier. -/
def carrierWeightSource
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : PhaseScalar :=
  rootSource carrier archimedeanCell 1

/-- The neutral additive reservoir read from the root of this carrier. -/
def carrierNeutralSource
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : PhaseScalar :=
  rootSource carrier poleCell 1

/-- The Fold collar read from the root of this carrier. -/
def carrierCollarSource
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : PhaseScalar :=
  rootSource carrier collarCell 1

/-- The completed exterior boundary read from the root of this carrier. -/
def carrierBoundarySource
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : PhaseScalar :=
  rootSource carrier boundaryCell 0

@[simp]
theorem carrierMellinSource_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierMellinSource carrier = analyticEulerMellinSource sigma tau := by
  rw [carrierMellinSource, rootSource_eq]
  rfl

@[simp]
theorem carrierWeightSource_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierWeightSource carrier = analyticEulerWeightSource sigma tau := by
  rw [carrierWeightSource, rootSource_eq]
  rfl

@[simp]
theorem carrierNeutralSource_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierNeutralSource carrier = analyticEulerNeutralSource := by
  rw [carrierNeutralSource, rootSource_eq]
  rfl

@[simp]
theorem carrierCollarSource_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierCollarSource carrier = analyticEulerCollarSource sigma tau := by
  rw [carrierCollarSource, rootSource_eq]
  rfl

@[simp]
theorem carrierBoundarySource_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierBoundarySource carrier = analyticEulerBoundarySource sigma tau := by
  rw [carrierBoundarySource, rootSource_eq]
  rfl

/-- The carrier Mellin role agrees with the completed-current Mellin read. -/
theorem completedCurrent_mellin_eq_carrierMellinSource
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    closedCAPCoordinatesToReciprocal
        (((completedCurrent carrier).coordinateLayer 0)
          |>.coordinate primeCell) 1 =
      carrierMellinSource carrier := by
  rw [completedCurrent_root_decode]
  simp only [carrierMellinSource]

/-- The carrier boundary agrees with the completed-current exterior read. -/
theorem completedCurrent_boundary_eq_carrierBoundarySource
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    closedCAPCoordinatesToReciprocal
        (((completedCurrent carrier).coordinateLayer 0)
          |>.coordinate boundaryCell) 0 =
      carrierBoundarySource carrier := by
  rw [completedCurrent_root_decode]
  simp only [carrierBoundarySource]

/-- The same carrier's Mellin projection is paired theta--Mellin. -/
@[simp]
theorem carrierMellinSource_eq_pairedMellinIntegral
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierMellinSource carrier = pairedMellinIntegral sigma tau := by
  rw [carrierMellinSource_eq]
  rfl

/-- The same carrier's exterior projection is native completed Xi. -/
@[simp]
theorem carrierBoundarySource_eq_nativeXiEEP
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierBoundarySource carrier = nativeXiEEP sigma tau := by
  rw [carrierBoundarySource_eq,
    analyticEulerBoundarySource_eq_nativeXiEEP]

/-! ## Carrier-derived corrected Fold tangent -/

/--
The corrected hierarchy finite difference built from the carrier itself.
Its multiplier is `hierarchyMultiplier (sigma, tau)`, fixed by the carrier's
spectral indices.  The three primitive variations are `(1-m)M`, `0`, and
`0`; the carrier's already authenticated collar supplies both the collar and
additive-boundary variations.  Thus no independently chosen scalar hierarchy
enters here.
-/
def carrierScaleFiniteDifferenceTangent
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    EulerCAPJunctionVariation :=
  {
    prime :=
      analyticScaleFiniteDifferenceCoefficient
          (carrierHierarchyMultiplier carrier) *
        carrierMellinSource carrier
    archimedean := 0
    pole := 0
    collar :=
      analyticScaleFiniteDifferenceCoefficient
          (carrierHierarchyMultiplier carrier) *
        carrierCollarSource carrier
    boundary :=
      analyticScaleFiniteDifferenceCoefficient
          (carrierHierarchyMultiplier carrier) *
        carrierCollarSource carrier
  }

/-- Source uniqueness identifies the carrier-derived tangent with the
already proved corrected analytic Fold tangent. -/
@[simp]
theorem carrierScaleFiniteDifferenceTangent_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierScaleFiniteDifferenceTangent carrier =
      analyticScaleFiniteDifferenceTangent sigma tau
        (hierarchyMultiplier (sigma, tau)) := by
  apply EulerCAPJunctionVariation.ext <;>
    simp [carrierScaleFiniteDifferenceTangent,
      carrierHierarchyMultiplier,
      carrierMellinSource_eq, carrierCollarSource_eq,
      analyticScaleFiniteDifferenceTangent_prime,
      analyticScaleFiniteDifferenceTangent_archimedean,
      analyticScaleFiniteDifferenceTangent_pole,
      analyticScaleFiniteDifferenceTangent_collar,
      analyticScaleFiniteDifferenceTangent_boundary]

/-- The carrier-derived tangent satisfies the corrected additive Fold chain
rule, with no spectral-selection premise. -/
theorem carrierScaleFiniteDifferenceTangent_legal
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    SatisfiesAnalyticFoldTangent sigma tau
      (carrierScaleFiniteDifferenceTangent carrier) := by
  rw [carrierScaleFiniteDifferenceTangent_eq]
  exact analyticScaleFiniteDifferenceTangent_legal sigma tau
    (hierarchyMultiplier (sigma, tau))

/-! ## Carrier-derived collar modes and scale port -/

/-- Positive-carrier realization of this carrier's own Fold collar. -/
def carrierCollarMode
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : SpectralHatHilbert :=
  traceMode (carrierCollarSource carrier)

@[simp]
theorem carrierCollarMode_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierCollarMode carrier = analyticEulerCollarMode sigma tau := by
  simp [carrierCollarMode, analyticEulerCollarMode]

/-- Transported visible collar at one real hierarchy step. -/
def carrierScaleCollarVisibleMode
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : SpectralHatHilbert :=
  scalarScaleCollarVisible (carrierHierarchyMultiplier carrier)
    (carrierCollarMode carrier)

@[simp]
theorem carrierScaleCollarVisibleMode_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierScaleCollarVisibleMode carrier =
      analyticScaleCollarVisibleMode sigma tau
        (hierarchyMultiplier (sigma, tau)) := by
  simp [carrierScaleCollarVisibleMode,
    carrierHierarchyMultiplier,
    analyticScaleCollarVisibleMode]

/-- The Fold-tangent boundary variation, read as a positive-carrier mode. -/
def carrierScaleFiniteDifferenceBoundaryMode
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : SpectralHatHilbert :=
  outerCAPBoundaryValueMode
    (carrierScaleFiniteDifferenceTangent carrier)

@[simp]
theorem carrierScaleFiniteDifferenceBoundaryMode_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierScaleFiniteDifferenceBoundaryMode carrier =
      analyticScaleFiniteDifferenceBoundaryMode sigma tau
        (hierarchyMultiplier (sigma, tau)) := by
  unfold carrierScaleFiniteDifferenceBoundaryMode
    analyticScaleFiniteDifferenceBoundaryMode
  rw [carrierScaleFiniteDifferenceTangent_eq]

/-- The same detail, expressed directly as `(1-m)` times this carrier's
collar. -/
def carrierScaleCollarDetailMode
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : SpectralHatHilbert :=
  scalarScaleCollarDetail (carrierHierarchyMultiplier carrier)
    (carrierCollarMode carrier)

@[simp]
theorem carrierScaleCollarDetailMode_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierScaleCollarDetailMode carrier =
      analyticScaleFiniteDifferenceBoundaryMode sigma tau
        (hierarchyMultiplier (sigma, tau)) := by
  rw [carrierScaleCollarDetailMode, carrierHierarchyMultiplier_eq,
    carrierCollarMode_eq]
  exact (analyticScaleFiniteDifferenceBoundaryMode_eq_detail
    sigma tau (hierarchyMultiplier (sigma, tau))).symm

/-- Fold differentiation and direct collar detail are the same mode. -/
theorem carrierScaleFiniteDifferenceBoundaryMode_eq_detail
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierScaleFiniteDifferenceBoundaryMode carrier =
      carrierScaleCollarDetailMode carrier := by
  rw [carrierScaleFiniteDifferenceBoundaryMode_eq,
    carrierScaleCollarDetailMode_eq]

/-- Signed scale port whose value and normal trace both come from this one
carrier and its corrected Fold tangent. -/
def carrierFoldScaleCollarBoundaryPort
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    SignedBoundaryPort SpectralHatHilbert where
  value := carrierScaleCollarVisibleMode carrier
  normalFlux :=
    carrierScaleFiniteDifferenceBoundaryMode carrier

@[simp]
theorem carrierFoldScaleCollarBoundaryPort_eq
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    carrierFoldScaleCollarBoundaryPort carrier =
      analyticFoldScaleCollarBoundaryPort sigma tau
        (hierarchyMultiplier (sigma, tau)) := by
  unfold carrierFoldScaleCollarBoundaryPort
    analyticFoldScaleCollarBoundaryPort
  rw [carrierScaleCollarVisibleMode_eq,
    carrierScaleFiniteDifferenceBoundaryMode_eq]

/-! ## Exact same-current signed Green laws -/

/-- The Fold scale port retains its exact signed cross-flux. -/
theorem signedGreenFlux_carrierFoldScaleCollarBoundaryPort
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    signedGreenFlux
        (carrierFoldScaleCollarBoundaryPort carrier) =
      2 * hierarchyMultiplier (sigma, tau) *
          (1 - hierarchyMultiplier (sigma, tau)) *
        ‖carrierCollarMode carrier‖ ^ 2 := by
  rw [carrierFoldScaleCollarBoundaryPort_eq,
    signedGreenFlux_analyticFoldScaleCollarBoundaryPort,
    carrierCollarMode_eq]

/-- Exact signed Fold--Green identity for projections of one canonical
tile-native carrier. -/
theorem carrierFoldScaleCollarGreenIdentity
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    ‖carrierCollarMode carrier‖ ^ 2 -
        ‖carrierScaleCollarVisibleMode carrier‖ ^ 2 =
      ‖carrierScaleFiniteDifferenceBoundaryMode carrier‖ ^ 2 +
        signedGreenFlux
          (carrierFoldScaleCollarBoundaryPort carrier) := by
  rw [carrierCollarMode_eq,
    carrierScaleCollarVisibleMode_eq,
    carrierScaleFiniteDifferenceBoundaryMode_eq,
    carrierFoldScaleCollarBoundaryPort_eq]
  exact analyticFoldScaleCollarGreenIdentity sigma tau
    (hierarchyMultiplier (sigma, tau))

/-- The same exact statement packaged as the augmented lossless balance. -/
theorem carrierFoldScaleCollarHasAugmentedLosslessBalance
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    HasAugmentedLosslessBalance
      (carrierCollarMode carrier)
      (carrierScaleCollarVisibleMode carrier)
      (carrierScaleFiniteDifferenceBoundaryMode carrier)
      (carrierFoldScaleCollarBoundaryPort carrier) := by
  rw [carrierCollarMode_eq,
    carrierScaleCollarVisibleMode_eq,
    carrierScaleFiniteDifferenceBoundaryMode_eq,
    carrierFoldScaleCollarBoundaryPort_eq]
  exact analyticFoldScaleCollarHasAugmentedLosslessBalance
    sigma tau (hierarchyMultiplier (sigma, tau))

/-! ## One-record provenance certificate -/

/--
All objects used by the corrected Fold--Green law originate in one generated
carrier.  In particular, the completed CAP current, Mellin and Xi reads,
Fold tangent, collar detail, and signed scale port cannot be supplied as
independent payloads.
-/
structure HasSameCurrentFoldGreenProvenance
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) : Prop where
  rootLegal :
    SatisfiesCanonicalEulerAnalyticJunction sigma tau
      (rootSource carrier)
  completedFromRoot :
    completedCurrent carrier = canonicalEulerAnalyticCurrent sigma tau
  mellinFromCompletion :
    closedCAPCoordinatesToReciprocal
        (((completedCurrent carrier).coordinateLayer 0)
          |>.coordinate primeCell) 1 =
      carrierMellinSource carrier
  mellinCanonical :
    carrierMellinSource carrier = pairedMellinIntegral sigma tau
  boundaryFromCompletion :
    closedCAPCoordinatesToReciprocal
        (((completedCurrent carrier).coordinateLayer 0)
          |>.coordinate boundaryCell) 0 =
      carrierBoundarySource carrier
  boundaryCanonical :
    carrierBoundarySource carrier = nativeXiEEP sigma tau
  tangentFromRoot :
    carrierScaleFiniteDifferenceTangent carrier =
      analyticScaleFiniteDifferenceTangent sigma tau
        (hierarchyMultiplier (sigma, tau))
  detailFromTangent :
    carrierScaleFiniteDifferenceBoundaryMode carrier =
      carrierScaleCollarDetailMode carrier
  scalePortFromTangent :
    carrierFoldScaleCollarBoundaryPort carrier =
      analyticFoldScaleCollarBoundaryPort sigma tau
        (hierarchyMultiplier (sigma, tau))
  signedGreenLaw :
    ‖carrierCollarMode carrier‖ ^ 2 -
        ‖carrierScaleCollarVisibleMode carrier‖ ^ 2 =
      ‖carrierScaleFiniteDifferenceBoundaryMode carrier‖ ^ 2 +
        signedGreenFlux
          (carrierFoldScaleCollarBoundaryPort carrier)
  augmentedBalance :
    HasAugmentedLosslessBalance
      (carrierCollarMode carrier)
      (carrierScaleCollarVisibleMode carrier)
      (carrierScaleFiniteDifferenceBoundaryMode carrier)
      (carrierFoldScaleCollarBoundaryPort carrier)

/-- The canonical tile carrier has complete same-current Fold--Green
provenance at the hierarchy multiplier fixed by `(sigma, tau)`. -/
theorem sameCurrentFoldGreenProvenance
    {sigma tau : ℝ}
    (carrier : CanonicalEulerTileCarrier sigma tau) :
    HasSameCurrentFoldGreenProvenance carrier where
  rootLegal := rootSource_legal carrier
  completedFromRoot := completedCurrent_eq_canonical carrier
  mellinFromCompletion :=
    completedCurrent_mellin_eq_carrierMellinSource carrier
  mellinCanonical := carrierMellinSource_eq_pairedMellinIntegral carrier
  boundaryFromCompletion :=
    completedCurrent_boundary_eq_carrierBoundarySource carrier
  boundaryCanonical := carrierBoundarySource_eq_nativeXiEEP carrier
  tangentFromRoot := carrierScaleFiniteDifferenceTangent_eq carrier
  detailFromTangent :=
    carrierScaleFiniteDifferenceBoundaryMode_eq_detail carrier
  scalePortFromTangent :=
    carrierFoldScaleCollarBoundaryPort_eq carrier
  signedGreenLaw := carrierFoldScaleCollarGreenIdentity carrier
  augmentedBalance :=
    carrierFoldScaleCollarHasAugmentedLosslessBalance carrier

end

end NativeCanonicalEulerSameCurrentFoldGreen
end AnalyticEEP
end HatHull
end EEPRH
