import EEPRH.AnalyticEEP.NativeCanonicalEulerAnalyticFoldSector
import EEPRH.AnalyticEEP.NativeEulerCAPScaleCollarGreenFactorization
import EEPRH.AnalyticEEP.NativeEulerCAPAugmentedSignedGreen
import EEPRH.AnalyticEEP.NativeEulerCAPTileFirstLedger

/-!
# The corrected analytic Fold tangent and its signed scale-collar Green law

The all-strip canonical Euler packet uses the additive completed-boundary law

`C = W * M`, `B = N + C`.

Consequently the finite difference produced by one real scale multiplier `m`
is differentiated in the Mellin input only:

`delta M = (1-m) M`, `delta W = delta N = 0`.

The corrected Fold tangent then forces

`delta C = delta B = (1-m) C`.

This file retains that finite difference as the normal trace of the *scale*
collar.  The visible trace is `m C`.  Hence the resulting Hilbert boundary
port is exactly the universal signed collar port and carries the full cross
term

`2 m (1-m) ||C||^2`.

There are two distinct oriented interfaces here.  The exterior
`collar -> boundary` incidence has normal trace `delta B - delta C = 0`, as
it must for the additive completed boundary.  The scale seam instead pairs
the transported collar `m C` with the finite-difference trace `delta B`.
Conflating these two interfaces would erase the signed cross-flux.  The
definitions below keep them separate.

No zero, admission, passivity, critical-line statement, residual-vanishing
claim, or RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerAnalyticFoldSignedGreen

open scoped RealInnerProductSpace
open NativeCanonicalEulerAnalyticPacket
open NativeCanonicalEulerAnalyticFoldSector
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPFoldTangent
open NativeEulerCAPScaleCollarGreenFactorization
open NativeEulerCAPTileFirstLedger
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiHatOperator

noncomputable section

/-! ## The corrected finite-difference Fold tangent -/

/-- Native phase coefficient of the real finite difference `1-m`. -/
def analyticScaleFiniteDifferenceCoefficient
    (multiplier : ℝ) : PhaseScalar :=
  phaseRealScale (1 - multiplier)

/--
The corrected additive Fold tangent for one hierarchy finite difference.
Only the Mellin source varies.  The weight and neutral reservoir are held
fixed.
-/
def analyticScaleFiniteDifferenceTangent
    (sigma tau multiplier : ℝ) : EulerCAPJunctionVariation :=
  canonicalAnalyticFoldTangent sigma tau
    (analyticScaleFiniteDifferenceCoefficient multiplier *
      analyticEulerMellinSource sigma tau)
    0
    0

@[simp]
theorem analyticScaleFiniteDifferenceTangent_prime
    (sigma tau multiplier : ℝ) :
    (analyticScaleFiniteDifferenceTangent sigma tau multiplier).prime =
      analyticScaleFiniteDifferenceCoefficient multiplier *
        analyticEulerMellinSource sigma tau :=
  rfl

@[simp]
theorem analyticScaleFiniteDifferenceTangent_archimedean
    (sigma tau multiplier : ℝ) :
    (analyticScaleFiniteDifferenceTangent sigma tau multiplier).archimedean =
      0 :=
  rfl

@[simp]
theorem analyticScaleFiniteDifferenceTangent_pole
    (sigma tau multiplier : ℝ) :
    (analyticScaleFiniteDifferenceTangent sigma tau multiplier).pole = 0 :=
  rfl

/-- The Fold chain rule, rather than a separate declaration, produces the
scale-collar finite difference. -/
theorem analyticScaleFiniteDifferenceTangent_collar
    (sigma tau multiplier : ℝ) :
    (analyticScaleFiniteDifferenceTangent sigma tau multiplier).collar =
      analyticScaleFiniteDifferenceCoefficient multiplier *
        analyticEulerCollarSource sigma tau := by
  simp [analyticScaleFiniteDifferenceTangent,
    analyticScaleFiniteDifferenceCoefficient,
    analyticEulerCollarSource]
  ring

/-- Additive completion transports the same finite difference to the outer
boundary: `delta B = delta N + delta C = delta C`. -/
theorem analyticScaleFiniteDifferenceTangent_boundary
    (sigma tau multiplier : ℝ) :
    (analyticScaleFiniteDifferenceTangent sigma tau multiplier).boundary =
      analyticScaleFiniteDifferenceCoefficient multiplier *
        analyticEulerCollarSource sigma tau := by
  simp [analyticScaleFiniteDifferenceTangent,
    analyticScaleFiniteDifferenceCoefficient,
    analyticEulerCollarSource]
  ring

/-- The finite-difference tangent is legal for every real multiplier and
every spectral parameter. -/
theorem analyticScaleFiniteDifferenceTangent_legal
    (sigma tau multiplier : ℝ) :
    SatisfiesAnalyticFoldTangent sigma tau
      (analyticScaleFiniteDifferenceTangent sigma tau multiplier) := by
  exact canonicalAnalyticFoldTangent_legal sigma tau
    (analyticScaleFiniteDifferenceCoefficient multiplier *
      analyticEulerMellinSource sigma tau)
    0
    0

/-- The hierarchy-specialized corrected tangent. -/
def canonicalHierarchyScaleFiniteDifferenceTangent
    (point : SpectralPoint) : EulerCAPJunctionVariation :=
  analyticScaleFiniteDifferenceTangent point.1 point.2
    (hierarchyMultiplier point)

/-! ## The same Fold collar on the positive spectral carrier -/

/-- Spectral realization of the actual corrected Fold collar `C = W*M`. -/
def analyticEulerCollarMode
    (sigma tau : ℝ) : SpectralHatHilbert :=
  traceMode (analyticEulerCollarSource sigma tau)

/-- The transported visible collar after one scalar hierarchy step. -/
def analyticScaleCollarVisibleMode
    (sigma tau multiplier : ℝ) : SpectralHatHilbert :=
  scalarScaleCollarVisible multiplier
    (analyticEulerCollarMode sigma tau)

/--
The scale-seam normal trace, extracted from the corrected additive Fold
tangent's outer boundary variation.  This is deliberately not the exterior
`boundary-collar` incidence, which vanishes for an additive boundary.
-/
def analyticScaleFiniteDifferenceBoundaryMode
    (sigma tau multiplier : ℝ) : SpectralHatHilbert :=
  outerCAPBoundaryValueMode
    (analyticScaleFiniteDifferenceTangent sigma tau multiplier)

/-- The Fold-derived boundary mode is exactly the universal scale-collar
detail `(1-m) C`. -/
theorem analyticScaleFiniteDifferenceBoundaryMode_eq_detail
    (sigma tau multiplier : ℝ) :
    analyticScaleFiniteDifferenceBoundaryMode sigma tau multiplier =
      scalarScaleCollarDetail multiplier
        (analyticEulerCollarMode sigma tau) := by
  change
    spectralHatMultiplicationOperator
        ((analyticScaleFiniteDifferenceTangent
          sigma tau multiplier).boundary) xiOperatorTestState =
      (1 - multiplier) •
        spectralHatMultiplicationOperator
          (analyticEulerCollarSource sigma tau) xiOperatorTestState
  rw [analyticScaleFiniteDifferenceTangent_boundary]
  exact spectralHatMultiplication_phaseRealScale
    (1 - multiplier) (analyticEulerCollarSource sigma tau)

/--
The corrected scale-collar boundary port.  Its value is the transported
collar, while its normal flux is the actual Fold finite difference read at
the additive outer boundary.
-/
def analyticFoldScaleCollarBoundaryPort
    (sigma tau multiplier : ℝ) :
    SignedBoundaryPort SpectralHatHilbert where
  value := analyticScaleCollarVisibleMode sigma tau multiplier
  normalFlux :=
    analyticScaleFiniteDifferenceBoundaryMode sigma tau multiplier

/-- The corrected Fold-extracted port is definitionally the universal signed
scale-collar port after identifying its Fold-derived normal trace. -/
theorem analyticFoldScaleCollarBoundaryPort_eq_scalarPort
    (sigma tau multiplier : ℝ) :
    analyticFoldScaleCollarBoundaryPort sigma tau multiplier =
      scalarScaleCollarPort multiplier
        (analyticEulerCollarMode sigma tau) := by
  unfold analyticFoldScaleCollarBoundaryPort scalarScaleCollarPort
    analyticScaleCollarVisibleMode
  rw [analyticScaleFiniteDifferenceBoundaryMode_eq_detail]

/-- The signed cross-flux is retained exactly; it is not replaced by a
nonnegative square or set to zero. -/
theorem signedGreenFlux_analyticFoldScaleCollarBoundaryPort
    (sigma tau multiplier : ℝ) :
    signedGreenFlux
        (analyticFoldScaleCollarBoundaryPort sigma tau multiplier) =
      2 * multiplier * (1 - multiplier) *
        ‖analyticEulerCollarMode sigma tau‖ ^ 2 := by
  rw [analyticFoldScaleCollarBoundaryPort_eq_scalarPort]
  exact signedGreenFlux_scalarScaleCollarPort multiplier
    (analyticEulerCollarMode sigma tau)

/--
The exact all-plane signed Green identity for the corrected additive Fold
tangent.  The positive detail is the mode extracted from `delta B`, and the
remaining phase-sensitive term is the actual signed cross-flux.
-/
theorem analyticFoldScaleCollarGreenIdentity
    (sigma tau multiplier : ℝ) :
    ‖analyticEulerCollarMode sigma tau‖ ^ 2 -
        ‖analyticScaleCollarVisibleMode sigma tau multiplier‖ ^ 2 =
      ‖analyticScaleFiniteDifferenceBoundaryMode
          sigma tau multiplier‖ ^ 2 +
        signedGreenFlux
          (analyticFoldScaleCollarBoundaryPort
            sigma tau multiplier) := by
  rw [analyticScaleFiniteDifferenceBoundaryMode_eq_detail,
    analyticFoldScaleCollarBoundaryPort_eq_scalarPort]
  exact scalarScaleCollarGreenIdentity multiplier
    (analyticEulerCollarMode sigma tau)

/-- The same identity packaged as an augmented lossless boundary balance. -/
theorem analyticFoldScaleCollarHasAugmentedLosslessBalance
    (sigma tau multiplier : ℝ) :
    HasAugmentedLosslessBalance
      (analyticEulerCollarMode sigma tau)
      (analyticScaleCollarVisibleMode sigma tau multiplier)
      (analyticScaleFiniteDifferenceBoundaryMode sigma tau multiplier)
      (analyticFoldScaleCollarBoundaryPort sigma tau multiplier) := by
  rw [hasAugmentedLosslessBalance_iff_signedGreen]
  exact analyticFoldScaleCollarGreenIdentity sigma tau multiplier

/-! ## Separation of the exterior and scale interfaces -/

/-- For the corrected additive tangent, the genuine exterior
`collar -> boundary` incidence is zero because `delta B = delta C`.
This theorem records the interface distinction explicitly; it does not erase
the nonzero scale-seam cross-flux proved above. -/
theorem outerCAPNormalFlux_analyticScaleFiniteDifferenceTangent_eq_zero
    (sigma tau multiplier : ℝ) :
    outerCAPNormalFlux
        (analyticScaleFiniteDifferenceTangent sigma tau multiplier) = 0 := by
  rw [outerCAPNormalFlux_eq,
    analyticScaleFiniteDifferenceTangent_boundary,
    analyticScaleFiniteDifferenceTangent_collar,
    sub_self]

/-- The exterior Fold port has zero signed flux, whereas the separately typed
scale port retains the transported/detail cross term. -/
theorem signedGreenFlux_tangentOuterBoundaryPort_analyticScale_eq_zero
    (sigma tau multiplier : ℝ) :
    signedGreenFlux
        (tangentOuterBoundaryPort
          (analyticScaleFiniteDifferenceTangent
            sigma tau multiplier)) = 0 := by
  have hnormal :
      outerCAPNormalFluxMode
          (analyticScaleFiniteDifferenceTangent
            sigma tau multiplier) = 0 := by
    unfold outerCAPNormalFluxMode traceMode
    rw [outerCAPNormalFlux_analyticScaleFiniteDifferenceTangent_eq_zero,
      spectralHatMultiplicationOperator_zero]
    rfl
  simp [signedGreenFlux, tangentOuterBoundaryPort, hnormal]

end

end NativeCanonicalEulerAnalyticFoldSignedGreen
end AnalyticEEP
end HatHull
end EEPRH
