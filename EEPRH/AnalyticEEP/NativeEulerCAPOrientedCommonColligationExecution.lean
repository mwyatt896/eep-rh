import EEPRH.AnalyticEEP.NativeEulerCAPOrientedDegreePair
import EEPRH.AnalyticEEP.NativeEulerCAPPrimitiveReservoirIncidence

/-!
# Execution of the oriented common-colligation gate

The adjacent-degree carrier supplies the missing sign-indefinite metric.  This
file tests the next approved gate: does the already authenticated Fold-by-scale
prism close the arithmetic and oriented scale ports without an additional
law?

The answer is exact.  At a closed Euler exterior and on a nonzero state,
oriented arithmetic/scale matching is equivalent to centeredness.  The
primitive prism's remaining collar trace also vanishes exactly at
centeredness, provided the collar is nonzero.  Therefore the existing prism
does not independently force the gluing; it represents the same unresolved
condition on a different boundary component.

This is a finite symbolic result.  It does not use positivity, analytic
completion, an Xi-zero location, RH, or a declared admission predicate.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPOrientedCommonColligationExecution

open NativeCriticalStripDependency
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPGradedGreenColligation
open NativeEulerCAPGradedScaleConnection
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOrientedDegreePair
open NativeEulerCAPPrimitiveReservoirIncidence
open NativeEulerCAPSourceFacingColligation
open NativeEulerMellinCrossCarrierFactorization
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The oriented arithmetic/scale interface -/

/-- Equality of the fixed oriented adjacent-degree energy and the independent
arithmetic Euler boundary flux. -/
def OrientedArithmeticCAPFluxMatch
    (cutoff : ℕ) (point : SpectralPoint)
    (state : DegreeTwoHatParentHilbert) : Prop :=
  orientedDegreeJEnergy
      (orientedDegreePair (hierarchyMultiplier point) state) =
    signedGreenFlux (canonicalEulerSourcePort cutoff point)

/-- The oriented formulation is exactly equivalent to the existing signed
graded formulation; no scalar or state information is discarded. -/
theorem orientedArithmeticCAPFluxMatch_iff_graded
    (cutoff : ℕ) (point : SpectralPoint)
    (state : DegreeTwoHatParentHilbert) :
    OrientedArithmeticCAPFluxMatch cutoff point state ↔
      GradedArithmeticCAPFluxMatch cutoff point state := by
  unfold OrientedArithmeticCAPFluxMatch GradedArithmeticCAPFluxMatch
  rw [orientedDegreeJEnergy_eq_signedGreenFlux]

/-- At a closed arithmetic boundary, the oriented match on a nonzero state is
equivalent to the center line. -/
theorem orientedArithmeticCAPFluxMatch_iff_centered_of_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint}
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    OrientedArithmeticCAPFluxMatch cutoff point state ↔
      point.1 = (1 / 2 : ℝ) := by
  rw [orientedArithmeticCAPFluxMatch_iff_graded]
  exact gradedArithmeticCAPFluxMatch_iff_centered_of_boundary_zero
    hstate hboundary

/-! ## Test against the authenticated Fold-by-scale prism -/

/-- With a nonzero arithmetic collar, closing the primitive Fold-by-scale
side trace is equivalent to matching the oriented arithmetic and scale ports.
This equivalence is useful, but it is not a proof that either proposition
holds: both are exactly centeredness. -/
theorem orientedMatch_iff_primitivePrismTraceClosed
    {cutoff : ℕ} {point : SpectralPoint}
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0) :
    OrientedArithmeticCAPFluxMatch cutoff point state ↔
      primitiveReservoirBoundaryTrace cutoff point = 0 := by
  rw [orientedArithmeticCAPFluxMatch_iff_centered_of_boundary_zero
      hstate hboundary,
    primitiveReservoirBoundaryTrace_eq_zero_iff_centered
      hboundary hcollar]

/-- The authenticated primitive prism cannot close its collar at a
strict-right closed Euler exterior with a nonzero collar. -/
theorem primitivePrismTrace_ne_zero_of_strictRight
    {cutoff : ℕ} {point : SpectralPoint}
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    primitiveReservoirBoundaryTrace cutoff point ≠ 0 := by
  intro htrace
  have hcenter : point.1 = (1 / 2 : ℝ) :=
    (primitiveReservoirBoundaryTrace_eq_zero_iff_centered
      hboundary hcollar).mp htrace
  linarith

/-- Nor can the oriented arithmetic and scale ports match there on a
nonzero state.  The oriented carrier fixes the sign obstruction, but it does
not manufacture the absent cross-role gluing law. -/
theorem orientedArithmeticCAPFluxMatch_fails_of_strictRight
    {cutoff : ℕ} {point : SpectralPoint}
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    ¬ OrientedArithmeticCAPFluxMatch cutoff point state := by
  intro hmatch
  have hcenter : point.1 = (1 / 2 : ℝ) :=
    (orientedArithmeticCAPFluxMatch_iff_centered_of_boundary_zero
      hstate hboundary).mp hmatch
  linarith

/-- Bundled finite-gate audit.  At a strict-right closed state with nonzero
collar, the primitive side remains open and the oriented ports do not match.
This is the precise reason analytic telescoping cannot yet be invoked. -/
theorem orientedCommonColligation_finiteGate_fails_of_strictRight
    {cutoff : ℕ} {point : SpectralPoint}
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    primitiveReservoirBoundaryTrace cutoff point ≠ 0 ∧
      ¬ OrientedArithmeticCAPFluxMatch cutoff point state :=
  ⟨primitivePrismTrace_ne_zero_of_strictRight
      hboundary hcollar hpoint,
    orientedArithmeticCAPFluxMatch_fails_of_strictRight
      hstate hboundary hpoint⟩

/-- The canonical nonlinear Euler junction is already fully typed and legal,
but that legality does not close the independent scale collar.  Under exterior
closure and a nonzero collar, the latter still closes exactly at the center.
This rules out the possibility that the missing step was merely failure to
reuse the existing inter-role Fold law. -/
theorem canonicalTypedJunctionLegal_but_prismClosure_iff_centered
    {cutoff : ℕ} {point : SpectralPoint}
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0) :
    SatisfiesTypedEulerCAPJunction cutoff (spectralPointComplex point)
        (finiteEulerCAPJunctionSource cutoff (spectralPointComplex point)) ∧
      (primitiveReservoirBoundaryTrace cutoff point = 0 ↔
        point.1 = (1 / 2 : ℝ)) :=
  ⟨finiteEulerCAPJunctionSource_typed_legal
      cutoff (spectralPointComplex point),
    primitiveReservoirBoundaryTrace_eq_zero_iff_centered
      hboundary hcollar⟩

/-! ## What an additional incidence law would have to prove -/

/-- A candidate new cross-role incidence law must make the primitive side
trace close whenever the independently constructed Euler exterior closes.
The definition contains no center-line, norm, zero-location, or RH clause. -/
def PrimitivePrismClosesAtEveryClosedEulerExterior : Prop :=
  ∀ (cutoff : ℕ) (point : SpectralPoint),
    junctionBoundarySource cutoff (spectralPointComplex point) = 0 →
      primitiveReservoirBoundaryTrace cutoff point = 0

/-- Such a universal closure law immediately forces centeredness at every
closed point with a nonzero collar.  This proves that merely postulating the
law would insert the critical-line selection; it must instead be derived from
new authenticated incidence data. -/
theorem centered_of_universalPrimitivePrismClosure
    (hclosure : PrimitivePrismClosesAtEveryClosedEulerExterior)
    {cutoff : ℕ} {point : SpectralPoint}
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0) :
    point.1 = (1 / 2 : ℝ) := by
  exact (primitiveReservoirBoundaryTrace_eq_zero_iff_centered
    hboundary hcollar).mp (hclosure cutoff point hboundary)

end

end NativeEulerCAPOrientedCommonColligationExecution
end AnalyticEEP
end HatHull
end EEPRH
