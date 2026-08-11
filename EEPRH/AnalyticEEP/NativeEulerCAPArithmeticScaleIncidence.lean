import EEPRH.AnalyticEEP.NativeEulerCAPGradedGreenColligation
import EEPRH.AnalyticEEP.NativeEulerCAPCrossRoleScaleIncidence

/-!
# The finite arithmetic--scale CAP incidence audit

The existing cross-role Fold complex has five role ports over each of the
twenty-two authenticated CAP occurrences and two Fold cells over each
occurrence.  This file exposes it as a finite cochain complex and inserts the
native graded hierarchy variation.

The graded variation is a genuine cocycle at every parameter: both Fold
defects vanish occurrence by occurrence.  This proves that the arithmetic
and graded hierarchy laws are compatible inside the existing Fold cells.

The second half tests the stronger proposal that the graded scale Green port
and the canonical Euler source port are the only two boundary traces of one
lossless complex at every parameter.  Their signs rule this out on the strict
left half-plane: the graded scale flux is positive on every nonzero state,
whereas the source-facing Euler flux is always nonpositive.  Consequently a
valid all-plane incidence complex requires at least one additional
source/boundary reservoir.  This is an exact finite obstruction, not a
numerical experiment and not an RH premise.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPArithmeticScaleIncidence

open scoped BigOperators RealInnerProductSpace
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPFoldTangent
open NativeEulerCAPGradedGreenColligation
open NativeEulerCAPGradedScaleConnection
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPSourceFacingColligation
open NativeSpectralHatCoupling
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The already-authenticated finite Fold complex -/

/-- The existing complex has five role faces at each genuine CAP occurrence. -/
abbrev ArithmeticScaleFace := AuthenticatedCrossRoleScalePort

/-- It has the two native Fold cells at each genuine CAP occurrence. -/
abbrev ArithmeticScaleFoldCell :=
  CrossRoleScaleJunction × CAPOccurrence

/-- The finite complex contains `5 * 22 = 110` authenticated role faces. -/
theorem card_arithmeticScaleFace :
    Fintype.card ArithmeticScaleFace = 110 := by
  decide

/-- The finite complex contains `2 * 22 = 44` authenticated Fold cells. -/
theorem card_arithmeticScaleFoldCell :
    Fintype.card ArithmeticScaleFoldCell = 44 := by
  decide

/-- Cellular Fold coboundary: evaluate the weighted Fold incidence at the
cell's authenticated occurrence and select its junction coordinate. -/
def arithmeticScaleFoldCoboundary
    (cutoff : ℕ) (s : ℂ)
    (state : ArithmeticScaleFace → PhaseScalar) :
    ArithmeticScaleFoldCell → PhaseScalar :=
  fun cell =>
    authenticatedCrossRoleBoundaryAt cutoff s state cell.2 cell.1

/-- Lift one Fold variation to the finite authenticated face carrier. -/
def arithmeticScaleFaceState
    (variation : EulerCAPJunctionVariation) :
    ArithmeticScaleFace → PhaseScalar :=
  authenticatedCrossRoleVariation variation

/-- Its cellular coboundary is exactly the previously proved Fold tangent
defect at every authenticated cell. -/
theorem arithmeticScaleFoldCoboundary_faceState
    (cutoff : ℕ) (s : ℂ)
    (variation : EulerCAPJunctionVariation)
    (cell : ArithmeticScaleFoldCell) :
    arithmeticScaleFoldCoboundary cutoff s
        (arithmeticScaleFaceState variation) cell =
      foldTangentDefect cutoff s variation cell.1 := by
  exact congrFun
    (authenticatedCrossRoleBoundaryAt_variation
      cutoff s variation cell.2) cell.1

/-! ## The intrinsic graded hierarchy cocycle -/

/-- The hierarchy coefficient inserted into the Fold-compatible graded
variation.  It is defined for every spectral parameter. -/
def intrinsicGradedHierarchyVariation
    (cutoff : ℕ) (point : SpectralPoint) :
    EulerCAPJunctionVariation :=
  gradedFoldScaleVariation cutoff (spectralPointComplex point)
    (hierarchyScaleCoefficient point)

/-- The corresponding state on all 110 authenticated faces. -/
def intrinsicGradedHierarchyFaceState
    (cutoff : ℕ) (point : SpectralPoint) :
    ArithmeticScaleFace → PhaseScalar :=
  arithmeticScaleFaceState
    (intrinsicGradedHierarchyVariation cutoff point)

/-- The native graded hierarchy state is a genuine cocycle of the finite
cross-role Fold complex at every parameter.  No zero or center premise is
used. -/
theorem intrinsicGradedHierarchy_coboundary_zero
    (cutoff : ℕ) (point : SpectralPoint) :
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (intrinsicGradedHierarchyFaceState cutoff point) = 0 := by
  funext cell
  change
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (arithmeticScaleFaceState
          (gradedFoldScaleVariation cutoff (spectralPointComplex point)
            (hierarchyScaleCoefficient point))) cell = 0
  rw [arithmeticScaleFoldCoboundary_faceState]
  exact congrFun
    (gradedFoldScaleVariation_legal cutoff
      (spectralPointComplex point)
      (hierarchyScaleCoefficient point)) cell.1

/-- Occurrence-by-occurrence form of the same cocycle theorem. -/
theorem intrinsicGradedHierarchy_boundaryAt_zero
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    authenticatedCrossRoleBoundaryAt cutoff
        (spectralPointComplex point)
        (intrinsicGradedHierarchyFaceState cutoff point)
        occurrence = 0 := by
  funext junction
  exact congrFun
    (intrinsicGradedHierarchy_coboundary_zero cutoff point)
    (junction, occurrence)

/-! ## Green-sign audit of the proposed two-trace complex -/

/-- The source-facing Euler port always has nonpositive signed flux. -/
theorem canonicalEulerSourceFlux_nonpositive
    (cutoff : ℕ) (point : SpectralPoint) :
    signedGreenFlux (canonicalEulerSourcePort cutoff point) ≤ 0 := by
  rw [signedGreenFlux_canonicalEulerSourcePort]
  nlinarith [sq_nonneg
    ‖traceMode
      (junctionBoundarySource cutoff (spectralPointComplex point))‖]

/-- On the strict left half-plane the degree-two graded scale port has
strictly positive signed flux on every nonzero state. -/
theorem gradedScaleFlux_pos_of_strictLowerHalf
    (point : SpectralPoint)
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hpoint : point.1 < (1 / 2 : ℝ)) :
    0 < signedGreenFlux
      (gradedGreenPort (hierarchyMultiplier point) state) := by
  rw [signedGreenFlux_gradedGreenPort]
  have hmpos : 0 < hierarchyMultiplier point :=
    hierarchyMultiplier_pos point
  have hmle : hierarchyMultiplier point ≤ 1 :=
    (hierarchyMultiplier_le_one_iff point).2 hpoint.le
  have hmne : hierarchyMultiplier point ≠ 1 := by
    intro hone
    have hcenter : point.1 = (1 / 2 : ℝ) :=
      (NativeEulerMellinCrossCarrierFactorization.hierarchyMultiplier_eq_one_iff_centered
        point).mp hone
    linarith
  have hmlt : hierarchyMultiplier point < 1 :=
    lt_of_le_of_ne hmle hmne
  have hsqpos : 0 < hierarchyMultiplier point ^ 2 :=
    sq_pos_of_pos hmpos
  have hsq_lt : hierarchyMultiplier point ^ 2 < 1 := by
    nlinarith
  have hnorm : 0 < ‖state‖ := norm_pos_iff.mpr hstate
  have hnormsq : 0 < ‖state‖ ^ 2 := sq_pos_of_pos hnorm
  positivity

/-- Therefore the two independently constructed ports cannot be the sole
lossless boundary traces of an all-parameter common complex: their fluxes
have opposite strict signs on the left half-plane. -/
theorem not_gradedArithmeticCAPFluxMatch_of_strictLowerHalf
    (cutoff : ℕ) (point : SpectralPoint)
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hpoint : point.1 < (1 / 2 : ℝ)) :
    ¬ GradedArithmeticCAPFluxMatch cutoff point state := by
  intro hmatch
  have hscale :
      0 < signedGreenFlux
        (gradedGreenPort (hierarchyMultiplier point) state) :=
    gradedScaleFlux_pos_of_strictLowerHalf point hstate hpoint
  have hsource :
      signedGreenFlux (canonicalEulerSourcePort cutoff point) ≤ 0 :=
    canonicalEulerSourceFlux_nonpositive cutoff point
  unfold GradedArithmeticCAPFluxMatch at hmatch
  linarith

/-- A universal two-trace flux-match law is incompatible with the current
primitive ports as soon as it contains any nonzero lower-half-plane state. -/
theorem no_universalTwoTraceFluxMatch
    (cutoff : ℕ) (point : SpectralPoint)
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hpoint : point.1 < (1 / 2 : ℝ)) :
    ¬ (∀ point' : SpectralPoint,
      GradedArithmeticCAPFluxMatch cutoff point' state) := by
  intro huniversal
  exact not_gradedArithmeticCAPFluxMatch_of_strictLowerHalf
    cutoff point hstate hpoint (huniversal point)

/-! ## Corrected three-boundary target -/

/-- A candidate extra reservoir is valid only when it supplies exactly the
remaining signed flux.  This definition is diagnostic: a future
construction must derive `reservoirFlux` from primitive source/collar faces,
not choose it from this equation. -/
def ThreeBoundaryArithmeticScaleBalance
    (cutoff : ℕ) (point : SpectralPoint)
    (state : DegreeTwoHatParentHilbert)
    (reservoirFlux : ℝ) : Prop :=
  signedGreenFlux
      (gradedGreenPort (hierarchyMultiplier point) state) =
    signedGreenFlux (canonicalEulerSourcePort cutoff point) +
      reservoirFlux

/-- The required extra reservoir flux is uniquely determined.  This theorem
is only a specification and must not be used to manufacture the reservoir. -/
theorem threeBoundaryBalance_iff_reservoirFlux
    (cutoff : ℕ) (point : SpectralPoint)
    (state : DegreeTwoHatParentHilbert)
    (reservoirFlux : ℝ) :
    ThreeBoundaryArithmeticScaleBalance
        cutoff point state reservoirFlux ↔
      reservoirFlux =
        signedGreenFlux
            (gradedGreenPort (hierarchyMultiplier point) state) -
          signedGreenFlux (canonicalEulerSourcePort cutoff point) := by
  unfold ThreeBoundaryArithmeticScaleBalance
  constructor <;> intro h <;> linarith

/-! ## Hierarchy form of the corrected three-boundary law -/

/-- The signed flux left after subtracting the independently constructed
Euler source port from the independently constructed graded scale port. -/
def arithmeticScaleFluxMismatch
    (cutoff : ℕ) (point : SpectralPoint)
    (state : DegreeTwoHatParentHilbert) : ℝ :=
  signedGreenFlux
      (gradedGreenPort (hierarchyMultiplier point) state) -
    signedGreenFlux (canonicalEulerSourcePort cutoff point)

/-- On the strict left half-plane, every nonzero state forces a strictly
positive arithmetic--scale mismatch.  Hence any authentic third reservoir
must carry real oriented flux; it cannot be a zero or purely formal port. -/
theorem arithmeticScaleFluxMismatch_pos_of_strictLowerHalf
    (cutoff : ℕ) (point : SpectralPoint)
    {state : DegreeTwoHatParentHilbert}
    (hstate : state ≠ 0)
    (hpoint : point.1 < (1 / 2 : ℝ)) :
    0 < arithmeticScaleFluxMismatch cutoff point state := by
  unfold arithmeticScaleFluxMismatch
  have hscale :
      0 < signedGreenFlux
        (gradedGreenPort (hierarchyMultiplier point) state) :=
    gradedScaleFlux_pos_of_strictLowerHalf point hstate hpoint
  have hsource :
      signedGreenFlux (canonicalEulerSourcePort cutoff point) ≤ 0 :=
    canonicalEulerSourceFlux_nonpositive cutoff point
  linarith

/--
The exact hierarchy law that a future primitive reservoir must satisfy.
`reservoir n` is an oriented interface flux, not an arbitrary correction
term: the law says that the mismatch at level `n` is its cellular boundary.
-/
def HasThreeBoundaryHierarchyLaw
    (cutoff : ℕ) (point : SpectralPoint)
    (state : ℕ → DegreeTwoHatParentHilbert)
    (reservoir : ℕ → ℝ) : Prop :=
  ∀ n,
    arithmeticScaleFluxMismatch cutoff point (state n) =
      reservoir (n + 1) - reservoir n

/-- Under the genuine hierarchy law, a nonzero strict-left-half-plane state
forces the reservoir interface flux to increase across that cell. -/
theorem reservoir_strictly_increases_of_strictLowerHalf
    (cutoff : ℕ) (point : SpectralPoint)
    (state : ℕ → DegreeTwoHatParentHilbert)
    (reservoir : ℕ → ℝ)
    (hlaw : HasThreeBoundaryHierarchyLaw cutoff point state reservoir)
    (n : ℕ) (hstate : state n ≠ 0)
    (hpoint : point.1 < (1 / 2 : ℝ)) :
    reservoir n < reservoir (n + 1) := by
  have hmismatch :
      0 < arithmeticScaleFluxMismatch cutoff point (state n) :=
    arithmeticScaleFluxMismatch_pos_of_strictLowerHalf
      cutoff point hstate hpoint
  rw [hlaw n] at hmismatch
  linarith

/-- A genuine three-boundary hierarchy law telescopes exactly over every
finite inflation interval. -/
theorem finiteThreeBoundaryFlux_telescopes
    (cutoff length : ℕ) (point : SpectralPoint)
    (state : ℕ → DegreeTwoHatParentHilbert)
    (reservoir : ℕ → ℝ)
    (hlaw : HasThreeBoundaryHierarchyLaw cutoff point state reservoir) :
    Finset.sum (Finset.range length)
        (fun n => arithmeticScaleFluxMismatch cutoff point (state n)) =
      reservoir length - reservoir 0 := by
  calc
    Finset.sum (Finset.range length)
        (fun n => arithmeticScaleFluxMismatch cutoff point (state n)) =
        Finset.sum (Finset.range length)
          (fun n => reservoir (n + 1) - reservoir n) := by
            apply Finset.sum_congr rfl
            intro n hn
            exact hlaw n
    _ = reservoir length - reservoir 0 :=
      Finset.sum_range_sub reservoir length

/-- If the two exterior reservoir interfaces agree, all intermediate
reservoir faces cancel and the total arithmetic--scale mismatch is zero. -/
theorem finiteThreeBoundaryFlux_zero_of_closedReservoir
    (cutoff length : ℕ) (point : SpectralPoint)
    (state : ℕ → DegreeTwoHatParentHilbert)
    (reservoir : ℕ → ℝ)
    (hlaw : HasThreeBoundaryHierarchyLaw cutoff point state reservoir)
    (hclosed : reservoir length = reservoir 0) :
    Finset.sum (Finset.range length)
        (fun n => arithmeticScaleFluxMismatch cutoff point (state n)) = 0 := by
  rw [finiteThreeBoundaryFlux_telescopes cutoff length point state reservoir hlaw,
    hclosed, sub_self]

/-- Conversely, once the hierarchy law is fixed, vanishing of the total
mismatch is exactly closure of the reservoir endpoints. -/
theorem finiteThreeBoundaryFlux_zero_iff_closedReservoir
    (cutoff length : ℕ) (point : SpectralPoint)
    (state : ℕ → DegreeTwoHatParentHilbert)
    (reservoir : ℕ → ℝ)
    (hlaw : HasThreeBoundaryHierarchyLaw cutoff point state reservoir) :
    Finset.sum (Finset.range length)
        (fun n => arithmeticScaleFluxMismatch cutoff point (state n)) = 0 ↔
      reservoir length = reservoir 0 := by
  rw [finiteThreeBoundaryFlux_telescopes cutoff length point state reservoir hlaw]
  exact sub_eq_zero

end

end NativeEulerCAPArithmeticScaleIncidence
end AnalyticEEP
end HatHull
end EEPRH
