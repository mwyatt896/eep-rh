import EEPRH.AnalyticEEP.NativeEulerCAPThetaTailGluing

/-!
# The authenticated arithmetic theta-to-CAP router

This file replaces the ruled-out pointwise identification of a closed theta
annulus with the nonclosed primitive CAP reservoir by a relative scale
construction.

The construction has three layers.

1. Three authenticated seam kinds route the coarse, reflected-fine, and
   neutral theta channels into the prime, Archimedean, and pole source ports
   of the existing Fold tangent.
2. The Fold tangent supplies the forced collar and boundary coordinates and
   is a cocycle at every authenticated CAP occurrence.
3. A Mellin-weighted copy of the independently constructed Fold-by-scale
   prism side is added.  Its collar boundary is the difference of adjacent
   hierarchy potentials; its outer boundary remains explicit.

No zero, centeredness, passivity, norm inequality, or RH premise is used in
the router.  The only finite coefficients are the authenticated occurrence
labels, orientation signs of the three theta channels, the existing Fold
tangent, and the already-derived prism side.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPAuthenticatedThetaRouter

open scoped BigOperators QuadraticAlgebra
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPArithmeticScaleIncidence
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPFoldTangent
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPPrimitiveReservoirIncidence
open NativeEulerCAPThetaTailGluing
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The finite authenticated seam inventory -/

/-- The three primitive theta source roles. -/
inductive ThetaCAPSourceRole
  | coarse
  | reflectedFine
  | neutral
  deriving DecidableEq

instance : Fintype ThetaCAPSourceRole where
  elems := {.coarse, .reflectedFine, .neutral}
  complete role := by cases role <;> simp

/-- The only permitted theta-to-CAP seam kinds.  They connect arithmetic
source roles, not the derived collar or boundary roles. -/
inductive ThetaCAPPrimitiveSeamKind
  | coarsePrime
  | fineArchimedean
  | neutralPole
  deriving DecidableEq

instance : Fintype ThetaCAPPrimitiveSeamKind where
  elems := {.coarsePrime, .fineArchimedean, .neutralPole}
  complete kind := by cases kind <;> simp

/-- Every seam is authenticated by an actual published CAP occurrence. -/
structure AuthenticatedThetaCAPSeamEdge where
  kind : ThetaCAPPrimitiveSeamKind
  occurrence : CAPOccurrence
  deriving DecidableEq, Fintype

/-- The authenticated inventory has three source seams at each of the
twenty-two CAP occurrences. -/
theorem card_authenticatedThetaCAPSeamEdge :
    Fintype.card AuthenticatedThetaCAPSeamEdge = 66 := by
  decide

/-- Source role of an authenticated seam kind. -/
def seamSourceRole : ThetaCAPPrimitiveSeamKind → ThetaCAPSourceRole
  | .coarsePrime => .coarse
  | .fineArchimedean => .reflectedFine
  | .neutralPole => .neutral

/-- Target CAP role of an authenticated seam kind.  The values `0,1,2` are
prime, Archimedean, and pole. -/
def seamTargetRole : ThetaCAPPrimitiveSeamKind → CrossRoleScalePort
  | .coarsePrime => 0
  | .fineArchimedean => 1
  | .neutralPole => 2

/-- The signed value carried by one theta source role. -/
def thetaCAPSourceValue
    (annulus : ThetaCAPAnnulus) : ThetaCAPSourceRole → ℝ
  | .coarse => annulus.coarse
  | .reflectedFine => -annulus.reflectedFine
  | .neutral => -annulus.neutral

/-- The three authenticated seam values sum to the oriented theta boundary.
The finite source basis is displayed explicitly so the statement is stable
under compiled and interpreted evaluation of the custom finite enum. -/
theorem thetaCAPSourceValue_sum
    (annulus : ThetaCAPAnnulus) :
    thetaCAPSourceValue annulus .coarse +
        thetaCAPSourceValue annulus .reflectedFine +
        thetaCAPSourceValue annulus .neutral =
      annulus.netBoundary := by
  simp [thetaCAPSourceValue, ThetaCAPAnnulus.netBoundary]
  ring

/-- Phase-valued coefficient of one authenticated seam edge.  Occurrence is
retained as provenance even though the arithmetic source is occurrence
independent. -/
def authenticatedThetaCAPSeamCoefficient
    (annulus : ThetaCAPAnnulus)
    (edge : AuthenticatedThetaCAPSeamEdge) : PhaseScalar :=
  phaseRealScale (thetaCAPSourceValue annulus (seamSourceRole edge.kind))

/-! ## Fold-generated source routing -/

/-- Route the three signed theta channels into the three primitive Fold
source ports.  Collar and boundary coordinates are then forced by the
existing Fold chain rule. -/
def thetaCAPFoldVariation
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus) : EulerCAPJunctionVariation :=
  canonicalFoldTangent cutoff (spectralPointComplex point)
    (phaseRealScale annulus.coarse)
    (phaseRealScale (-annulus.reflectedFine))
    (phaseRealScale (-annulus.neutral))

/-- Occurrence-authenticated face state of the routed theta Fold tangent. -/
def thetaCAPFoldFaceState
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus) : ArithmeticScaleFace → PhaseScalar :=
  arithmeticScaleFaceState (thetaCAPFoldVariation cutoff point annulus)

/-- The three authenticated seams are exactly the primitive coordinates of
the Fold-generated state. -/
theorem thetaCAPFoldFaceState_primitive
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus)
    (edge : AuthenticatedThetaCAPSeamEdge) :
    thetaCAPFoldFaceState cutoff point annulus
        (seamTargetRole edge.kind, edge.occurrence) =
      authenticatedThetaCAPSeamCoefficient annulus edge := by
  rcases edge with ⟨kind, occurrence⟩
  cases kind <;>
    simp [thetaCAPFoldFaceState, thetaCAPFoldVariation,
      arithmeticScaleFaceState, authenticatedCrossRoleVariation,
      variationCoordinates, seamTargetRole,
      authenticatedThetaCAPSeamCoefficient, seamSourceRole,
      thetaCAPSourceValue]

/-- Fold routing is locally closed at every authenticated occurrence. -/
theorem thetaCAPFoldFaceState_coboundary_zero
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus) :
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (thetaCAPFoldFaceState cutoff point annulus) = 0 := by
  funext cell
  unfold thetaCAPFoldFaceState
  rw [arithmeticScaleFoldCoboundary_faceState]
  exact congrFun
    (canonicalFoldTangent_legal cutoff (spectralPointComplex point)
      (phaseRealScale annulus.coarse)
      (phaseRealScale (-annulus.reflectedFine))
      (phaseRealScale (-annulus.neutral))) cell.1

/-! ## The multiplicative arithmetic router -/

/-- The arithmetic router uses the theta channels as *relative variations*
of the three primitive Euler sources.  This is the finite product-rule
coupling absent from a raw role relabelling:

* coarse theta scales the prime source;
* reflected-fine theta scales the Archimedean source with reverse sign;
* neutral theta scales the pole source with reverse sign.

The nonlinear Fold then determines the collar and outer boundary. -/
def thetaCAPMultiplicativeFoldVariation
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus) : EulerCAPJunctionVariation :=
  canonicalFoldTangent cutoff (spectralPointComplex point)
    (phaseRealScale annulus.coarse *
      junctionPrimeSource cutoff (spectralPointComplex point))
    (-(phaseRealScale annulus.reflectedFine) *
      junctionArchimedeanSource cutoff (spectralPointComplex point))
    (-(phaseRealScale annulus.neutral) *
      junctionPoleSource cutoff (spectralPointComplex point))

/-- A closed theta annulus turns the derived collar into the neutral channel
times the canonical arithmetic collar. -/
theorem thetaCAPMultiplicativeFoldVariation_collar
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus)
    (hclosed : annulus.netBoundary = 0) :
    (thetaCAPMultiplicativeFoldVariation
        cutoff point annulus).collar =
        phaseRealScale annulus.neutral *
        junctionCollarSource cutoff (spectralPointComplex point) := by
  have hcoeff :
      phaseRealScale annulus.coarse -
          phaseRealScale annulus.reflectedFine =
        phaseRealScale annulus.neutral := by
    have hreal :
        annulus.coarse - annulus.reflectedFine = annulus.neutral := by
      unfold ThetaCAPAnnulus.netBoundary at hclosed
      linarith
    unfold phaseRealScale
    rw [← map_sub, hreal]
  unfold thetaCAPMultiplicativeFoldVariation
  rw [canonicalFoldTangent_collar]
  rw [← hcoeff]
  simp [junctionCollarSource]
  ring

/-- The same Poisson closure makes the derived outer Fold variation vanish:
the neutral pole variation cancels the collar variation exactly. -/
theorem thetaCAPMultiplicativeFoldVariation_boundary
    (cutoff : ℕ) (point : SpectralPoint)
    (annulus : ThetaCAPAnnulus)
    (hclosed : annulus.netBoundary = 0) :
    (thetaCAPMultiplicativeFoldVariation
        cutoff point annulus).boundary = 0 := by
  unfold thetaCAPMultiplicativeFoldVariation
  rw [canonicalFoldTangent_boundary]
  rw [show
    junctionPrimeSource cutoff (spectralPointComplex point) *
          (-(phaseRealScale annulus.reflectedFine) *
            junctionArchimedeanSource cutoff
              (spectralPointComplex point)) +
        junctionArchimedeanSource cutoff (spectralPointComplex point) *
          (phaseRealScale annulus.coarse *
            junctionPrimeSource cutoff (spectralPointComplex point)) =
      phaseRealScale annulus.neutral *
        junctionCollarSource cutoff (spectralPointComplex point) by
      simpa [thetaCAPMultiplicativeFoldVariation] using
        thetaCAPMultiplicativeFoldVariation_collar
          cutoff point annulus hclosed]
  ring

/-- The canonical Poisson annulus therefore produces a source-weighted Fold
tangent whose collar is geometric and whose outer boundary is already zero,
at every scale and before any Euler zero is selected. -/
theorem thetaCAPMultiplicativeFoldVariation_canonical
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    (thetaCAPMultiplicativeFoldVariation cutoff point
        (thetaCAPAnnulus level)).collar =
        phaseRealScale (thetaCAPAnnulus level).neutral *
          junctionCollarSource cutoff (spectralPointComplex point) ∧
      (thetaCAPMultiplicativeFoldVariation cutoff point
        (thetaCAPAnnulus level)).boundary = 0 := by
  exact ⟨
    thetaCAPMultiplicativeFoldVariation_collar cutoff point
      (thetaCAPAnnulus level) (thetaCAPAnnulus_netBoundary_zero level),
    thetaCAPMultiplicativeFoldVariation_boundary cutoff point
      (thetaCAPAnnulus level) (thetaCAPAnnulus_netBoundary_zero level)⟩

/-! ## Linear operations on the authenticated face carrier -/

/-- Real scaling of a phase-valued authenticated face current. -/
def scaleArithmeticScaleState
    (weight : ℝ)
    (state : ArithmeticScaleFace → PhaseScalar) :
    ArithmeticScaleFace → PhaseScalar :=
  fun face => phaseRealScale weight * state face

/-- The Fold coboundary is additive. -/
theorem arithmeticScaleFoldCoboundary_add
    (cutoff : ℕ) (s : ℂ)
    (left right : ArithmeticScaleFace → PhaseScalar) :
    arithmeticScaleFoldCoboundary cutoff s
        (fun face => left face + right face) =
      fun cell =>
        arithmeticScaleFoldCoboundary cutoff s left cell +
          arithmeticScaleFoldCoboundary cutoff s right cell := by
  funext cell
  unfold arithmeticScaleFoldCoboundary authenticatedCrossRoleBoundaryAt
  exact congrArg (fun defects => defects cell.1)
    (map_add (crossRoleScaleBoundaryLinear cutoff s)
      (fun role => left (role, cell.2))
      (fun role => right (role, cell.2)))

/-- The Fold coboundary commutes with real scaling. -/
theorem arithmeticScaleFoldCoboundary_scale
    (cutoff : ℕ) (s : ℂ) (weight : ℝ)
    (state : ArithmeticScaleFace → PhaseScalar) :
    arithmeticScaleFoldCoboundary cutoff s
        (scaleArithmeticScaleState weight state) =
      fun cell =>
        phaseRealScale weight *
          arithmeticScaleFoldCoboundary cutoff s state cell := by
  funext cell
  unfold arithmeticScaleFoldCoboundary authenticatedCrossRoleBoundaryAt
    scaleArithmeticScaleState
  exact congrArg (fun defects => defects cell.1)
    (map_smul (crossRoleScaleBoundaryLinear cutoff s)
      (phaseRealScale weight)
      (fun role => state (role, cell.2)))

/-! ## The relative authenticated router -/

/-- Mellin-weighted primitive prism side at one bilateral hierarchy level. -/
def weightedPrimitiveReservoirSideCurrent
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    ArithmeticScaleFace → PhaseScalar :=
  scaleArithmeticScaleState (mellinHierarchyMagnitude point level)
    (primitiveReservoirSideCurrent cutoff point)

/-- Mellin-weighted primitive boundary trace. -/
def weightedPrimitiveReservoirBoundaryTrace
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    CrossRoleScaleJunction → PhaseScalar :=
  fun junction =>
    phaseRealScale (mellinHierarchyMagnitude point level) *
      primitiveReservoirBoundaryTrace cutoff point junction

/-- Boundary of the weighted prism side at every occurrence. -/
theorem weightedPrimitiveReservoirSide_boundaryAt
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
    (occurrence : CAPOccurrence) :
    authenticatedCrossRoleBoundaryAt cutoff
        (spectralPointComplex point)
        (weightedPrimitiveReservoirSideCurrent cutoff point level)
        occurrence =
      weightedPrimitiveReservoirBoundaryTrace cutoff point level := by
  funext junction
  have hscale := arithmeticScaleFoldCoboundary_scale cutoff
    (spectralPointComplex point)
    (mellinHierarchyMagnitude point level)
    (primitiveReservoirSideCurrent cutoff point)
  have hcell := congrFun hscale (junction, occurrence)
  change
    authenticatedCrossRoleBoundaryAt cutoff
        (spectralPointComplex point)
        (weightedPrimitiveReservoirSideCurrent cutoff point level)
        occurrence junction = _ at hcell
  rw [hcell]
  have hprimitive := congrFun
    (primitiveReservoirSide_boundaryAt cutoff point occurrence) junction
  change
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (primitiveReservoirSideCurrent cutoff point)
        (junction, occurrence) = _ at hprimitive
  rw [hprimitive]
  rfl

/-- Concrete relative router: the closed Fold-generated theta tangent plus
the Mellin-weighted vertical side of the authenticated Fold-by-scale prism. -/
def authenticatedThetaCAPRouter
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    ArithmeticScaleFace → PhaseScalar :=
  fun face =>
    thetaCAPFoldFaceState cutoff point
        ((thetaCAPAnnulus level).scale
          (mellinHierarchyMagnitude point level)) face +
      weightedPrimitiveReservoirSideCurrent cutoff point level face

/-- The relative router boundary is exactly the weighted primitive trace.
The theta tangent contributes no boundary. -/
theorem authenticatedThetaCAPRouter_boundaryAt
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
    (occurrence : CAPOccurrence) :
    authenticatedCrossRoleBoundaryAt cutoff
        (spectralPointComplex point)
        (authenticatedThetaCAPRouter cutoff point level)
        occurrence =
      weightedPrimitiveReservoirBoundaryTrace cutoff point level := by
  funext junction
  have hadd := arithmeticScaleFoldCoboundary_add cutoff
    (spectralPointComplex point)
    (thetaCAPFoldFaceState cutoff point
      ((thetaCAPAnnulus level).scale
        (mellinHierarchyMagnitude point level)))
    (weightedPrimitiveReservoirSideCurrent cutoff point level)
  have hcell := congrFun hadd (junction, occurrence)
  change
    authenticatedCrossRoleBoundaryAt cutoff
        (spectralPointComplex point)
        (authenticatedThetaCAPRouter cutoff point level)
        occurrence junction = _ at hcell
  rw [hcell]
  have htheta := congrFun
    (thetaCAPFoldFaceState_coboundary_zero cutoff point
      ((thetaCAPAnnulus level).scale
        (mellinHierarchyMagnitude point level)))
    (junction, occurrence)
  change
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (thetaCAPFoldFaceState cutoff point
          ((thetaCAPAnnulus level).scale
            (mellinHierarchyMagnitude point level)))
        (junction, occurrence) = 0
      at htheta
  have hweighted := congrFun
    (weightedPrimitiveReservoirSide_boundaryAt
      cutoff point level occurrence) junction
  change
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (weightedPrimitiveReservoirSideCurrent cutoff point level)
        (junction, occurrence) = _ at hweighted
  rw [htheta, zero_add, hweighted]

/-! ## Internal collar potential and exterior Euler boundary -/

/-- Potential carried by the internal collar interface at one level. -/
def thetaCAPCollarPotential
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) : PhaseScalar :=
  phaseRealScale (mellinHierarchyMagnitude point level) *
    junctionCollarSource cutoff (spectralPointComplex point)

/-- The genuinely exterior Euler boundary contribution at one level. -/
def thetaCAPExteriorEulerBoundary
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) : PhaseScalar :=
  phaseRealScale (mellinHierarchyMagnitude point level) *
    hierarchyScaleCoefficient point *
      junctionBoundarySource cutoff (spectralPointComplex point)

/-- The collar component of the router boundary is the oriented difference
of adjacent internal collar potentials. -/
theorem weightedTrace_collar_eq_potential_sub_succ
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    weightedPrimitiveReservoirBoundaryTrace cutoff point level 0 =
      thetaCAPCollarPotential cutoff point level -
        thetaCAPCollarPotential cutoff point (level + 1) := by
  unfold thetaCAPCollarPotential
  rw [mellinHierarchyMagnitude_succ]
  unfold weightedPrimitiveReservoirBoundaryTrace
    primitiveReservoirBoundaryTrace hierarchyScaleCoefficient
  have hscale :
      phaseRealScale (mellinHierarchyMagnitude point level) *
          phaseRealScale (1 - hierarchyMultiplier point) =
        phaseRealScale (mellinHierarchyMagnitude point level) -
          phaseRealScale
            (hierarchyMultiplier point *
              mellinHierarchyMagnitude point level) := by
    unfold phaseRealScale
    rw [← map_mul, ← map_sub]
    congr 1
    ring
  change
    phaseRealScale (mellinHierarchyMagnitude point level) *
          (phaseRealScale (1 - hierarchyMultiplier point) *
            junctionCollarSource cutoff (spectralPointComplex point)) =
      phaseRealScale (mellinHierarchyMagnitude point level) *
          junctionCollarSource cutoff (spectralPointComplex point) -
        phaseRealScale
            (hierarchyMultiplier point *
              mellinHierarchyMagnitude point level) *
          junctionCollarSource cutoff (spectralPointComplex point)
  rw [← mul_assoc, hscale, sub_mul]

/-- The second router-boundary coordinate is exactly the retained exterior
Euler seam. -/
theorem weightedTrace_boundary_eq_exterior
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    weightedPrimitiveReservoirBoundaryTrace cutoff point level 1 =
      thetaCAPExteriorEulerBoundary cutoff point level := by
  simp [weightedPrimitiveReservoirBoundaryTrace,
    primitiveReservoirBoundaryTrace, thetaCAPExteriorEulerBoundary]
  ring

/-- A closed finite Euler boundary kills only the exterior seam.  It does not
kill the internal collar potential or the primitive detail current. -/
theorem thetaCAPExteriorEulerBoundary_eq_zero_of_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint} (level : ℤ)
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    thetaCAPExteriorEulerBoundary cutoff point level = 0 := by
  simp [thetaCAPExteriorEulerBoundary, hboundary]

/-! ## Finite internal-collar telescoping -/

/-- Oriented internal collar seam over a natural hierarchy interval. -/
def thetaCAPInternalCollarSeam
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) : PhaseScalar :=
  thetaCAPCollarPotential cutoff point (depth : ℤ) -
    thetaCAPCollarPotential cutoff point ((depth + 1 : ℕ) : ℤ)

/-- All internal collar interfaces cancel over a finite hierarchy interval. -/
theorem finiteThetaCAPInternalCollarSeam_telescopes
    (cutoff length : ℕ) (point : SpectralPoint) :
    ∑ depth ∈ Finset.range length,
        thetaCAPInternalCollarSeam cutoff point depth =
      thetaCAPCollarPotential cutoff point 0 -
        thetaCAPCollarPotential cutoff point (length : ℤ) := by
  unfold thetaCAPInternalCollarSeam
  simpa using Finset.sum_range_sub'
    (f := fun depth : ℕ =>
      thetaCAPCollarPotential cutoff point (depth : ℤ)) length

/-! ## From the incidence side to the finite Green scale defect -/

/-- Endpoint sum paired with the primitive collar difference.  This is the
finite Green factor `x+y` accompanying the incidence difference `x-y`. -/
def thetaCAPCollarGreenGain (point : SpectralPoint) : PhaseScalar :=
  phaseRealScale (1 + hierarchyMultiplier point)

/-- The endpoint sum converts the primitive first-order collar side into the
exact degree-two finite scale difference. -/
theorem thetaCAPCollarGreenGain_mul_scaleCoefficient
    (point : SpectralPoint) :
    thetaCAPCollarGreenGain point * hierarchyScaleCoefficient point =
      phaseRealScale (1 - hierarchyMultiplier point ^ 2) := by
  simp [thetaCAPCollarGreenGain, hierarchyScaleCoefficient,
    phaseRealScale]
  ring

/-- Occurrence-level coefficient form: Green-pairing the authenticated
primitive collar side with the two endpoints gives the exact degree-two
scale defect on the canonical arithmetic collar. -/
theorem thetaCAPCollarGreenGain_mul_primitiveCollar
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    thetaCAPCollarGreenGain point *
        primitiveReservoirSideCurrent cutoff point (3, occurrence) =
      phaseRealScale (1 - hierarchyMultiplier point ^ 2) *
        junctionCollarSource cutoff (spectralPointComplex point) := by
  rw [primitiveReservoirSideCurrent_collar]
  rw [← mul_assoc,
    thetaCAPCollarGreenGain_mul_scaleCoefficient]

/-- The corresponding degree-three endpoint polynomial.  The factor `1/2`
compensates for the two extra boundary copies in the primitive prism side. -/
def thetaCAPBoundaryGreenGain (point : SpectralPoint) : PhaseScalar :=
  phaseRealScale
    ((1 + hierarchyMultiplier point + hierarchyMultiplier point ^ 2) / 2)

/-- The primitive boundary side, paired with its endpoint polynomial, gives
the exact degree-three finite scale defect. -/
theorem thetaCAPBoundaryGreenGain_mul_primitiveBoundary
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    thetaCAPBoundaryGreenGain point *
        primitiveReservoirSideCurrent cutoff point (4, occurrence) =
      phaseRealScale (1 - hierarchyMultiplier point ^ 3) *
        junctionBoundarySource cutoff (spectralPointComplex point) := by
  rw [primitiveReservoirSideCurrent_boundary]
  have hscale :
      thetaCAPBoundaryGreenGain point *
          (hierarchyScaleCoefficient point +
            hierarchyScaleCoefficient point) =
        phaseRealScale (1 - hierarchyMultiplier point ^ 3) := by
    unfold thetaCAPBoundaryGreenGain hierarchyScaleCoefficient phaseRealScale
    rw [← map_add, ← map_mul]
    congr 1
    ring
  rw [← mul_assoc, hscale]

/-! ## Exact finite Green coefficient comparison -/

/-- The occurrence Green flux is the endpoint pairing of the exact
incidence-derived degree-two scale defect.  Unlike the former proposition
wrapper, this equality has independently defined expressions on its two
sides: the left is the scalar coefficient extracted from the authenticated
collar side, while the right is the signed flux of the fixed positive
occurrence port. -/
theorem thetaCAPCollarCoefficient_eq_gradedGreenFlux
    (point : SpectralPoint)
    (state : NativeEulerCAPGradedScaleConnection.DegreeTwoHatParentHilbert) :
    2 * hierarchyMultiplier point ^ 2 *
        ((1 - hierarchyMultiplier point ^ 2) * ‖state‖ ^ 2) =
      NativeEulerCAPAugmentedSignedGreen.signedGreenFlux
        (NativeEulerCAPGradedGreenColligation.gradedGreenPort
          (hierarchyMultiplier point) state) := by
  rw [NativeEulerCAPGradedGreenColligation.signedGreenFlux_gradedGreenPort]
  ring

/-- The one-cell positive Green identity available to the router.  The
incidence coefficient theorem above explains the factor `(1-m^2)` in its
detail port; the Hilbert identity itself is the independently proved
authenticated degree-two Green law.  A later comparison theorem must still
identify the particular routed arithmetic current with this Hilbert state. -/
theorem authenticatedThetaCAPRouter_oneCellGreen
    (point : SpectralPoint)
    (state : NativeEulerCAPGradedScaleConnection.DegreeTwoHatParentHilbert) :
    ‖state‖ ^ 2 -
        ‖NativeEulerCAPGradedGreenColligation.gradedGreenVisible
          (hierarchyMultiplier point) state‖ ^ 2 =
      ‖NativeEulerCAPGradedGreenColligation.gradedGreenDetail
          (hierarchyMultiplier point) state‖ ^ 2 +
        NativeEulerCAPAugmentedSignedGreen.signedGreenFlux
          (NativeEulerCAPGradedGreenColligation.gradedGreenPort
            (hierarchyMultiplier point) state) := by
  exact NativeEulerCAPGradedGreenColligation.gradedGreen_oneCellIdentity
    (hierarchyMultiplier point) state

end

end NativeEulerCAPAuthenticatedThetaRouter
end AnalyticEEP
end HatHull
end EEPRH
