import EEPRH.AnalyticEEP.NativeEulerCAPArithmeticScaleIncidence
import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedBalancedBoundary

/-!
# Primitive reservoir incidence from the Fold-by-scale prism

This file constructs the first missing object in the three-boundary CAP
program without defining it from an energy deficit.

The two horizontal traces of the prism are the uniform hierarchy motion and
the Fold-compatible graded motion.  The vertical side current is their
literal difference on the existing five-role, twenty-two-occurrence carrier.
Linearity of the authenticated Fold coboundary gives the cellular product
identity.  Its boundary is forced to be the two unmatched source/collar
traces of uniform motion.

No norm inequality, Xi zero, critical-line statement, RH premise, square
root, or cumulative mismatch is used.  The final section states the exact
remaining Green test: whether the fixed positive occurrence metric sends
this independently constructed side current to the previously derived
arithmetic--scale flux mismatch.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPPrimitiveReservoirIncidence

open NativeEulerCAPArithmeticScaleIncidence
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAuthenticatedBalancedBoundary
open NativeEulerCAPGradedScaleConnection
open NativeCriticalStripDependency
open NativeEulerCAPAuthenticatedOccurrenceHilbert
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPFoldTangent
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane
open MetaTile

noncomputable section

/-! ## The oriented Fold-by-scale prism -/

/-- The two horizontal ends of one hierarchy interval. -/
inductive HierarchyEndpoint
  | lower
  | upper
  deriving DecidableEq

/-- One authenticated product prism: a Fold cell, an occurrence, and one
hierarchy interval. -/
structure AuthenticatedFoldScalePrism where
  junction : CrossRoleScaleJunction
  occurrence : CAPOccurrence
  depth : ℕ

/-- A vertical side face of the product prism.  Every side retains its Fold,
role, occurrence, and hierarchy labels. -/
structure AuthenticatedReservoirSideFace where
  junction : CrossRoleScaleJunction
  role : CrossRoleScalePort
  occurrence : CAPOccurrence
  depth : ℕ

/-- The primitive finite prism inventory has one side face for each of the
two Folds, five roles, and twenty-two authenticated occurrences. -/
theorem card_reservoirSideFaceAtDepth :
    Fintype.card
      (CrossRoleScaleJunction × CrossRoleScalePort × CAPOccurrence) =
        220 := by
  set_option maxRecDepth 100000 in
    decide

/-- Uniform hierarchy motion lifted to all authenticated faces. -/
def uniformHierarchyFaceState
    (cutoff : ℕ) (point : SpectralPoint) :
    ArithmeticScaleFace → PhaseScalar :=
  arithmeticScaleFaceState
    (uniformHierarchyFoldVariation cutoff point)

/-- The vertical prism side current.  It is constructed before any Green
pairing: graded motion minus uniform motion on the same authenticated face. -/
def primitiveReservoirSideCurrent
    (cutoff : ℕ) (point : SpectralPoint) :
    ArithmeticScaleFace → PhaseScalar :=
  fun face =>
    intrinsicGradedHierarchyFaceState cutoff point face -
      uniformHierarchyFaceState cutoff point face

/-- Fold coboundary commutes with the interval difference.  This is the
finite cellular product rule `d δ = δ d` for the prism. -/
theorem arithmeticScaleFoldCoboundary_sub
    (cutoff : ℕ) (s : ℂ)
    (upper lower : ArithmeticScaleFace → PhaseScalar) :
    arithmeticScaleFoldCoboundary cutoff s
        (fun face => upper face - lower face) =
      fun cell =>
        arithmeticScaleFoldCoboundary cutoff s upper cell -
          arithmeticScaleFoldCoboundary cutoff s lower cell := by
  funext cell
  unfold arithmeticScaleFoldCoboundary
    authenticatedCrossRoleBoundaryAt
  exact congrArg (fun defects => defects cell.1)
    (map_sub (crossRoleScaleBoundaryLinear cutoff s)
      (fun role => upper (role, cell.2))
      (fun role => lower (role, cell.2)))

/-- The uniform horizontal trace has exactly the previously authenticated
collar and boundary defects at every occurrence. -/
theorem uniformHierarchyFaceState_coboundary
    (cutoff : ℕ) (point : SpectralPoint)
    (cell : ArithmeticScaleFoldCell) :
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (uniformHierarchyFaceState cutoff point) cell =
      foldTangentDefect cutoff (spectralPointComplex point)
        (uniformHierarchyFoldVariation cutoff point) cell.1 := by
  exact arithmeticScaleFoldCoboundary_faceState
    cutoff (spectralPointComplex point)
    (uniformHierarchyFoldVariation cutoff point) cell

/-- Product-boundary decomposition of the Fold-by-scale prism.  Since the
graded horizontal trace is a cocycle, the vertical side boundary is the
negative of the uniform horizontal boundary. -/
theorem foldScalePrism_boundary_decomposition
    (cutoff : ℕ) (point : SpectralPoint)
    (cell : ArithmeticScaleFoldCell) :
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (primitiveReservoirSideCurrent cutoff point) cell =
      -foldTangentDefect cutoff (spectralPointComplex point)
        (uniformHierarchyFoldVariation cutoff point) cell.1 := by
  change
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (fun face =>
          intrinsicGradedHierarchyFaceState cutoff point face -
            uniformHierarchyFaceState cutoff point face) cell = _
  rw [arithmeticScaleFoldCoboundary_sub]
  change
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
          (intrinsicGradedHierarchyFaceState cutoff point) cell -
        arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
          (uniformHierarchyFaceState cutoff point) cell = _
  rw [congrFun (intrinsicGradedHierarchy_coboundary_zero cutoff point) cell]
  rw [uniformHierarchyFaceState_coboundary]
  simp

/-! ## The forced source/collar reservoir trace -/

/-- The boundary trace independently produced by the primitive side current.
Its first component is the collar trace and its second is the outer boundary
trace. -/
def primitiveReservoirBoundaryTrace
    (cutoff : ℕ) (point : SpectralPoint) :
    CrossRoleScaleJunction → PhaseScalar :=
  ![
    hierarchyScaleCoefficient point *
      junctionCollarSource cutoff (spectralPointComplex point),
    hierarchyScaleCoefficient point *
      junctionBoundarySource cutoff (spectralPointComplex point)
  ]

/-- Exact occurrence-by-occurrence boundary formula for the primitive
reservoir side.  This is the authenticated source/collar incidence row that
was absent from the old role-separated table. -/
theorem primitiveReservoirSide_boundaryAt
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    authenticatedCrossRoleBoundaryAt cutoff
        (spectralPointComplex point)
        (primitiveReservoirSideCurrent cutoff point)
        occurrence =
      primitiveReservoirBoundaryTrace cutoff point := by
  funext junction
  have h := foldScalePrism_boundary_decomposition cutoff point
    (junction, occurrence)
  change
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (primitiveReservoirSideCurrent cutoff point)
        (junction, occurrence) = _
  rw [h]
  fin_cases junction
  · change
      -foldTangentDefect cutoff (spectralPointComplex point)
          (uniformHierarchyFoldVariation cutoff point) 0 = _
    rw [uniformHierarchyFoldVariation,
      uniformFoldScaleVariation_collar_defect]
    simp [primitiveReservoirBoundaryTrace]
  · change
      -foldTangentDefect cutoff (spectralPointComplex point)
          (uniformHierarchyFoldVariation cutoff point) 1 = _
    rw [uniformHierarchyFoldVariation,
      uniformFoldScaleVariation_boundary_defect]
    simp [primitiveReservoirBoundaryTrace]

/-- Global cellular form: all forty-four Fold cells read the same forced
two-component trace at their own authenticated occurrence. -/
theorem primitiveReservoir_coboundary_eq_trace
    (cutoff : ℕ) (point : SpectralPoint) :
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (primitiveReservoirSideCurrent cutoff point) =
      fun cell => primitiveReservoirBoundaryTrace cutoff point cell.1 := by
  funext cell
  exact congrFun
    (primitiveReservoirSide_boundaryAt cutoff point cell.2) cell.1

/-- The primitive side has no independent prime component. -/
@[simp]
theorem primitiveReservoirSideCurrent_prime
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    primitiveReservoirSideCurrent cutoff point (0, occurrence) = 0 := by
  simp [primitiveReservoirSideCurrent,
    intrinsicGradedHierarchyFaceState, intrinsicGradedHierarchyVariation,
    uniformHierarchyFaceState, arithmeticScaleFaceState,
    authenticatedCrossRoleVariation, variationCoordinates,
    uniformHierarchyFoldVariation, uniformFoldScaleVariation,
    gradedFoldScaleVariation]

/-- The primitive side has no independent Archimedean component. -/
@[simp]
theorem primitiveReservoirSideCurrent_archimedean
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    primitiveReservoirSideCurrent cutoff point (1, occurrence) = 0 := by
  simp [primitiveReservoirSideCurrent,
    intrinsicGradedHierarchyFaceState, intrinsicGradedHierarchyVariation,
    uniformHierarchyFaceState, arithmeticScaleFaceState,
    authenticatedCrossRoleVariation, variationCoordinates,
    uniformHierarchyFoldVariation, uniformFoldScaleVariation,
    gradedFoldScaleVariation]

/-- The primitive side has no independent pole component. -/
@[simp]
theorem primitiveReservoirSideCurrent_pole
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    primitiveReservoirSideCurrent cutoff point (2, occurrence) = 0 := by
  simp [primitiveReservoirSideCurrent,
    intrinsicGradedHierarchyFaceState, intrinsicGradedHierarchyVariation,
    uniformHierarchyFaceState, arithmeticScaleFaceState,
    authenticatedCrossRoleVariation, variationCoordinates,
    uniformHierarchyFoldVariation, uniformFoldScaleVariation,
    gradedFoldScaleVariation]

/-- The first genuine vertical side is exactly the unmatched collar copy. -/
@[simp]
theorem primitiveReservoirSideCurrent_collar
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    primitiveReservoirSideCurrent cutoff point (3, occurrence) =
      hierarchyScaleCoefficient point *
        junctionCollarSource cutoff (spectralPointComplex point) := by
  simp [primitiveReservoirSideCurrent,
    intrinsicGradedHierarchyFaceState, intrinsicGradedHierarchyVariation,
    uniformHierarchyFaceState, arithmeticScaleFaceState,
    authenticatedCrossRoleVariation, variationCoordinates,
    uniformHierarchyFoldVariation, uniformFoldScaleVariation,
    gradedFoldScaleVariation, junctionCollarSource]
  ring

/-- The second genuine vertical side contains the two extra boundary copies
forced by the degree-three Fold. -/
@[simp]
theorem primitiveReservoirSideCurrent_boundary
    (cutoff : ℕ) (point : SpectralPoint)
    (occurrence : CAPOccurrence) :
    primitiveReservoirSideCurrent cutoff point (4, occurrence) =
      (hierarchyScaleCoefficient point +
          hierarchyScaleCoefficient point) *
        junctionBoundarySource cutoff (spectralPointComplex point) := by
  simp [primitiveReservoirSideCurrent,
    intrinsicGradedHierarchyFaceState, intrinsicGradedHierarchyVariation,
    uniformHierarchyFaceState, arithmeticScaleFaceState,
    authenticatedCrossRoleVariation, variationCoordinates,
    uniformHierarchyFoldVariation, uniformFoldScaleVariation,
    gradedFoldScaleVariation, junctionBoundarySource,
    junctionCollarSource]
  ring

/-- At a closed Euler outer boundary, the primitive trace has only the
collar component. -/
theorem primitiveReservoirBoundaryTrace_of_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint}
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    primitiveReservoirBoundaryTrace cutoff point =
      ![
        hierarchyScaleCoefficient point *
          junctionCollarSource cutoff (spectralPointComplex point),
        0
      ] := by
  funext junction
  fin_cases junction <;>
    simp [primitiveReservoirBoundaryTrace, hboundary]

/-- For a closed state with nonzero collar, the primitive side boundary
closes exactly on the center line. -/
theorem primitiveReservoirBoundaryTrace_eq_zero_iff_centered
    {cutoff : ℕ} {point : SpectralPoint}
    (hboundary : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0) :
    primitiveReservoirBoundaryTrace cutoff point = 0 ↔
      point.1 = (1 / 2 : ℝ) := by
  constructor
  · intro htrace
    have hfirst := congrFun htrace 0
    simp [primitiveReservoirBoundaryTrace] at hfirst
    have hscale : hierarchyScaleCoefficient point = 0 :=
      hfirst.resolve_right hcollar
    exact (hierarchyScaleCoefficient_eq_zero_iff_centered point).mp hscale
  · intro hcenter
    have hscale : hierarchyScaleCoefficient point = 0 :=
      (hierarchyScaleCoefficient_eq_zero_iff_centered point).mpr hcenter
    funext junction
    fin_cases junction <;>
      simp [primitiveReservoirBoundaryTrace, hscale, hboundary]

/-! ## Oriented interface pairing and finite telescoping -/

/-- Oriented contribution of a hierarchy interface to one product prism. -/
def reservoirEndpointContribution
    (reservoir : ℕ → ℝ) (depth : ℕ) :
    HierarchyEndpoint → ℝ
  | .lower => -reservoir depth
  | .upper => reservoir (depth + 1)

/-- The upper side of one prism and the lower side of the next prism are the
same authenticated interface with opposite orientations. -/
theorem internalReservoirFaces_pair
    (reservoir : ℕ → ℝ) (depth : ℕ) :
    reservoirEndpointContribution reservoir depth .upper +
        reservoirEndpointContribution reservoir (depth + 1) .lower = 0 := by
  simp [reservoirEndpointContribution]

/-- Summing all oriented prism endpoints leaves only the two exterior
interfaces. -/
theorem finiteReservoirEndpoints_telescope
    (reservoir : ℕ → ℝ) (length : ℕ) :
    ∑ depth ∈ Finset.range length,
        (reservoirEndpointContribution reservoir depth .lower +
          reservoirEndpointContribution reservoir depth .upper) =
      reservoir length - reservoir 0 := by
  simp only [reservoirEndpointContribution]
  calc
    _ = ∑ depth ∈ Finset.range length,
          (reservoir (depth + 1) - reservoir depth) := by
            apply Finset.sum_congr rfl
            intro depth _
            ring
    _ = reservoir length - reservoir 0 :=
      Finset.sum_range_sub reservoir length

/-! ## Fixed positive occurrence realization -/

/-- The role value of the vertical prism side before occurrence replication. -/
def primitiveReservoirRoleValue
    (cutoff : ℕ) (point : SpectralPoint)
    (role : CrossRoleScalePort) : PhaseScalar :=
  variationCoordinates (intrinsicGradedHierarchyVariation cutoff point) role -
    variationCoordinates (uniformHierarchyFoldVariation cutoff point) role

@[simp]
theorem primitiveReservoirRoleValue_collar
    (cutoff : ℕ) (point : SpectralPoint) :
    primitiveReservoirRoleValue cutoff point 3 =
      hierarchyScaleCoefficient point *
        junctionCollarSource cutoff (spectralPointComplex point) := by
  simp [primitiveReservoirRoleValue, intrinsicGradedHierarchyVariation,
    uniformHierarchyFoldVariation, uniformFoldScaleVariation,
    gradedFoldScaleVariation, variationCoordinates, junctionCollarSource]
  ring

@[simp]
theorem primitiveReservoirRoleValue_boundary
    (cutoff : ℕ) (point : SpectralPoint) :
    primitiveReservoirRoleValue cutoff point 4 =
      (hierarchyScaleCoefficient point +
          hierarchyScaleCoefficient point) *
        junctionBoundarySource cutoff (spectralPointComplex point) := by
  simp [primitiveReservoirRoleValue, intrinsicGradedHierarchyVariation,
    uniformHierarchyFoldVariation, uniformFoldScaleVariation,
    gradedFoldScaleVariation, variationCoordinates, junctionBoundarySource,
    junctionCollarSource]
  ring

/-- The face current is constant only in the *occurrence label*: its role
value is the independently constructed prism-side coefficient. -/
theorem primitiveReservoirSideCurrent_eq_roleValue
    (cutoff : ℕ) (point : SpectralPoint)
    (face : ArithmeticScaleFace) :
    primitiveReservoirSideCurrent cutoff point face =
      primitiveReservoirRoleValue cutoff point face.1 := by
  rfl

/-- Serialize the five primitive side roles on the authenticated positive
parent Hilbert carrier.  No spectral inequality enters this map. -/
def primitiveReservoirParentHilbert
    (cutoff : ℕ) (point : SpectralPoint) :
    AuthenticatedEulerParentHilbert :=
  WithLp.toLp 2 fun index =>
    xiPhasePositiveEmbedding
      (phaseCAPCoefficient
        (primitiveReservoirRoleValue cutoff point index.1))

/-- Replicate that parent current through all genuine child occurrences with
the canonical reciprocal-child-count weights. -/
def primitiveReservoirOccurrenceHilbert
    (cutoff : ℕ) (point : SpectralPoint) :
    AuthenticatedEulerOccurrenceHilbert :=
  authenticatedOccurrenceW
    (primitiveReservoirParentHilbert cutoff point)

/-- The primitive reservoir occurrence serialization is exactly lossless. -/
theorem norm_primitiveReservoirOccurrenceHilbert
    (cutoff : ℕ) (point : SpectralPoint) :
    ‖primitiveReservoirOccurrenceHilbert cutoff point‖ =
      ‖primitiveReservoirParentHilbert cutoff point‖ := by
  exact authenticatedOccurrenceW.norm_map _

/-- Coarsening recovers the independently constructed primitive side current
exactly. -/
@[simp]
theorem coarsen_primitiveReservoirOccurrenceHilbert
    (cutoff : ℕ) (point : SpectralPoint) :
    authenticatedOccurrenceP
        (primitiveReservoirOccurrenceHilbert cutoff point) =
      primitiveReservoirParentHilbert cutoff point := by
  exact authenticatedOccurrenceP_W _

/-- The fixed positive reservoir energy.  It is defined before and without
the arithmetic--scale flux mismatch. -/
def primitiveReservoirPositiveEnergy
    (cutoff : ℕ) (point : SpectralPoint) : ℝ :=
  ‖primitiveReservoirOccurrenceHilbert cutoff point‖ ^ 2

/-- Positivity is inherited from the authenticated occurrence Hilbert
metric, not from a desired Green inequality. -/
theorem primitiveReservoirPositiveEnergy_nonnegative
    (cutoff : ℕ) (point : SpectralPoint) :
    0 ≤ primitiveReservoirPositiveEnergy cutoff point := by
  exact sq_nonneg _

/-- The occurrence and parent formulas give the same fixed energy. -/
theorem primitiveReservoirPositiveEnergy_eq_parent
    (cutoff : ℕ) (point : SpectralPoint) :
    primitiveReservoirPositiveEnergy cutoff point =
      ‖primitiveReservoirParentHilbert cutoff point‖ ^ 2 := by
  unfold primitiveReservoirPositiveEnergy
  rw [norm_primitiveReservoirOccurrenceHilbert]

/-- Centered hierarchy motion has no vertical prism side and hence zero
primitive reservoir state. -/
theorem primitiveReservoirParentHilbert_eq_zero_of_centered
    (cutoff : ℕ) {point : SpectralPoint}
    (hcenter : point.1 = (1 / 2 : ℝ)) :
    primitiveReservoirParentHilbert cutoff point = 0 := by
  have hscale : hierarchyScaleCoefficient point = 0 :=
    (hierarchyScaleCoefficient_eq_zero_iff_centered point).mpr hcenter
  apply PiLp.ext
  intro index
  rcases index with ⟨role, parent⟩
  fin_cases role <;>
    simp [primitiveReservoirParentHilbert,
      primitiveReservoirRoleValue,
      intrinsicGradedHierarchyVariation,
      uniformHierarchyFoldVariation, uniformFoldScaleVariation,
      gradedFoldScaleVariation, variationCoordinates, hscale,
      phaseCAPCoefficient, xiPhasePositiveEmbedding_zero]

/-- Consequently the fixed positive reservoir energy vanishes at the center
line without any Euler-zero premise. -/
theorem primitiveReservoirPositiveEnergy_eq_zero_of_centered
    (cutoff : ℕ) {point : SpectralPoint}
    (hcenter : point.1 = (1 / 2 : ℝ)) :
    primitiveReservoirPositiveEnergy cutoff point = 0 := by
  unfold primitiveReservoirPositiveEnergy
    primitiveReservoirOccurrenceHilbert
  rw [primitiveReservoirParentHilbert_eq_zero_of_centered cutoff hcenter]
  simp

/-- Conversely, on a nonzero collar the independently constructed positive
reservoir state can vanish only at the center. -/
theorem centered_of_primitiveReservoirParentHilbert_eq_zero
    {cutoff : ℕ} {point : SpectralPoint}
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0)
    (hzero : primitiveReservoirParentHilbert cutoff point = 0) :
    point.1 = (1 / 2 : ℝ) := by
  have hcoordinate := congrArg
    (fun state : AuthenticatedEulerParentHilbert => state (3, P)) hzero
  change
    xiPhasePositiveEmbedding
        (phaseCAPCoefficient
          (primitiveReservoirRoleValue cutoff point 3)) = 0 at hcoordinate
  have hcoefficient :
      phaseCAPCoefficient
          (primitiveReservoirRoleValue cutoff point 3) = 0 := by
    apply xiPhasePositiveEmbedding_injective
    rw [hcoordinate, xiPhasePositiveEmbedding_zero]
  have hrole := congrArg QuadraticAlgebra.re hcoefficient
  simp only [phaseCAPCoefficient_re] at hrole
  rw [primitiveReservoirRoleValue_collar] at hrole
  have hscale : hierarchyScaleCoefficient point = 0 :=
    (mul_eq_zero.mp hrole).resolve_right hcollar
  exact (hierarchyScaleCoefficient_eq_zero_iff_centered point).mp hscale

/-- Exact vanishing criterion for the positive primitive reservoir carrier
when the native collar is nonzero. -/
theorem primitiveReservoirPositiveEnergy_eq_zero_iff_centered
    {cutoff : ℕ} {point : SpectralPoint}
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0) :
    primitiveReservoirPositiveEnergy cutoff point = 0 ↔
      point.1 = (1 / 2 : ℝ) := by
  constructor
  · intro henergy
    have hoccurrence :
        primitiveReservoirOccurrenceHilbert cutoff point = 0 := by
      apply norm_eq_zero.mp
      unfold primitiveReservoirPositiveEnergy at henergy
      nlinarith [norm_nonneg
        (primitiveReservoirOccurrenceHilbert cutoff point)]
    have hparent : primitiveReservoirParentHilbert cutoff point = 0 := by
      rw [← coarsen_primitiveReservoirOccurrenceHilbert cutoff point]
      rw [hoccurrence]
      simp
    exact centered_of_primitiveReservoirParentHilbert_eq_zero
      hcollar hparent
  · exact primitiveReservoirPositiveEnergy_eq_zero_of_centered cutoff

/-- Away from the center, a nonzero collar makes the primitive reservoir
carry strictly positive authenticated energy.  Thus its disappearance at a
completed boundary must be proved by a genuine gluing/tail theorem; it is not
automatic from Fold cocycle legality. -/
theorem primitiveReservoirPositiveEnergy_pos_iff_not_centered
    {cutoff : ℕ} {point : SpectralPoint}
    (hcollar : junctionCollarSource cutoff
      (spectralPointComplex point) ≠ 0) :
    0 < primitiveReservoirPositiveEnergy cutoff point ↔
      point.1 ≠ (1 / 2 : ℝ) := by
  have hnonnegative :=
    primitiveReservoirPositiveEnergy_nonnegative cutoff point
  constructor
  · intro hpositive hcenter
    have hzero :=
      primitiveReservoirPositiveEnergy_eq_zero_of_centered cutoff hcenter
    rw [hzero] at hpositive
    exact (lt_irrefl 0) hpositive
  · intro hnotcenter
    have hne : primitiveReservoirPositiveEnergy cutoff point ≠ 0 := by
      intro hzero
      exact hnotcenter
        ((primitiveReservoirPositiveEnergy_eq_zero_iff_centered hcollar).mp hzero)
    exact lt_of_le_of_ne hnonnegative (Ne.symm hne)

/-! ## The remaining positive Green test -/

/-- The exact comparison still required after constructing the reservoir
vector and its boundary.  The left side is the independently defined Green
mismatch; a valid implementation of `reservoirGreenFlux` must be computed
from the fixed authenticated occurrence metric applied to
`primitiveReservoirSideCurrent`, not from this proposition. -/
def PrimitiveReservoirGreenMatch
    (cutoff : ℕ) (point : SpectralPoint)
    (state : DegreeTwoHatParentHilbert)
    (reservoirGreenFlux : ℝ) : Prop :=
  arithmeticScaleFluxMismatch cutoff point state = reservoirGreenFlux

/-- The primitive incidence phase is complete at chain level: the reservoir
current exists, is authenticated, and has the forced collar/boundary trace.
Only its positive Green evaluation remains to be derived. -/
theorem primitiveReservoirIncidence_complete
    (cutoff : ℕ) (point : SpectralPoint) :
    arithmeticScaleFoldCoboundary cutoff (spectralPointComplex point)
        (primitiveReservoirSideCurrent cutoff point) =
      fun cell => primitiveReservoirBoundaryTrace cutoff point cell.1 :=
  primitiveReservoir_coboundary_eq_trace cutoff point

end

end NativeEulerCAPPrimitiveReservoirIncidence
end AnalyticEEP
end HatHull
end EEPRH
