import EEPRH.AnalyticEEP.NativeEulerCAPScaleCollarGreenFactorization

/-!
# The finite Euler--CAP scale-seam gluing interface

The ordinary Euler/Fold boundary and the signed interscale collar have now
been constructed independently.  This file puts them in one common positive
five-role carrier and states the exact finite gluing law without identifying
the two by definition.

The exterior state is obtained from the actual boundary-role CAP face current;
the inner state is the already-constructed signed scale-collar current.  At a
closed Euler boundary the exterior state vanishes by primitive Fold/CAP
incidence.  Consequently, for a nonzero parent, gluing the two states is
equivalent to the centered spectral equation.  This is the precise theorem
that a new shared-edge CAP seam must establish from local incidence.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPScaleSeamGluing

open NativeCriticalStripDependency
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAuthenticatedBalancedBoundary
open NativeEulerCAPAuthenticatedInterRoleCandidate
open NativeEulerCAPAuthenticatedOccurrenceHilbert
open NativeEulerCAPFiniteColligation
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPScaleCollarGreenFactorization
open NativeEulerCAPTileFirst
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The oriented one-cell annular chain -/

/-- The two oriented faces of one finite scale annulus. -/
inductive ScaleSeamSide where
  | outer
  | inner
  deriving DecidableEq

/-- Cellular boundary of a single oriented seam current.  The same current
appears on the outer face and with reversed orientation on the inner face. -/
def orientedScaleSeamBoundary
    {H : Type*} [AddCommGroup H]
    (current : H) : ScaleSeamSide → H
  | .outer => current
  | .inner => -current

/-- The two faces of a one-cell annulus have zero total boundary. -/
@[simp]
theorem orientedScaleSeamBoundary_total
    {H : Type*} [AddCommGroup H]
    (current : H) :
    orientedScaleSeamBoundary current ScaleSeamSide.outer +
      orientedScaleSeamBoundary current ScaleSeamSide.inner = 0 := by
  simp [orientedScaleSeamBoundary]

/-! ## Both oriented boundaries in one carrier -/

/-- Keep only the actual exterior-boundary role of the finite Euler junction.
All four interior arithmetic roles are zero. -/
def finiteEulerExteriorBoundaryCells
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    EulerCAPCellKind → CAPFacePort PhaseScalar :=
  fun kind =>
    if kind = boundaryCell then
      finiteEulerAuthenticatedSourceCells cutoff point depth kind
    else
      0

/-- The actual exterior boundary serialized in the common authenticated
five-role positive Hilbert carrier. -/
def finiteEulerAuthenticatedExteriorBoundaryState
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    AuthenticatedEulerParentHilbert :=
  authenticatedEulerParentHilbertState
    (finiteEulerExteriorBoundaryCells cutoff point depth)

/-- The primitive exterior boundary is supported only on the authenticated
boundary role.  In particular, the present occurrence table does not mix
the prime, Archimedean, pole, or collar roles into this outer trace. -/
theorem finiteEulerAuthenticatedExteriorBoundaryState_otherRole
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ)
    {kind : EulerCAPCellKind} {parent : MetaTile}
    (hkind : kind ≠ boundaryCell) :
    finiteEulerAuthenticatedExteriorBoundaryState
        cutoff point depth (kind, parent) = 0 := by
  change
    xiPhasePositiveEmbedding
        (finiteEulerExteriorBoundaryCells cutoff point depth kind
          (CAPAPFaceSubstitution.metaTileFace parent)) = 0
  rw [finiteEulerExteriorBoundaryCells, if_neg hkind]
  simp [xiPhasePositiveEmbedding_zero]

/-- The authenticated CAP conditional expectation is role-local: the
coordinate of one arithmetic role is computed solely from occurrences of
that same role.  Thus the published twenty-two-occurrence table, as presently
typed, contains no cross-role edge that could identify the exterior boundary
role with the five-role scale collar. -/
theorem authenticatedOccurrenceP_coordinate_sameRole
    (state : AuthenticatedEulerOccurrenceHilbert)
    (kind : EulerCAPCellKind) (parent : MetaTile) :
    authenticatedOccurrenceP state (kind, parent) =
      ∑ slot : ChildSlot parent,
        authenticatedOccurrenceWeight ⟨parent, slot⟩ •
          state (kind, ⟨parent, slot⟩) := by
  rw [authenticatedOccurrenceP_eq_explicit]

/-- The inward-oriented scale collar.  The sign is the orientation reversal
needed when it is viewed as the inner face of an annular CAP seam. -/
def finiteEulerAuthenticatedInnerScaleBoundaryState
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    AuthenticatedEulerParentHilbert :=
  -finiteEulerAuthenticatedScaleCollarDetail cutoff point depth

/-- Exact finite gluing predicate.  It states that the two oriented faces
close as the boundary of one source-free annular seam. -/
def FiniteEulerScaleSeamGluing
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) : Prop :=
  finiteEulerAuthenticatedExteriorBoundaryState cutoff point depth +
      finiteEulerAuthenticatedInnerScaleBoundaryState cutoff point depth = 0

/-- The prescribed two-face boundary of the finite Euler scale annulus. -/
def finiteEulerScaleSeamBoundaryData
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    ScaleSeamSide → AuthenticatedEulerParentHilbert
  | .outer =>
      finiteEulerAuthenticatedExteriorBoundaryState cutoff point depth
  | .inner =>
      finiteEulerAuthenticatedInnerScaleBoundaryState cutoff point depth

/-- Existence of one actual oriented CAP scale-seam current whose cellular
boundary is the independently constructed Euler/scale boundary data. -/
def HasFiniteEulerScaleSeam
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) : Prop :=
  ∃ current : AuthenticatedEulerParentHilbert,
    orientedScaleSeamBoundary current =
      finiteEulerScaleSeamBoundaryData cutoff point depth

/-- A one-cell seam exists exactly when the two independently constructed
faces satisfy the finite gluing equation.  This is the discrete one-cell
Stokes theorem for the common carrier. -/
theorem hasFiniteEulerScaleSeam_iff_gluing
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    HasFiniteEulerScaleSeam cutoff point depth ↔
      FiniteEulerScaleSeamGluing cutoff point depth := by
  constructor
  · rintro ⟨current, hcurrent⟩
    have houter := congrFun hcurrent ScaleSeamSide.outer
    have hinner := congrFun hcurrent ScaleSeamSide.inner
    change current =
      finiteEulerAuthenticatedExteriorBoundaryState
        cutoff point depth at houter
    change -current =
      finiteEulerAuthenticatedInnerScaleBoundaryState
        cutoff point depth at hinner
    unfold FiniteEulerScaleSeamGluing
    rw [← houter, ← hinner]
    exact add_neg_cancel current
  · intro hglue
    refine ⟨finiteEulerAuthenticatedExteriorBoundaryState
      cutoff point depth, ?_⟩
    funext side
    cases side with
    | outer => rfl
    | inner =>
        change
          -finiteEulerAuthenticatedExteriorBoundaryState
              cutoff point depth =
            finiteEulerAuthenticatedInnerScaleBoundaryState
              cutoff point depth
        have heq :
            finiteEulerAuthenticatedExteriorBoundaryState
                cutoff point depth =
              finiteEulerAuthenticatedScaleCollarDetail
                cutoff point depth := by
          apply sub_eq_zero.mp
          simpa [FiniteEulerScaleSeamGluing,
            finiteEulerAuthenticatedInnerScaleBoundaryState,
            sub_eq_add_neg] using hglue
        simpa [finiteEulerAuthenticatedInnerScaleBoundaryState] using
          congrArg Neg.neg heq

/-! ## Primitive exterior closure -/

/-- A zero of the finite Euler/Fold boundary kills the complete exterior
boundary state, not merely its scalar observation. -/
theorem finiteEulerAuthenticatedExteriorBoundaryState_eq_zero
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    finiteEulerAuthenticatedExteriorBoundaryState
        cutoff point depth = 0 := by
  apply PiLp.ext
  intro index
  change
    xiPhasePositiveEmbedding
        (finiteEulerExteriorBoundaryCells cutoff point depth index.1
          (CAPAPFaceSubstitution.metaTileFace index.2)) = 0
  by_cases hkind : index.1 = boundaryCell
  · rw [finiteEulerExteriorBoundaryCells, if_pos hkind]
    rw [hkind]
    rw [show
      finiteEulerAuthenticatedSourceCells cutoff point depth boundaryCell = 0 by
        exact finiteEulerCAPJunctionFaceCellAt_boundary_eq_zero hzero]
    simp [xiPhasePositiveEmbedding_zero]
  · rw [finiteEulerExteriorBoundaryCells, if_neg hkind]
    simp [xiPhasePositiveEmbedding_zero]

/-! ## The exact logical strength of gluing -/

/-- Once the exterior Euler boundary is closed, seam gluing is exactly
closure of the independently constructed interscale collar. -/
theorem finiteEulerScaleSeamGluing_iff_scaleCollarClosed
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    FiniteEulerScaleSeamGluing cutoff point depth ↔
      finiteEulerAuthenticatedScaleCollarDetail
        cutoff point depth = 0 := by
  rw [FiniteEulerScaleSeamGluing,
    finiteEulerAuthenticatedInnerScaleBoundaryState,
    finiteEulerAuthenticatedExteriorBoundaryState_eq_zero hzero]
  simp

/-- On a nonzero Euler current with closed exterior boundary, a native
source-free scale seam exists exactly on the centered line. -/
theorem finiteEulerScaleSeamGluing_iff_centered_of_boundary_zero
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hparent : finiteEulerAuthenticatedParentState
      cutoff point depth ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    FiniteEulerScaleSeamGluing cutoff point depth ↔
      point.1 = (1 / 2 : ℝ) := by
  rw [finiteEulerScaleSeamGluing_iff_scaleCollarClosed hzero]
  exact finiteEulerAuthenticatedScaleCollarDetail_eq_zero_iff_centered
    hparent

/-- Equivalent geometric formulation: at a nonzero closed Euler boundary,
existence of an actual one-cell CAP scale seam is precisely centeredness. -/
theorem hasFiniteEulerScaleSeam_iff_centered_of_boundary_zero
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hparent : finiteEulerAuthenticatedParentState
      cutoff point depth ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    HasFiniteEulerScaleSeam cutoff point depth ↔
      point.1 = (1 / 2 : ℝ) := by
  rw [hasFiniteEulerScaleSeam_iff_gluing]
  exact finiteEulerScaleSeamGluing_iff_centered_of_boundary_zero
    hparent hzero

/-- A primitive local seam theorem would close the present RH-strength
boundary: it supplies centeredness without taking centeredness as a field of
the seam object. -/
theorem centered_of_finiteEulerScaleSeamGluing
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hparent : finiteEulerAuthenticatedParentState
      cutoff point depth ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hglue : FiniteEulerScaleSeamGluing cutoff point depth) :
    point.1 = (1 / 2 : ℝ) :=
  (finiteEulerScaleSeamGluing_iff_centered_of_boundary_zero
    hparent hzero).mp hglue

/-! ## What remains local -/

/-- The local CAP seam-closure theorem to be derived from a future inter-role
incidence complex.  It mentions neither the centered line nor a norm
inequality: it says that whenever the independently constructed Euler outer
boundary closes, the native annular scale seam closes as well. -/
def PrimitiveEulerCAPScaleSeamClosureLaw : Prop :=
  ∀ cutoff point depth,
    junctionBoundarySource cutoff (spectralPointComplex point) = 0 →
      FiniteEulerScaleSeamGluing cutoff point depth

/-- The finite critical-line statement selected by closed, nonzero native
Euler parents.  This is kept separate from the seam law so their exact
logical relationship can be audited. -/
def FiniteEulerClosedBoundaryCriticalLine : Prop :=
  ∀ cutoff point depth,
    junctionBoundarySource cutoff (spectralPointComplex point) = 0 →
      finiteEulerAuthenticatedParentState cutoff point depth ≠ 0 →
        point.1 = (1 / 2 : ℝ)

/-- The universal primitive seam law would imply the desired finite
centeredness statement at every nonzero closed Euler boundary. -/
theorem centered_of_primitiveEulerCAPScaleSeamClosureLaw
    (hseam : PrimitiveEulerCAPScaleSeamClosureLaw)
    {cutoff depth : ℕ} {point : SpectralPoint}
    (hparent : finiteEulerAuthenticatedParentState
      cutoff point depth ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    point.1 = (1 / 2 : ℝ) := by
  exact centered_of_finiteEulerScaleSeamGluing
    hparent hzero (hseam cutoff point depth hzero)

/-- The proposed primitive gluing law is exactly the finite closed-boundary
critical-line law.  The reverse implication handles a zero parent directly;
for a nonzero parent it uses centeredness to close the signed collar. -/
theorem primitiveEulerCAPScaleSeamClosureLaw_iff_criticalLine :
    PrimitiveEulerCAPScaleSeamClosureLaw ↔
      FiniteEulerClosedBoundaryCriticalLine := by
  constructor
  · intro hseam cutoff point depth hzero hparent
    exact centered_of_primitiveEulerCAPScaleSeamClosureLaw
      hseam hparent hzero
  · intro hcritical cutoff point depth hzero
    rw [finiteEulerScaleSeamGluing_iff_scaleCollarClosed hzero]
    by_cases hparent :
        finiteEulerAuthenticatedParentState cutoff point depth = 0
    · unfold finiteEulerAuthenticatedScaleCollarDetail
      rw [hparent]
      simp [scalarScaleCollarDetail]
    · exact
        finiteEulerAuthenticatedScaleCollarDetail_eq_zero_of_centered
          (hcritical cutoff point depth hzero hparent)

end

end NativeEulerCAPScaleSeamGluing
end AnalyticEEP
end HatHull
end EEPRH
