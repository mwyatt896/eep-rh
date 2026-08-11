import EEPRH.AnalyticEEP.NativeEulerCAPSameCurrentPositiveGreen

/-!
# Incidence readout of the positive Euler--theta--CAP parent current

The positive authenticated occurrence carrier stores each nested phase/CAP
coefficient in six real coordinates.  This file constructs the canonical
left inverse of that serialization and applies it to the conditional
expectation of the actual theta router.

The result is a coefficient-level description of the visible positive
current which is derived from the twenty-two authenticated occurrences.
No Mellin output, Xi zero, centeredness condition, norm deficit, or
passivity premise enters the readout.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPMellinIncidenceReadout

open scoped BigOperators RealInnerProductSpace
open CAPSourceDisplacementTable
open MetaTile
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAuthenticatedOccurrenceEnergy
open NativeEulerCAPAuthenticatedOccurrenceHilbert
open NativeEulerCAPAuthenticatedRoleOccurrenceRouting
open NativeEulerCAPAuthenticatedThetaRouter
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPFiniteColligation
open NativeEulerCAPMellinIncidenceReadout
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPSameCurrentPositiveGreen
open NativeEulerCAPTileFirst
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The six-coordinate left inverse -/

/-- Recover the nested CAP coefficient represented by one positive
six-coordinate vector.  Coordinates `0,3` are the two real coordinates of
the scalar part and `1,4` are those of the `xi` part. -/
def xiPhasePositiveReadout
    (state : XiPhasePositiveHilbert) : AP.XiCoeff PhaseScalar :=
  ⟨phaseMk (state 0) (state 3),
    phaseMk (state 1) (state 4)⟩

/-- The readout is a left inverse of the native positive serialization. -/
@[simp]
theorem xiPhasePositiveReadout_embedding
    (coefficient : AP.XiCoeff PhaseScalar) :
    xiPhasePositiveReadout
        (xiPhasePositiveEmbedding coefficient) = coefficient := by
  rw [show coefficient =
      ⟨phaseMk (phaseRe coefficient.re) (phaseIm coefficient.re),
        phaseMk (phaseRe coefficient.im) (phaseIm coefficient.im)⟩ by
    ext <;> exact (eq_phaseMk_coordinates _).symm]
  rfl

/-- The serialization is additive. -/
theorem xiPhasePositiveEmbedding_add
    (left right : AP.XiCoeff PhaseScalar) :
    xiPhasePositiveEmbedding (left + right) =
      xiPhasePositiveEmbedding left +
        xiPhasePositiveEmbedding right := by
  apply PiLp.ext
  intro coordinate
  fin_cases coordinate <;>
    simp [xiPhasePositiveEmbedding, xiPhaseIntegralCoordinates,
      phaseRe_add, phaseIm_add] <;>
    ring

/-- The serialization commutes with real scaling. -/
theorem xiPhasePositiveEmbedding_smul
    (scalar : ℝ) (coefficient : AP.XiCoeff PhaseScalar) :
    xiPhasePositiveEmbedding (scalar • coefficient) =
      scalar • xiPhasePositiveEmbedding coefficient := by
  apply PiLp.ext
  intro coordinate
  have hre (value : PhaseScalar) :
      phaseRe (scalar • value) = scalar * phaseRe value := rfl
  have him (value : PhaseScalar) :
      phaseIm (scalar • value) = scalar * phaseIm value := rfl
  fin_cases coordinate <;>
    simp [xiPhasePositiveEmbedding, xiPhaseIntegralCoordinates,
      hre, him] <;>
    ring

/-- The serialization commutes with finite sums. -/
theorem xiPhasePositiveEmbedding_sum
    {ι : Type*} [Fintype ι]
    (coefficient : ι → AP.XiCoeff PhaseScalar) :
    xiPhasePositiveEmbedding (∑ index, coefficient index) =
      ∑ index, xiPhasePositiveEmbedding (coefficient index) := by
  classical
  let embeddingAdd :
      AP.XiCoeff PhaseScalar →+ XiPhasePositiveHilbert :=
    { toFun := xiPhasePositiveEmbedding
      map_zero' := by
        apply PiLp.ext
        intro coordinate
        fin_cases coordinate <;>
          simp [xiPhasePositiveEmbedding, xiPhaseIntegralCoordinates]
      map_add' := xiPhasePositiveEmbedding_add }
  change
    embeddingAdd (∑ index, coefficient index) =
      ∑ index, embeddingAdd (coefficient index)
  simpa only using map_sum embeddingAdd coefficient Finset.univ

/-! ## Parent coefficient readout -/

/-- Decode all five role/parent coefficients from a positive parent state. -/
def authenticatedParentCoefficientReadout
    (state : AuthenticatedEulerParentHilbert)
    (kind : EulerCAPCellKind) (parent : MetaTile) :
    AP.XiCoeff PhaseScalar :=
  xiPhasePositiveReadout (state (kind, parent))

/-- Parent serialization is lossless role by role and parent by parent. -/
@[simp]
theorem authenticatedParentCoefficientReadout_serialized
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar)
    (kind : EulerCAPCellKind) (parent : MetaTile) :
    authenticatedParentCoefficientReadout
        (authenticatedEulerParentHilbertState cells) kind parent =
      cells kind (CAPAPFaceSubstitution.metaTileFace parent) := by
  exact xiPhasePositiveReadout_embedding _

/-! ## Explicit incidence-derived router parent -/

/-- The coefficient obtained by coarsening the actual theta router over all
children of one published parent.  Both occurrence weights are present:
one belongs to occurrence serialization and the other to conditional
expectation. -/
def authenticatedThetaCAPRouterParentCoefficient
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
    (kind : EulerCAPCellKind) (parent : MetaTile) :
    AP.XiCoeff PhaseScalar :=
  ∑ slot : ChildSlot parent,
    (authenticatedOccurrenceWeight ⟨parent, slot⟩ ^ 2) •
      undoAuthenticatedOccurrenceOrientation ⟨parent, slot⟩
        (thetaRouterCAPCoefficient
          (authenticatedThetaCAPRouter cutoff point level
            (eulerCellKindToCrossRoleScalePort kind, ⟨parent, slot⟩)))

/-- Face-current form of the same decoded parent coefficients. -/
def authenticatedThetaCAPRouterParentCells
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    EulerCAPCellKind → CAPFacePort PhaseScalar :=
  fun kind face =>
    authenticatedThetaCAPRouterParentCoefficient cutoff point level
      kind (CAPAPFaceSubstitution.faceMetaTile face)

/-- The positive visible parent of the actual router is exactly the
serialization of the coefficient current obtained from authenticated
occurrence incidence. -/
theorem authenticatedThetaCAPRouterVisibleState_eq_serializedParent
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    authenticatedThetaCAPRouterVisibleState cutoff point level =
      authenticatedEulerParentHilbertState
        (authenticatedThetaCAPRouterParentCells cutoff point level) := by
  rw [authenticatedThetaCAPRouterVisibleState,
    authenticatedOccurrenceP_eq_explicit]
  apply PiLp.ext
  intro index
  change
    (∑ slot : ChildSlot index.2,
        authenticatedOccurrenceWeight ⟨index.2, slot⟩ •
          (authenticatedThetaCAPRouterOccurrenceState cutoff point level)
            (index.1, ⟨index.2, slot⟩)) =
      xiPhasePositiveEmbedding
        (authenticatedThetaCAPRouterParentCells cutoff point level
          index.1 (CAPAPFaceSubstitution.metaTileFace index.2))
  unfold authenticatedThetaCAPRouterOccurrenceState
    authenticatedThetaCAPRouterOccurrencePorts
    authenticatedEulerOccurrenceHilbertState
    authenticatedThetaCAPRouterParentCells
    authenticatedThetaCAPRouterParentCoefficient
  rw [CAPAPFaceSubstitution.faceMetaTile_metaTileFace]
  rw [xiPhasePositiveEmbedding_sum]
  apply Finset.sum_congr rfl
  intro slot _
  rw [xiPhasePositiveEmbedding_smul]
  change
    authenticatedOccurrenceWeight ⟨index.2, slot⟩ •
        (authenticatedOccurrenceWeight ⟨index.2, slot⟩ •
          xiPhasePositiveEmbedding
            (undoAuthenticatedOccurrenceOrientation ⟨index.2, slot⟩
              (thetaRouterCAPCoefficient
                (authenticatedThetaCAPRouter cutoff point level
                  (eulerCellKindToCrossRoleScalePort index.1,
                    ⟨index.2, slot⟩))))) =
      (authenticatedOccurrenceWeight ⟨index.2, slot⟩ ^ 2) •
        xiPhasePositiveEmbedding
          (undoAuthenticatedOccurrenceOrientation ⟨index.2, slot⟩
            (thetaRouterCAPCoefficient
              (authenticatedThetaCAPRouter cutoff point level
                (eulerCellKindToCrossRoleScalePort index.1,
                  ⟨index.2, slot⟩))))
  rw [smul_smul]
  congr 1
  ring

/-- Coefficient-level form: decoding the positive visible parent recovers
the explicit authenticated incidence sum above. -/
@[simp]
theorem authenticatedParentCoefficientReadout_routerVisible
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
    (kind : EulerCAPCellKind) (parent : MetaTile) :
    authenticatedParentCoefficientReadout
        (authenticatedThetaCAPRouterVisibleState cutoff point level)
        kind parent =
      authenticatedThetaCAPRouterParentCoefficient
        cutoff point level kind parent := by
  rw [authenticatedThetaCAPRouterVisibleState_eq_serializedParent,
    authenticatedParentCoefficientReadout_serialized]
  simp [authenticatedThetaCAPRouterParentCells]

/-- Exact positive energy of the incidence-decoded router parent. -/
theorem norm_authenticatedThetaCAPRouterVisibleState_sq
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    ‖authenticatedThetaCAPRouterVisibleState cutoff point level‖ ^ 2 =
      2 * authenticatedEulerRoleParentEnergy
        (authenticatedThetaCAPRouterParentCells cutoff point level) := by
  rw [authenticatedThetaCAPRouterVisibleState_eq_serializedParent,
    norm_authenticatedEulerParentHilbertState_sq]

/-! ## Canonical lossless role readout

The published `T` metatile has a single child, and that child has orientation
zero.  Conditional expectation at this parent therefore does not average
different orientations.  It gives a canonical, incidence-authenticated
left inverse for the occurrence-independent arithmetic role carried by the
theta router.
-/

/-- A sum over the unique child slot of the published `T` metatile has one
term.  Keeping this lemma explicit avoids relying on elaborator-specific
reduction of the dependent `ChildSlot` abbreviation. -/
theorem sum_childSlot_T
    {A : Type*} [AddCommMonoid A] (summand : ChildSlot T → A) :
    ∑ slot : ChildSlot T, summand slot = summand ⟨0, by decide⟩ := by
  change (∑ slot : Fin 1, summand slot) = summand ⟨0, by decide⟩
  exact Fin.sum_univ_one summand

/-- The unique authenticated occurrence below the published `T` parent. -/
def canonicalTChildOccurrence : CAPOccurrence :=
  ⟨T, ⟨0, by decide⟩⟩

@[simp]
theorem canonicalTChildOccurrence_orientation :
    canonicalTChildOccurrence.orientation = 0 := by
  rfl

/-- Read one phase-valued arithmetic role from the positive visible parent
at the canonical one-child parent. -/
def authenticatedThetaCAPRouterRoleReadout
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
    (kind : EulerCAPCellKind) : PhaseScalar :=
  (authenticatedParentCoefficientReadout
    (authenticatedThetaCAPRouterVisibleState cutoff point level)
    kind T).re

/-- The canonical readout recovers the actual phase current placed on that
role by the independently constructed theta router. -/
theorem authenticatedThetaCAPRouterRoleReadout_eq
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
    (kind : EulerCAPCellKind) :
    authenticatedThetaCAPRouterRoleReadout cutoff point level kind =
      authenticatedThetaCAPRouter cutoff point level
        (eulerCellKindToCrossRoleScalePort kind,
          canonicalTChildOccurrence) := by
  rw [authenticatedThetaCAPRouterRoleReadout,
    authenticatedParentCoefficientReadout_routerVisible]
  unfold authenticatedThetaCAPRouterParentCoefficient
  change
    ((∑ slot : ChildSlot T,
      (authenticatedOccurrenceWeight ⟨T, slot⟩ ^ 2) •
        undoAuthenticatedOccurrenceOrientation ⟨T, slot⟩
          (thetaRouterCAPCoefficient
            (authenticatedThetaCAPRouter cutoff point level
              (eulerCellKindToCrossRoleScalePort kind,
                ⟨T, slot⟩)))).re) = _
  rw [sum_childSlot_T]
  simp [canonicalTChildOccurrence,
    authenticatedOccurrenceWeight,
    undoAuthenticatedOccurrenceOrientation,
    thetaRouterCAPCoefficient, phaseCAPCoefficient,
    CAPOccurrence.orientation, sourceChildOrientation,
    ChildSlot, substitutionWord, AP.xi_six]

/-- Collect the five canonically decoded arithmetic roles. -/
def authenticatedThetaCAPRouterRoleVector
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    CrossRoleScalePort → PhaseScalar :=
  fun role =>
    authenticatedThetaCAPRouterRoleReadout cutoff point level
      ⟨role.1, role.2⟩

/-- The complete five-role readout is exactly the router current at the
canonical authenticated occurrence. -/
theorem authenticatedThetaCAPRouterRoleVector_eq
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    authenticatedThetaCAPRouterRoleVector cutoff point level =
      fun role => authenticatedThetaCAPRouter cutoff point level
        (role, canonicalTChildOccurrence) := by
  funext role
  exact authenticatedThetaCAPRouterRoleReadout_eq cutoff point level
    ⟨role.1, role.2⟩

/-- Applying the primitive Fold boundary to the decoded visible parent gives
the same weighted collar/exterior trace as applying it to the original
authenticated router.  This is the finite same-current commuting square at
the coefficient level. -/
theorem authenticatedThetaCAPRouterRoleVector_boundary
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    crossRoleScaleBoundaryLinear cutoff (spectralPointComplex point)
        (authenticatedThetaCAPRouterRoleVector cutoff point level) =
      weightedPrimitiveReservoirBoundaryTrace cutoff point level := by
  rw [authenticatedThetaCAPRouterRoleVector_eq]
  exact authenticatedThetaCAPRouter_boundaryAt cutoff point level
    canonicalTChildOccurrence

/-! ## The canonical constant-occurrence parent embedding -/

/-- Five phase-valued arithmetic roles before occurrence serialization. -/
abbrev EulerCAPPhaseRoleVector := EulerCAPCellKind → PhaseScalar

/-- Parent coefficient produced by placing one phase value on every
authenticated child occurrence of a parent and then applying the actual
positive conditional expectation. -/
def constantOccurrenceParentCoefficient
    (value : PhaseScalar) (parent : MetaTile) :
    AP.XiCoeff PhaseScalar :=
  ∑ slot : ChildSlot parent,
    (authenticatedOccurrenceWeight ⟨parent, slot⟩ ^ 2) •
      undoAuthenticatedOccurrenceOrientation ⟨parent, slot⟩
        (phaseCAPCoefficient value)

/-- The incidence-derived embedding of five constant-occurrence arithmetic
roles into the genuine positive parent carrier. -/
def constantOccurrenceParentEmbedding
    (roles : EulerCAPPhaseRoleVector) :
    AuthenticatedEulerParentHilbert :=
  authenticatedEulerParentHilbertState fun kind face =>
    constantOccurrenceParentCoefficient (roles kind)
      (CAPAPFaceSubstitution.faceMetaTile face)

/-- Canonical role readout from an arbitrary positive parent state. -/
def canonicalParentRoleReadout
    (state : AuthenticatedEulerParentHilbert) :
    EulerCAPPhaseRoleVector :=
  fun kind => (authenticatedParentCoefficientReadout state kind T).re

/-- At the one-child orientation-zero parent, the constant-occurrence
coefficient is exactly the original phase coefficient. -/
@[simp]
theorem constantOccurrenceParentCoefficient_T
    (value : PhaseScalar) :
    constantOccurrenceParentCoefficient value T =
      phaseCAPCoefficient value := by
  unfold constantOccurrenceParentCoefficient
  rw [sum_childSlot_T]
  simp [authenticatedOccurrenceWeight,
    undoAuthenticatedOccurrenceOrientation,
    CAPOccurrence.orientation, sourceChildOrientation,
    ChildSlot, substitutionWord, AP.xi_six]

/-- The canonical role readout is a left inverse of the geometry-derived
constant-occurrence parent embedding. -/
@[simp]
theorem canonicalParentRoleReadout_embedding
    (roles : EulerCAPPhaseRoleVector) :
    canonicalParentRoleReadout
        (constantOccurrenceParentEmbedding roles) = roles := by
  funext kind
  unfold canonicalParentRoleReadout constantOccurrenceParentEmbedding
  rw [authenticatedParentCoefficientReadout_serialized]
  rw [CAPAPFaceSubstitution.faceMetaTile_metaTileFace]
  rw [constantOccurrenceParentCoefficient_T]
  exact phaseCAPCoefficient_re _

/-- Hence the constant-occurrence parent embedding is injective. -/
theorem constantOccurrenceParentEmbedding_injective :
    Function.Injective constantOccurrenceParentEmbedding := by
  intro left right heq
  have := congrArg canonicalParentRoleReadout heq
  simpa using this

/-- The theta router is occurrence-independent within each authenticated
arithmetic role.  Occurrences certify legality; they do not change the
source coefficient. -/
theorem authenticatedThetaCAPRouter_occurrence_independent
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ)
    (role : CrossRoleScalePort) (left right : CAPOccurrence) :
    authenticatedThetaCAPRouter cutoff point level (role, left) =
      authenticatedThetaCAPRouter cutoff point level (role, right) := by
  rfl

/-- The actual positive visible parent is exactly the canonical
constant-occurrence embedding of the five decoded router roles.  This is
the geometry-derived `J_out` factorization; it does not identify the induced
parent norm with the separate global Mellin norm. -/
theorem authenticatedThetaCAPRouterVisibleState_eq_parentEmbedding
    (cutoff : ℕ) (point : SpectralPoint) (level : ℤ) :
    authenticatedThetaCAPRouterVisibleState cutoff point level =
      constantOccurrenceParentEmbedding
        (fun kind =>
          authenticatedThetaCAPRouterRoleReadout cutoff point level kind) := by
  rw [authenticatedThetaCAPRouterVisibleState_eq_serializedParent]
  unfold constantOccurrenceParentEmbedding
  apply congrArg authenticatedEulerParentHilbertState
  funext kind face
  unfold authenticatedThetaCAPRouterParentCells
    authenticatedThetaCAPRouterParentCoefficient
    constantOccurrenceParentCoefficient
  apply Finset.sum_congr rfl
  intro slot _
  congr 2
  rw [thetaRouterCAPCoefficient]
  congr 1
  calc
    authenticatedThetaCAPRouter cutoff point level
        (eulerCellKindToCrossRoleScalePort kind,
          ⟨CAPAPFaceSubstitution.faceMetaTile face, slot⟩) =
      authenticatedThetaCAPRouter cutoff point level
        (eulerCellKindToCrossRoleScalePort kind,
          canonicalTChildOccurrence) :=
        authenticatedThetaCAPRouter_occurrence_independent
          cutoff point level (eulerCellKindToCrossRoleScalePort kind)
            ⟨CAPAPFaceSubstitution.faceMetaTile face, slot⟩
            canonicalTChildOccurrence
    _ = authenticatedThetaCAPRouterRoleReadout
          cutoff point level kind :=
        (authenticatedThetaCAPRouterRoleReadout_eq
          cutoff point level kind).symm

end

end NativeEulerCAPMellinIncidenceReadout
end AnalyticEEP
end HatHull
end EEPRH
