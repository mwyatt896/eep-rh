import EEPRH.HatHull.CAPFWindowFiniteTerminalPacking

/-!
# Finite terminal certificate as residual-attractor disjointness

The terminal carrier proved finite in
`CAPFWindowFiniteTerminalPacking` stores no residual word.  This file packages
the remaining countable first-passage language into one canonical open
triangle attractor per oriented Hat component.

Consequently the all-depth packing problem is equivalent to a finite family
of exact set-disjointness statements.  This is a genuine finitarization of
the *indexing carrier*.  It does not assert that the residual attractor sets
already have a finite polyhedral presentation; producing such a presentation
is the remaining geometric certificate.
-/

namespace EEPRH.HatHull.CAPFWindowFiniteTerminalSetCertificate

open Set
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPFWindowTriangleReturnCover
open CAPFWindowFirstReturn
open CAPFWindowFiniteTerminalPacking

noncomputable section

/-- The union of the open source-triangle cylinders of every genuine first
passage from one oriented Hat component back to `F⁰`.  There is one such set
per member of the finite type `CAPWindowClass`. -/
def firstPassageTriangleInteriorUnion
    (initial : CAPWindowClass) : Set CAPProjectionPlane :=
  ⋃ depth : ℕ,
    ⋃ word : CAPF0FirstPassageWord depth initial,
      windowWordAffine word.toFiniteWord '' interior sourceT

/-- Translation by the internal projection of one exact CAP coefficient. -/
def internalTranslate
    (shift : CAPCoeff)
    (body : Set CAPProjectionPlane) : Set CAPProjectionPlane :=
  (fun point => point + capInternalProjection shift) '' body

/-- The source/source terminal contact is exactly non-disjointness of two
open source triangles after the coefficient translation. -/
theorem sourceTriangleInteriorOverlap_iff_not_disjoint
    (shift : CAPCoeff) :
    SourceTriangleInteriorOverlap shift ↔
      ¬ Disjoint
        (interior sourceT)
        (internalTranslate shift (interior sourceT)) := by
  constructor
  · rintro ⟨leftPoint, leftMem,
      rightPoint, rightMem, equation⟩
    apply Set.not_disjoint_iff.mpr
    refine ⟨leftPoint, leftMem, ?_⟩
    refine ⟨rightPoint, rightMem, ?_⟩
    change leftPoint =
      rightPoint + capInternalProjection shift at equation
    exact equation.symm
  · intro contact
    rcases Set.not_disjoint_iff.mp contact with
      ⟨point, pointMem,
        rightPoint, rightMem, translated⟩
    refine ⟨point, pointMem,
      rightPoint, rightMem, ?_⟩
    change point =
      rightPoint + capInternalProjection shift
    exact translated.symm

/-- A left-exhausted contact is exactly source-triangle contact with the one
canonical residual-attractor set indexed by the surviving component. -/
theorem leftExhaustedInteriorOverlap_iff_not_disjoint
    (shift : CAPCoeff)
    (rightInitial : CAPWindowClass) :
    LeftExhaustedInteriorOverlap shift rightInitial ↔
      ¬ Disjoint
        (interior sourceT)
        (internalTranslate shift
          (firstPassageTriangleInteriorUnion rightInitial)) := by
  constructor
  · rintro ⟨rightDepth, right,
      leftPoint, leftMem,
      rightPoint, rightMem, equation⟩
    apply Set.not_disjoint_iff.mpr
    refine ⟨leftPoint, leftMem, ?_⟩
    refine
      ⟨windowWordAffine right.toFiniteWord rightPoint,
        ?_, ?_⟩
    · rw [firstPassageTriangleInteriorUnion]
      exact Set.mem_iUnion.2
        ⟨rightDepth, Set.mem_iUnion.2
          ⟨right, ⟨rightPoint, rightMem, rfl⟩⟩⟩
    · change leftPoint =
        windowWordAffine right.toFiniteWord rightPoint +
          capInternalProjection shift at equation
      exact equation.symm
  · intro contact
    rcases Set.not_disjoint_iff.mp contact with
      ⟨leftPoint, leftMem,
        residualPoint, residualMem, translated⟩
    rw [firstPassageTriangleInteriorUnion] at residualMem
    rcases Set.mem_iUnion.1 residualMem with
      ⟨rightDepth, residualMem⟩
    rcases Set.mem_iUnion.1 residualMem with
      ⟨right, rightPoint, rightMem, residualEquation⟩
    refine ⟨rightDepth, right,
      leftPoint, leftMem,
      rightPoint, rightMem, ?_⟩
    rw [residualEquation]
    change leftPoint =
      residualPoint + capInternalProjection shift
    exact translated.symm

/-- Symmetric residual/source formulation for a right-exhausted contact. -/
theorem rightExhaustedInteriorOverlap_iff_not_disjoint
    (shift : CAPCoeff)
    (leftInitial : CAPWindowClass) :
    RightExhaustedInteriorOverlap shift leftInitial ↔
      ¬ Disjoint
        (firstPassageTriangleInteriorUnion leftInitial)
        (internalTranslate shift (interior sourceT)) := by
  constructor
  · rintro ⟨leftDepth, left,
      leftPoint, leftMem,
      rightPoint, rightMem, equation⟩
    apply Set.not_disjoint_iff.mpr
    refine
      ⟨windowWordAffine left.toFiniteWord leftPoint,
        ?_, ?_⟩
    · rw [firstPassageTriangleInteriorUnion]
      exact Set.mem_iUnion.2
        ⟨leftDepth, Set.mem_iUnion.2
          ⟨left, ⟨leftPoint, leftMem, rfl⟩⟩⟩
    · refine ⟨rightPoint, rightMem, ?_⟩
      exact equation.symm
  · intro contact
    rcases Set.not_disjoint_iff.mp contact with
      ⟨residualPoint, residualMem,
        rightPoint, rightMem, translated⟩
    rw [firstPassageTriangleInteriorUnion] at residualMem
    rcases Set.mem_iUnion.1 residualMem with
      ⟨leftDepth, residualMem⟩
    rcases Set.mem_iUnion.1 residualMem with
      ⟨left, leftPoint, leftMem, residualEquation⟩
    refine ⟨leftDepth, left,
      leftPoint, leftMem,
      rightPoint, rightMem, ?_⟩
    rw [residualEquation]
    exact translated.symm

/-- Terminal contact stated only with a finite state and the finitely indexed
family of residual-attractor sets. -/
def FiniteTerminalSetContact
    (state : FiniteTerminalInterface) : Prop :=
  match state.exhausted with
  | .both =>
      state.leftCurrent = f0WindowClass ∧
      state.rightCurrent = f0WindowClass ∧
      ¬ Disjoint
        (interior sourceT)
        (internalTranslate state.shift.1
          (interior sourceT))
  | .left =>
      state.leftCurrent = f0WindowClass ∧
      ¬ Disjoint
        (interior sourceT)
        (internalTranslate state.shift.1
          (firstPassageTriangleInteriorUnion
            state.rightCurrent))
  | .right =>
      state.rightCurrent = f0WindowClass ∧
      ¬ Disjoint
        (firstPassageTriangleInteriorUnion
          state.leftCurrent)
        (internalTranslate state.shift.1
          (interior sourceT))

/-- The word-quantified terminal predicate and the residual-attractor set
predicate are exactly equivalent. -/
theorem finiteTerminalInteriorContact_iff_setContact
    (state : FiniteTerminalInterface) :
    FiniteTerminalInteriorContact state ↔
      FiniteTerminalSetContact state := by
  rcases state with
    ⟨shift, leftCurrent, rightCurrent, exhausted⟩
  cases exhausted with
  | both =>
      simp only [FiniteTerminalInteriorContact,
        FiniteTerminalSetContact,
        sourceTriangleInteriorOverlap_iff_not_disjoint]
  | left =>
      simp only [FiniteTerminalInteriorContact,
        FiniteTerminalSetContact,
        leftExhaustedInteriorOverlap_iff_not_disjoint]
  | right =>
      simp only [FiniteTerminalInteriorContact,
        FiniteTerminalSetContact,
        rightExhaustedInteriorOverlap_iff_not_disjoint]

/-- The strongest exact finite-index certificate currently exposed by the
Hat source-triangle construction. -/
def FiniteTerminalSetNoContactCertificate : Prop :=
  ∀ state : FiniteTerminalInterface,
    DivergentPairedReachable
        state.shift.1
        state.leftCurrent state.rightCurrent →
      ¬ FiniteTerminalSetContact state

theorem terminalCertificate_iff_setCertificate :
    FiniteTerminalNoInteriorOverlapCertificate ↔
      FiniteTerminalSetNoContactCertificate := by
  constructor
  · intro certificate state reachable contact
    exact
      certificate state reachable
        ((finiteTerminalInteriorContact_iff_setContact
          state).mpr contact)
  · intro certificate state reachable contact
    exact
      certificate state reachable
        ((finiteTerminalInteriorContact_iff_setContact
          state).mp contact)

/-- The finite residual-attractor disjointness certificate proves the full
all-depth first-return packing theorem. -/
theorem firstReturnBarycentricPacking_of_terminalSetCertificate
    (certificate : FiniteTerminalSetNoContactCertificate) :
    CAPFWindowFirstReturnTriangleFixedPoint.FirstReturnBarycentricPacking :=
  firstReturnBarycentricPacking_of_terminalCertificate
    (terminalCertificate_iff_setCertificate.mpr certificate)

end

end EEPRH.HatHull.CAPFWindowFiniteTerminalSetCertificate
