import EEPRH.HatHull.CAPFWindowFirstPassageTriangleBadStateTable
import EEPRH.HatHull.CAPFWindowFirstPassageTriangleGapCertificate

/-!
# Symbolic integration of the exact triangle-gap table

This module is the proof-theoretic boundary between the executable reverse
bad-state computation and the real support certificate.

The table module supplies an exact Boolean comparison in `ℤ[eta_-]`.  Here we
prove, without native evaluation, that every accepted Boolean comparison is a
genuine separation in one of the three source-triangle normals.  We then show
that any finite coverage theorem for the stopped reachable states produces
`FirstPassageTerminalTriangleGapCertificate`, and hence the all-depth packing
theorem.

Native computation is intentionally absent from this file.  A later table
theorem may discharge only the finite `triangleGapExactBool = true` premise;
all conversion to real geometry and all-depth packing remains symbolic.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageTriangleBadStateIntegration

open MetaTile
open CAPReturnFourierModule
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPFWindowFirstReturn
open CAPFWindowTriangleUpperBound
open CAPFWindowFirstPassageTerminalPacking
open CAPFWindowFiniteTerminalPacking
open CAPFWindowFirstPassageCarryCertificate
open CAPFWindowFirstPassageTriangleLowerBound
open CAPFWindowFirstPassageTriangleGapCertificate
open CAPFWindowFirstPassageTriangleBadStateTable
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Exact-pair values agree with the real support ledgers -/

/-- The executable upper pair is exactly the doubled real upper support after
multiplication by the common positive `sqrt 3` factor. -/
theorem sqrt_three_mul_componentUpperPair_eq
    (state : CAPWindowClass)
    (direction : Fin 3) :
    Real.sqrt 3 * etaPairReal (componentUpperPair state direction) =
      2 * f0TriangleComponentSupportBound state direction := by
  rcases state with ⟨kind, orientation⟩
  cases kind <;>
    fin_cases orientation <;>
    fin_cases direction <;>
    simp [componentUpperPair, referenceUpperPair,
      f0TriangleComponentSupportBound,
      f0TriangleReferenceSupportValue,
      f0TriangleReferenceDirection,
      etaPairReal, etaPairTwice, etaConjLinear] <;>
    ring

/-- The executable stopped lower pair is exactly the doubled real first-
passage lower support. -/
theorem sqrt_three_mul_componentLowerPair_eq
    (state : CAPWindowClass)
    (direction : Fin 3) :
    Real.sqrt 3 * etaPairReal (componentLowerPair state direction) =
      2 * f0FirstPassageLowerBound state direction := by
  rcases state with ⟨kind, orientation⟩
  cases kind <;>
    fin_cases orientation <;>
    fin_cases direction <;>
    simp [componentLowerPair, referenceLowerPair,
      f0FirstPassageLowerBound,
      f0FirstPassageReferenceLowerValue,
      f0TriangleReferenceDirection,
      etaPairReal, etaPairTwice, etaConjLinear] <;>
    ring

/-- The executable source lower pair is exactly the doubled real source
triangle lower support. -/
theorem sqrt_three_mul_doubledSourceLowerPair_eq
    (direction : Fin 3) :
    Real.sqrt 3 * etaPairReal (doubledSourceLowerPair direction) =
      2 * f0SourceTriangleLowerBound direction := by
  fin_cases direction <;>
    simp [doubledSourceLowerPair, sourceLowerPair,
      f0SourceTriangleLowerBound,
      etaPairReal, etaPairTwice, etaConjLinear] <;>
    ring

/-- Scaling an exact accepted comparison by the positive common factor
preserves its order. -/
theorem scaled_etaPairLEExact_sound
    (left right : EtaPair)
    (certified : etaPairLEExact left right = true) :
    Real.sqrt 3 * etaPairReal left ≤
      Real.sqrt 3 * etaPairReal right := by
  exact mul_le_mul_of_nonneg_left
    (etaPairLEExact_iff left right |>.mp certified)
    (Real.sqrt_nonneg 3)

/-! ## Exact Boolean predicate soundness -/

/-- Render a finite stopped terminal state in the contact-state carrier used
by the executable predicate.  The exhausted-side tag is intentionally not
part of the Boolean state; it is used only when selecting the semantic
terminal clause below. -/
def terminalContactState
    (state : FiniteTerminalInterface) : CAPWindowContactState :=
  carryState state.shift.1 state.leftCurrent state.rightCurrent

/-- The exact Boolean comparison is sound for a terminal state in any fixed
native direction. -/
theorem terminalTriangleGapAt_of_exactBool
    (state : FiniteTerminalInterface)
    (direction : Fin 3)
    (certified :
      triangleGapAtExactBool (terminalContactState state) direction = true) :
    TerminalTriangleGapAt (fun _ => direction) state := by
  rcases state with ⟨shift, left, right, exhausted⟩
  simp only [TerminalTriangleGapAt]
  cases exhausted with
  | both =>
      intro left_f0 right_f0
      subst left
      subst right
      simp only [terminalContactState, carryState,
        triangleGapAtExactBool, true_and, if_pos] at certified
      rw [Bool.or_eq_true, etaPairLEExact_iff,
        etaPairLEExact_iff] at certified
      rcases certified with certified | certified
      · left
        have scaled := mul_le_mul_of_nonneg_left certified
          (Real.sqrt_nonneg 3)
        simp only [etaPairReal_add, mul_add] at scaled
        rw [sqrt_three_mul_componentUpperPair_eq,
          sqrt_three_mul_doubledSourceLowerPair_eq,
          ← twice_triangleSupport_internalProjection_eq] at scaled
        dsimp [terminalShiftTriangleSupport]
        linarith
      · right
        have scaled := mul_le_mul_of_nonneg_left certified
          (Real.sqrt_nonneg 3)
        simp only [etaPairReal_add, mul_add] at scaled
        rw [sqrt_three_mul_componentUpperPair_eq,
          sqrt_three_mul_doubledSourceLowerPair_eq,
          ← twice_triangleSupport_internalProjection_eq] at scaled
        dsimp [terminalShiftTriangleSupport]
        linarith
  | left =>
      intro left_f0
      subst left
      by_cases right_f0 : right = f0WindowClass
      · subst right
        simp only [terminalContactState, carryState,
          triangleGapAtExactBool, true_and, if_pos] at certified
        rw [Bool.or_eq_true, etaPairLEExact_iff,
          etaPairLEExact_iff] at certified
        rcases certified with certified | certified
        · left
          have scaled := mul_le_mul_of_nonneg_left certified
            (Real.sqrt_nonneg 3)
          simp only [etaPairReal_add, mul_add] at scaled
          rw [sqrt_three_mul_componentUpperPair_eq,
            sqrt_three_mul_doubledSourceLowerPair_eq,
            ← twice_triangleSupport_internalProjection_eq] at scaled
          have lower_eq :
              f0FirstPassageLowerBound f0WindowClass direction =
                f0SourceTriangleLowerBound direction := by
            fin_cases direction <;>
              simp [f0FirstPassageLowerBound,
                f0FirstPassageReferenceLowerValue,
                f0SourceTriangleLowerBound,
                f0TriangleReferenceDirection]
          rw [lower_eq]
          dsimp [terminalShiftTriangleSupport]
          linarith
        · right
          have scaled := mul_le_mul_of_nonneg_left certified
            (Real.sqrt_nonneg 3)
          simp only [etaPairReal_add, mul_add] at scaled
          rw [sqrt_three_mul_componentUpperPair_eq,
            sqrt_three_mul_doubledSourceLowerPair_eq,
            ← twice_triangleSupport_internalProjection_eq] at scaled
          dsimp [terminalShiftTriangleSupport]
          linarith
      · simp only [terminalContactState, carryState,
          triangleGapAtExactBool, if_pos,
          right_f0, and_false, if_false] at certified
        rw [Bool.or_eq_true, etaPairLEExact_iff,
          etaPairLEExact_iff] at certified
        rcases certified with certified | certified
        · left
          have scaled := mul_le_mul_of_nonneg_left certified
            (Real.sqrt_nonneg 3)
          simp only [etaPairReal_add, mul_add] at scaled
          rw [sqrt_three_mul_componentUpperPair_eq,
            sqrt_three_mul_componentLowerPair_eq,
            ← twice_triangleSupport_internalProjection_eq] at scaled
          dsimp [terminalShiftTriangleSupport]
          linarith
        · right
          have scaled := mul_le_mul_of_nonneg_left certified
            (Real.sqrt_nonneg 3)
          simp only [etaPairReal_add, mul_add] at scaled
          rw [sqrt_three_mul_componentUpperPair_eq,
            sqrt_three_mul_doubledSourceLowerPair_eq,
            ← twice_triangleSupport_internalProjection_eq] at scaled
          dsimp [terminalShiftTriangleSupport]
          linarith
  | right =>
      intro right_f0
      subst right
      by_cases left_f0 : left = f0WindowClass
      · subst left
        simp only [terminalContactState, carryState,
          triangleGapAtExactBool, true_and, if_pos] at certified
        rw [Bool.or_eq_true, etaPairLEExact_iff,
          etaPairLEExact_iff] at certified
        rcases certified with certified | certified
        · left
          have scaled := mul_le_mul_of_nonneg_left certified
            (Real.sqrt_nonneg 3)
          simp only [etaPairReal_add, mul_add] at scaled
          rw [sqrt_three_mul_componentUpperPair_eq,
            sqrt_three_mul_doubledSourceLowerPair_eq,
            ← twice_triangleSupport_internalProjection_eq] at scaled
          dsimp [terminalShiftTriangleSupport]
          linarith
        · right
          have scaled := mul_le_mul_of_nonneg_left certified
            (Real.sqrt_nonneg 3)
          simp only [etaPairReal_add, mul_add] at scaled
          rw [sqrt_three_mul_componentUpperPair_eq,
            sqrt_three_mul_doubledSourceLowerPair_eq,
            ← twice_triangleSupport_internalProjection_eq] at scaled
          have lower_eq :
              f0FirstPassageLowerBound f0WindowClass direction =
                f0SourceTriangleLowerBound direction := by
            fin_cases direction <;>
              simp [f0FirstPassageLowerBound,
                f0FirstPassageReferenceLowerValue,
                f0SourceTriangleLowerBound,
                f0TriangleReferenceDirection]
          rw [lower_eq]
          dsimp [terminalShiftTriangleSupport]
          linarith
      · simp only [terminalContactState, carryState,
          triangleGapAtExactBool, left_f0, false_and,
          if_false, if_pos] at certified
        rw [Bool.or_eq_true, etaPairLEExact_iff,
          etaPairLEExact_iff] at certified
        rcases certified with certified | certified
        · left
          have scaled := mul_le_mul_of_nonneg_left certified
            (Real.sqrt_nonneg 3)
          simp only [etaPairReal_add, mul_add] at scaled
          rw [sqrt_three_mul_componentUpperPair_eq,
            sqrt_three_mul_doubledSourceLowerPair_eq,
            ← twice_triangleSupport_internalProjection_eq] at scaled
          dsimp [terminalShiftTriangleSupport]
          linarith
        · right
          have scaled := mul_le_mul_of_nonneg_left certified
            (Real.sqrt_nonneg 3)
          simp only [etaPairReal_add, mul_add] at scaled
          rw [sqrt_three_mul_componentUpperPair_eq,
            sqrt_three_mul_componentLowerPair_eq,
            ← twice_triangleSupport_internalProjection_eq] at scaled
          dsimp [terminalShiftTriangleSupport]
          linarith

/-- The exact direction selector converts a successful three-way Boolean
test into the semantic real triangle gap. -/
theorem terminalTriangleGapAt_of_exactGap
    (state : FiniteTerminalInterface)
    (certified : triangleGapExactBool (terminalContactState state) = true) :
    TerminalTriangleGapAt
      (fun terminal =>
        triangleGapExactDirection (terminalContactState terminal)) state := by
  apply terminalTriangleGapAt_of_exactBool state
    (triangleGapExactDirection (terminalContactState state))
  exact triangleGapAtExactBool_of_triangleGapExactBool
    (terminalContactState state) certified

/-! ## Abstract finite coverage implies the all-depth certificate -/

/-- Exact Boolean coverage only in the terminal configurations selected by
the independent exhausted-side tag.  `FiniteTerminalInterface.exhausted`
does not itself enforce these equalities, so asking for unconditional Boolean
coverage would be strictly stronger than the geometric certificate needs. -/
def TerminalExactTriangleGapCoverage
    (state : FiniteTerminalInterface) : Prop :=
  match state.exhausted with
  | .both =>
      state.leftCurrent = f0WindowClass →
      state.rightCurrent = f0WindowClass →
        triangleGapExactBool (terminalContactState state) = true
  | .left =>
      state.leftCurrent = f0WindowClass →
        triangleGapExactBool (terminalContactState state) = true
  | .right =>
      state.rightCurrent = f0WindowClass →
        triangleGapExactBool (terminalContactState state) = true

/-- The exact terminal-only finite coverage interface. -/
def ExactTerminalTriangleGapCoverage : Prop :=
  ∀ state : FiniteTerminalInterface,
    FirstPassageDivergentReachable
        state.shift.1 state.leftCurrent state.rightCurrent →
      TerminalExactTriangleGapCoverage state

/-- Terminal-only exact Boolean coverage is sufficient for the semantic
triangle-gap certificate. -/
def firstPassageTerminalTriangleGapCertificateOfTerminalCoverage
    (coverage : ExactTerminalTriangleGapCoverage) :
    FirstPassageTerminalTriangleGapCertificate where
  direction := fun state =>
    triangleGapExactDirection (terminalContactState state)
  gap_at := by
    intro state reachable
    have covered := coverage state reachable
    rcases state with ⟨shift, left, right, exhausted⟩
    cases exhausted with
    | both =>
        intro left_f0 right_f0
        have exactGap :
            triangleGapExactBool
                (terminalContactState
                  ⟨shift, left, right, .both⟩) = true :=
          covered left_f0 right_f0
        have semantic :=
          terminalTriangleGapAt_of_exactGap
            ⟨shift, left, right, .both⟩ exactGap
        exact semantic left_f0 right_f0
    | left =>
        intro left_f0
        have exactGap :
            triangleGapExactBool
                (terminalContactState
                  ⟨shift, left, right, .left⟩) = true :=
          covered left_f0
        have semantic :=
          terminalTriangleGapAt_of_exactGap
            ⟨shift, left, right, .left⟩ exactGap
        exact semantic left_f0
    | right =>
        intro right_f0
        have exactGap :
            triangleGapExactBool
                (terminalContactState
                  ⟨shift, left, right, .right⟩) = true :=
          covered right_f0
        have semantic :=
          terminalTriangleGapAt_of_exactGap
            ⟨shift, left, right, .right⟩ exactGap
        exact semantic right_f0

/-- End-to-end all-depth packing from terminal-only finite coverage. -/
theorem firstReturnBarycentricPackingOfTerminalCoverage
    (coverage : ExactTerminalTriangleGapCoverage) :
    CAPFWindowFirstReturnTriangleFixedPoint.FirstReturnBarycentricPacking :=
  firstReturnBarycentricPacking_of_triangleGap
    (firstPassageTerminalTriangleGapCertificateOfTerminalCoverage coverage)

/-- A finite coverage theorem for the exact executable predicate is the sole
input expected from native evaluation.  The construction itself is purely
symbolic and does not inspect how `coverage` was proved. -/
def firstPassageTerminalTriangleGapCertificateOfExactCoverage
    (coverage :
      ∀ state : FiniteTerminalInterface,
        FirstPassageDivergentReachable
            state.shift.1 state.leftCurrent state.rightCurrent →
          triangleGapExactBool (terminalContactState state) = true) :
    FirstPassageTerminalTriangleGapCertificate where
  direction := fun state =>
    triangleGapExactDirection (terminalContactState state)
  gap_at := by
    intro state reachable
    exact terminalTriangleGapAt_of_exactGap state
      (coverage state reachable)

/-- End-to-end all-depth packing from an exact finite Boolean coverage
theorem.  If `coverage` is later supplied by `native_decide`, that assumption
is confined to this one argument; the geometric consequence is kernel-checked
from it. -/
theorem firstReturnBarycentricPackingOfExactCoverage
    (coverage :
      ∀ state : FiniteTerminalInterface,
        FirstPassageDivergentReachable
            state.shift.1 state.leftCurrent state.rightCurrent →
          triangleGapExactBool (terminalContactState state) = true) :
    CAPFWindowFirstReturnTriangleFixedPoint.FirstReturnBarycentricPacking :=
  firstReturnBarycentricPacking_of_triangleGap
    (firstPassageTerminalTriangleGapCertificateOfExactCoverage coverage)

end

end EEPRH.HatHull.CAPFWindowFirstPassageTriangleBadStateIntegration
