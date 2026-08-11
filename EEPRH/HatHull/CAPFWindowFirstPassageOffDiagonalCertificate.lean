import EEPRH.HatHull.CAPFWindowFirstPassageCodeInjectivity
import EEPRH.HatHull.CAPFWindowFirstPassageCertificateConsequences

/-!
# Splitting the sharp terminal theorem into two independent certificates

The universal terminal hex table fails for one exact reason: it contains the
diagonal state with zero shift, two `F0` colours, and both paths exhausted.
The stopped first-passage relation reaches that state exactly when two
genuinely divergent finite Hat occurrence paths have the same integral code.

This file separates the final proof into:

1. finite-word code injectivity on the stopped first-passage language; and
2. a finite six-direction support table on every ambient terminal state
   except the single diagonal zero state.

The first certificate removes the exceptional state from exact reachability.
The second certificate then supplies every remaining strict terminal gap.
Their composition gives the complete downstream packing and model-set
consequences without a depth cutoff or a sampled geometric claim.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageOffDiagonalCertificate

open CAPFWindowFiniteTerminalPacking
open CAPFWindowFiniteTerminalHexTable
open CAPFWindowFirstReturn
open CAPFWindowFirstPassageTerminalPacking
open CAPFWindowFirstPassageTerminalHexTable
open CAPFWindowFirstPassageCodeInjectivity
open CAPFWindowFirstPassageCertificateConsequences
open CAPFWindowTerminalCertificateConsequences
open CAPFWindowModelSetConsequences

noncomputable section

/-! ## The unique ambient obstruction -/

/-- The explicit diagonal zero-state predicate, independent of proof fields
inside the finite shift subtype. -/
def IsZeroBothF0TerminalState
    (state : FiniteTerminalInterface) : Prop :=
  state.shift.1 = 0 ∧
    state.leftCurrent = f0WindowClass ∧
    state.rightCurrent = f0WindowClass ∧
    state.exhausted = .both

/--
The exceptional predicate names exactly the single concrete ambient state
already isolated by the universal-table obstruction.
-/
theorem isZeroBothF0TerminalState_iff_eq
    (state : FiniteTerminalInterface) :
    IsZeroBothF0TerminalState state ↔
      state = zeroBothF0TerminalState := by
  constructor
  · rintro ⟨shift_zero, left_f0, right_f0, exhausted_both⟩
    rcases state with ⟨shift, leftCurrent, rightCurrent, exhausted⟩
    have shift_eq : shift = zeroFiniteTerminalShift :=
      Subtype.ext shift_zero
    change leftCurrent = f0WindowClass at left_f0
    change rightCurrent = f0WindowClass at right_f0
    change exhausted = .both at exhausted_both
    subst shift
    subst leftCurrent
    subst rightCurrent
    subst exhausted
    rfl
  · rintro rfl
    simp [IsZeroBothF0TerminalState,
      zeroBothF0TerminalState, zeroFiniteTerminalShift]

/--
A finite support table on the whole ambient terminal carrier with only the
known diagonal zero state removed.

The direction still depends only on the finite shift and exhausted-side tag,
so it is compatible with the residual Bellman induction.
-/
structure OffZeroBothTerminalHexGapTableCertificate where
  direction : FiniteTerminalShift → ExhaustedSide → Fin 6
  gap_at :
    ∀ state : FiniteTerminalInterface,
      ¬ IsZeroBothF0TerminalState state →
        TerminalHexGapAt direction state

/--
Equivalent constructor phrased as a table on every concrete terminal state
except `zeroBothF0TerminalState`.
-/
def OffZeroBothTerminalHexGapTableCertificate.ofStateNe
    (direction : FiniteTerminalShift → ExhaustedSide → Fin 6)
    (gap_at :
      ∀ state : FiniteTerminalInterface,
        state ≠ zeroBothF0TerminalState →
          TerminalHexGapAt direction state) :
    OffZeroBothTerminalHexGapTableCertificate where
  direction := direction
  gap_at := by
    intro state notZero
    exact gap_at state fun stateEq =>
      notZero
        ((isZeroBothF0TerminalState_iff_eq state).2 stateEq)

/-! ## Code injectivity removes the exceptional state -/

theorem not_zeroBothF0_of_reachable
    (collisionFree : FirstPassageZeroCollisionFree)
    (state : FiniteTerminalInterface)
    (reachable :
      FirstPassageDivergentReachable
        state.shift.1 state.leftCurrent state.rightCurrent) :
    ¬ IsZeroBothF0TerminalState state := by
  rintro ⟨shift_zero, left_f0, right_f0, exhausted_both⟩
  apply collisionFree
  simpa [shift_zero, left_f0, right_f0] using reachable

/-- The two independent certificates construct the exact sharp table. -/
def firstPassageHexGapTable_of_offZeroBoth
    (collisionFree : FirstPassageZeroCollisionFree)
    (table : OffZeroBothTerminalHexGapTableCertificate) :
    FirstPassageTerminalHexGapTableCertificate :=
  FirstPassageTerminalHexGapTableCertificate.ofExact
    table.direction
    (fun state reachable =>
      table.gap_at state
        (not_zeroBothF0_of_reachable
          collisionFree state reachable))

/-- Integral finite-word code injectivity is the direct algebraic premise
needed to remove the exceptional state. -/
def firstPassageHexGapTable_of_codeInjective
    (injective : FirstPassageFiniteWordCodeInjective)
    (table : OffZeroBothTerminalHexGapTableCertificate) :
    FirstPassageTerminalHexGapTableCertificate :=
  firstPassageHexGapTable_of_offZeroBoth
    (firstPassageZeroCollisionFree_of_finiteWordCodeInjective injective)
    table

/-! ## Complete downstream consequence -/

/--
Finite-word code injectivity plus the off-diagonal finite support table gives
the entire already-formalized geometric chain:

* all-depth first-return barycentric packing;
* literal source-triangle fill;
* exact source-window volume normalization;
* a positive-radius ball in the total CAP window;
* relative density, syndeticity, and the Delone property.
-/
def consequences_of_codeInjective_and_offZeroBothTable
    (injective : FirstPassageFiniteWordCodeInjective)
    (table : OffZeroBothTerminalHexGapTableCertificate) :
    TerminalCertificateConsequences :=
  firstPassageHexGapTableConsequences
    (firstPassageHexGapTable_of_codeInjective injective table)

end

end EEPRH.HatHull.CAPFWindowFirstPassageOffDiagonalCertificate
