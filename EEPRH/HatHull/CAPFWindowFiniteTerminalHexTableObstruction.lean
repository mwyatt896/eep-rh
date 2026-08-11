import EEPRH.HatHull.CAPFWindowFiniteTerminalHexTable

/-!
# The universal terminal hex table is too coarse

The ambient finite terminal carrier contains states which are supported by a
closed triangle contact but are not known to be reachable after a genuine
first-edge divergence.  In particular it contains the zero-shift
source/source state.  The two source triangles in that state coincide, so no
strict six-support gap can separate them.

This gives an exact obstruction to filling the canonical `univ` table from
the authenticated six-direction Bellman bounds.  A successful terminal
certificate must first construct a sharper cover containing only genuinely
divergent reachable states (or use a non-strict boundary-aware terminal
certificate).  Finiteness of the ambient subtype alone is not enough.
-/

namespace EEPRH.HatHull.CAPFWindowFiniteTerminalHexTableObstruction

open Set
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPDensityAlgebra
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPFWindowTriangleVertices
open CAPFWindowTriangleReturnCover
open CAPFWindowFirstReturn
open CAPFWindowSynchronousContactFinite
open CAPFWindowAsynchronousContactFinite
open CAPFWindowFiniteTerminalPacking
open CAPFWindowFirstDivergentPacking
open CAPFWindowFiniteTerminalHexCertificate
open CAPFWindowFiniteTerminalHexTable
open CAPRegularHexagonUpperBound
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-- Zero is in the ambient finite terminal-shift carrier: two identical
depth-zero source triangles give the required closed contact witness. -/
def zeroFiniteTerminalShift : FiniteTerminalShift :=
  ⟨0, by
    refine ⟨SynchronouslyReachableShift.zero, ?_⟩
    refine ⟨0, 0,
      f0WindowClass, f0WindowClass,
      f0WindowClass, f0WindowClass,
      .nil f0WindowClass, .nil f0WindowClass, ?_⟩
    refine ⟨leftVertex, ?_, leftVertex, ?_, ?_⟩
    · exact f0K_subset_sourceT leftVertex_mem
    · exact f0K_subset_sourceT leftVertex_mem
    · simp⟩

/-- The ambient source/source state at zero shift.  It is intentionally not
claimed to be divergently reachable. -/
def zeroBothTerminalState : FiniteTerminalInterface :=
  { shift := zeroFiniteTerminalShift
    leftCurrent := f0WindowClass
    rightCurrent := f0WindowClass
    exhausted := .both }

/-- For the F0 Bellman support ledger, no direction strictly separates the
source carrier from itself at zero translation. -/
theorem not_f0_zero_strict_hex_gap
    (direction : Fin 6) :
    ¬ capComponentSupportBound f0WindowClass direction <
        -capComponentSupportBound f0WindowClass
            (oppositeHexDirection direction) +
          capHexSupport direction
            (capInternalProjection (0 : CAPCoeff)) := by
  have hsqrtPos : 0 < Real.sqrt 3 :=
    Real.sqrt_pos.2 (by norm_num)
  have hphiPos : 0 < capPhiReal := capPhiReal_pos
  have hphiLtTwo : capPhiReal < 2 := capPhiReal_lt_two
  fin_cases direction <;>
    simp [capComponentSupportBound,
      capReferenceSupportValue,
      referenceSupportDirection,
      oppositeHexDirection,
      capHexSupport] <;>
    nlinarith

/-- The zero source/source state defeats every six-direction table. -/
theorem not_terminalHexGapAt_zeroBoth
    (direction :
      FiniteTerminalShift → ExhaustedSide → Fin 6) :
    ¬ TerminalHexGapAt direction zeroBothTerminalState := by
  intro gap
  have strictGap := gap rfl rfl
  exact
    not_f0_zero_strict_hex_gap
      (direction zeroFiniteTerminalShift .both) strictGap

/-- There is no direction table satisfying the terminal hex predicate on the
entire ambient finite terminal carrier. -/
theorem not_exists_universalTerminalHexGapDirection :
    ¬ ∃ direction :
        FiniteTerminalShift → ExhaustedSide → Fin 6,
      ∀ state : FiniteTerminalInterface,
        TerminalHexGapAt direction state := by
  rintro ⟨direction, gapAt⟩
  exact not_terminalHexGapAt_zeroBoth direction
    (gapAt zeroBothTerminalState)

/-- Consequently no symbolic hex-gap certificate whose cover is literally
`univ` can exist.  Exact divergent reachability must be used to prune it. -/
theorem not_exists_hexGapTable_with_universal_cover :
    ¬ ∃ table : FiniteTerminalHexGapTableCertificate,
      table.cover.states = Finset.univ := by
  rintro ⟨table, coverEq⟩
  have zeroMem : zeroBothTerminalState ∈ table.cover.states := by
    rw [coverEq]
    simp
  exact not_terminalHexGapAt_zeroBoth table.direction
    (table.gap_at zeroBothTerminalState zeroMem)

end

end EEPRH.HatHull.CAPFWindowFiniteTerminalHexTableObstruction
