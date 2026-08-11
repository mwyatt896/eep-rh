import EEPRH.HatHull.CAPFWindowFirstPassageOffDiagonalCertificate

/-!
# Six single support directions do not separate every stopped state

Removing only the diagonal `zero/F0/F0/both` state does not make the
ambient terminal carrier support a six-direction gap table.  More sharply,
the one-sided zero-shift witness exhibited below is reached by a genuine
one-edge stopped first-passage divergence.  It has no valid direction among
the six authenticated CAP support functionals.

This is therefore an exact obstruction both to
`OffZeroBothTerminalHexGapTableCertificate` and to the current
reachability-pruned `FirstPassageTerminalHexGapTableCertificate`.  It does
not prove geometric overlap: it proves that a single half-space chosen from
the six coarse component supports is insufficient.  A sharper polyhedral or
state-refined separator is required.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageOffDiagonalCertificateObstruction

open MetaTile
open CAPReturnFourierModule
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPDensityAlgebra
open CAPFWindowFirstReturn
open CAPFWindowFiniteTerminalPacking
open CAPFWindowFiniteTerminalHexTable
open CAPFWindowFirstPassageTerminalPacking
open CAPFWindowFirstPassageTerminalHexTable
open CAPFWindowFirstPassageOffDiagonalCertificate
open CAPFWindowFirstDivergentPacking
open CAPRegularHexagonUpperBound
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-- A concrete ambient one-sided terminal state at zero shift. -/
def zeroHOneRightTerminalState : FiniteTerminalInterface where
  shift := zeroFiniteTerminalShift
  leftCurrent := (H, 1)
  rightCurrent := f0WindowClass
  exhausted := .right

/-- The `H¹` occurrence in slot two. -/
def hOneZeroShiftEdge : CAPWindowEdge :=
  ⟨(H, 1), ⟨2, by decide⟩⟩

/-- The `F⁰` occurrence in slot one. -/
def fZeroZeroShiftEdge : CAPWindowEdge :=
  ⟨(F, 0), ⟨1, by decide⟩⟩

/-- The two distinct occurrences have the same child colour. -/
theorem zeroShiftEdges_sameTarget :
    edgeTarget hOneZeroShiftEdge =
      edgeTarget fZeroZeroShiftEdge := by
  native_decide

/-- The two source occurrences are genuinely distinct. -/
theorem zeroShiftEdges_ne :
    hOneZeroShiftEdge ≠ fZeroZeroShiftEdge := by
  native_decide

/-- Their exact integral CAP digits agree. -/
theorem zeroShiftEdges_sameCoefficient :
    edgeCoefficientTranslation hOneZeroShiftEdge =
      edgeCoefficientTranslation fZeroZeroShiftEdge := by
  native_decide

/-- Their first divergent carry is exactly zero. -/
theorem zeroShiftEdges_descend_zero :
    descendShift 0 hOneZeroShiftEdge fZeroZeroShiftEdge = 0 := by
  native_decide

/-- Consequently the one-edge divergent descent reaches zero shift with
current colours `H¹` and `F⁰`. -/
theorem zeroHOneFZero_firstPassageReachable :
    FirstPassageDivergentReachable 0 (H, 1) f0WindowClass := by
  have reachable :=
    FirstPassageDivergentReachable.first
      hOneZeroShiftEdge fZeroZeroShiftEdge
      zeroShiftEdges_sameTarget zeroShiftEdges_ne
  rw [zeroShiftEdges_descend_zero] at reachable
  simpa [hOneZeroShiftEdge, fZeroZeroShiftEdge, edgeSource,
    f0WindowClass] using reachable

/-- The witness is not the single diagonal state removed by the proposed
off-zero table. -/
theorem zeroHOneRightTerminalState_not_diagonal :
    ¬ IsZeroBothF0TerminalState zeroHOneRightTerminalState := by
  simp [IsZeroBothF0TerminalState, zeroHOneRightTerminalState]

/-- No authenticated hex direction separates the witness state. -/
theorem zeroHOneRightTerminalState_no_hexGap
    (direction : Fin 6) :
    ¬ TerminalHexGapWith direction zeroHOneRightTerminalState := by
  intro gap
  have hphi := capPhiReal_pos
  have hphiRelation := capPhiReal_relation
  have hsqrtThree : 0 < Real.sqrt 3 := by positivity
  fin_cases direction <;>
    norm_num [TerminalHexGapWith,
      zeroHOneRightTerminalState,
      zeroFiniteTerminalShift,
      f0WindowClass,
      capComponentSupportBound,
      capReferenceSupportValue,
      referenceSupportDirection,
      oppositeHexDirection,
      capHexSupport] at gap <;>
    nlinarith

/-- Therefore the ambient table obtained by deleting only the diagonal
zero state has no inhabitant. -/
theorem no_offZeroBothTerminalHexGapTableCertificate :
    ¬ Nonempty OffZeroBothTerminalHexGapTableCertificate := by
  rintro ⟨table⟩
  have gap := table.gap_at zeroHOneRightTerminalState
    zeroHOneRightTerminalState_not_diagonal
  exact zeroHOneRightTerminalState_no_hexGap
    (table.direction zeroFiniteTerminalShift .right) gap

/-- The obstruction is not an artefact of the ambient cover: the witness is
an actual stopped first-passage state.  Therefore the existing exact
reachability-pruned six-support table is also uninhabited. -/
theorem no_firstPassageTerminalHexGapTableCertificate :
    ¬ Nonempty FirstPassageTerminalHexGapTableCertificate := by
  rintro ⟨table⟩
  have reachable :
      FirstPassageDivergentReachable
        zeroHOneRightTerminalState.shift.1
        zeroHOneRightTerminalState.leftCurrent
        zeroHOneRightTerminalState.rightCurrent := by
    simpa [zeroHOneRightTerminalState,
      zeroFiniteTerminalShift] using
      zeroHOneFZero_firstPassageReachable
  have membership := table.cover.complete
    zeroHOneRightTerminalState reachable
  have gap := table.gap_at zeroHOneRightTerminalState membership
  exact zeroHOneRightTerminalState_no_hexGap
    (table.direction zeroFiniteTerminalShift .right) gap

end

end EEPRH.HatHull.CAPFWindowFirstPassageOffDiagonalCertificateObstruction
