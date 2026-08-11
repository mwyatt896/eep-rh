import EEPRH.HatHull.CAPFWindowFiniteTerminalSeparatorCertificate
import EEPRH.HatHull.CAPFWindowFirstDivergentPacking

/-!
# Exact six-support instantiation of the finite terminal separator

The abstract rank/separator schema is instantiated here from the authenticated
six-direction CAP Bellman polyhedra.  A direction is chosen for each member
of the finite terminal carrier.  The only remaining checks are explicit
strict scalar gaps between exact component support bounds and the exact
internal coefficient shift.

All residual first-passage words are handled automatically: the Bellman
inequalities propagate the chosen opposite support bound through every legal
edge, and structural rank induction handles arbitrary word depth.
-/

namespace EEPRH.HatHull.CAPFWindowFiniteTerminalHexCertificate

open Set
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPFWindowTriangleReturnCover
open CAPFWindowFirstReturn
open CAPFWindowFiniteTerminalPacking
open CAPFWindowFiniteTerminalSetCertificate
open CAPFWindowFiniteTerminalSeparatorCertificate
open CAPFWindowFirstDivergentPacking
open CAPRegularHexagonUpperBound
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Hexagonal linear functionals -/

/-- The six authenticated CAP support coordinates as actual linear maps. -/
def capHexSupportLinear
    (direction : Fin 6) :
    CAPProjectionPlane →ₗ[ℝ] ℝ where
  toFun := capHexSupport direction
  map_add' := capHexSupport_add direction
  map_smul' := by
    intro scalar point
    simpa using capHexSupport_smul direction scalar point

@[simp] theorem capHexSupportLinear_apply
    (direction : Fin 6)
    (point : CAPProjectionPlane) :
    capHexSupportLinear direction point =
      capHexSupport direction point :=
  rfl

/-- A finishing first-passage edge places the source triangle above the
opposite-support lower bound of its target component. -/
theorem finish_lower_support
    (node : FiniteTerminalResidualNode)
    (finish : ActiveFirstPassageFinish node.active)
    (direction : Fin 6)
    (point : CAPProjectionPlane)
    (point_mem : point ∈ interior sourceT) :
    -capComponentSupportBound node.active
        (oppositeHexDirection direction) ≤
      capHexSupport direction
        (edgeAffine finish.1 point) := by
  have source_mem :
      point ∈
        capComponentUpperPolyhedron
          (edgeSource finish.1) := by
    rw [finish.2.2]
    exact sourceT_subset_f0ComponentUpperPolyhedron
      (interior_subset point_mem)
  have image_mem :=
    edgeAffine_mem_componentUpperPolyhedron
      finish.1 point source_mem
  have upper :
      capHexSupport (oppositeHexDirection direction)
          (edgeAffine finish.1 point) ≤
        capComponentSupportBound node.active
          (oppositeHexDirection direction) := by
    simpa only [finish.2.1] using
      image_mem (oppositeHexDirection direction)
  rw [capHexSupport_opposite] at upper
  linarith

/-- One non-finishing edge preserves the opposite-support lower bound. -/
theorem step_lower_support
    (node : FiniteTerminalResidualNode)
    (step : ActiveFirstPassageStep node.active)
    (direction : Fin 6)
    (point : CAPProjectionPlane)
    (point_above :
      -capComponentSupportBound
          (edgeSource step.1)
          (oppositeHexDirection direction) ≤
        capHexSupport direction point) :
    -capComponentSupportBound node.active
        (oppositeHexDirection direction) ≤
      capHexSupport direction
        (edgeAffine step.1 point) := by
  have point_upper :
      capHexSupport (oppositeHexDirection direction) point ≤
        capComponentSupportBound
          (edgeSource step.1)
          (oppositeHexDirection direction) := by
    rw [capHexSupport_opposite]
    linarith
  have output_upper :
      capHexSupport (oppositeHexDirection direction)
          (edgeAffine step.1 point) ≤
        capComponentSupportBound node.active
          (oppositeHexDirection direction) := by
    rw [edgeAffine, capHexSupport_add,
      capHexSupport_smul]
    calc
      etaConjReal *
            capHexSupport
              (oppositeHexDirection direction) point +
          capHexSupport
            (oppositeHexDirection direction)
            (edgeInternalTranslation step.1) ≤
        etaConjReal *
            capComponentSupportBound
              (edgeSource step.1)
              (oppositeHexDirection direction) +
          capHexSupport
            (oppositeHexDirection direction)
            (edgeInternalTranslation step.1) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left
              point_upper etaConjReal_pos.le)
            le_rfl
      _ =
        capHexSupport
            (oppositeHexDirection direction)
            (edgeInternalTranslation step.1) +
          etaConjReal *
            capComponentSupportBound
              (edgeSource step.1)
              (oppositeHexDirection direction) := by
          ring
      _ ≤
        capComponentSupportBound
          (edgeTarget step.1)
          (oppositeHexDirection direction) :=
        edge_support_Bellman step.1
          (oppositeHexDirection direction)
      _ =
        capComponentSupportBound node.active
          (oppositeHexDirection direction) := by
          rw [step.2.1]
  rw [capHexSupport_opposite] at output_upper
  linarith

/-! ## The finite scalar-gap table -/

/--
Concrete finite certificate data.

There are finitely many `FiniteTerminalShift`s and three exhausted-side tags,
so `direction` is a finite table with entries in `Fin 6`.  The remaining
fields are strict inequalities between explicit real quadratic expressions.
-/
structure FiniteTerminalHexGapCertificate where
  direction : FiniteTerminalShift → ExhaustedSide → Fin 6
  both_gap :
    ∀ state : FiniteTerminalInterface,
      DivergentPairedReachable
          state.shift.1
          state.leftCurrent state.rightCurrent →
      state.exhausted = .both →
      state.leftCurrent = f0WindowClass →
      state.rightCurrent = f0WindowClass →
      capComponentSupportBound f0WindowClass
          (direction state.shift .both) <
        -capComponentSupportBound f0WindowClass
            (oppositeHexDirection
              (direction state.shift .both)) +
          capHexSupport (direction state.shift .both)
            (capInternalProjection state.shift.1)
  left_gap :
    ∀ state : FiniteTerminalInterface,
      DivergentPairedReachable
          state.shift.1
          state.leftCurrent state.rightCurrent →
      state.exhausted = .left →
      state.leftCurrent = f0WindowClass →
      capComponentSupportBound f0WindowClass
          (direction state.shift .left) <
        -capComponentSupportBound state.rightCurrent
            (oppositeHexDirection
              (direction state.shift .left)) +
          capHexSupport (direction state.shift .left)
            (capInternalProjection state.shift.1)
  right_gap :
    ∀ state : FiniteTerminalInterface,
      DivergentPairedReachable
          state.shift.1
          state.leftCurrent state.rightCurrent →
      state.exhausted = .right →
      state.rightCurrent = f0WindowClass →
      capComponentSupportBound f0WindowClass
          (direction state.shift .right) +
          capHexSupport (direction state.shift .right)
            (capInternalProjection state.shift.1) <
        -capComponentSupportBound state.leftCurrent
          (oppositeHexDirection
            (direction state.shift .right))

/-! ## Conversion to the rank/separator certificate -/

/-- The exact source triangle and its translate are disjoint whenever one
six-support direction has the certified strict gap. -/
theorem sourceT_translate_disjoint_of_hex_gap
    (shift : CAPCoeff)
    (direction : Fin 6)
    (gap :
      capComponentSupportBound f0WindowClass direction <
        -capComponentSupportBound f0WindowClass
            (oppositeHexDirection direction) +
          capHexSupport direction
            (capInternalProjection shift)) :
    Disjoint
      (interior sourceT)
      (internalTranslate shift (interior sourceT)) := by
  rw [Set.disjoint_left]
  intro leftPoint left_mem translated_mem
  rcases translated_mem with
    ⟨rightPoint, right_mem, translated_eq⟩
  have left_upper :=
    sourceT_subset_f0ComponentUpperPolyhedron
      (interior_subset left_mem) direction
  have right_opposite :=
    sourceT_subset_f0ComponentUpperPolyhedron
      (interior_subset right_mem)
      (oppositeHexDirection direction)
  rw [capHexSupport_opposite] at right_opposite
  have translated_lower :
      -capComponentSupportBound f0WindowClass
            (oppositeHexDirection direction) +
          capHexSupport direction
            (capInternalProjection shift) ≤
        capHexSupport direction
          (rightPoint + capInternalProjection shift) := by
    rw [capHexSupport_add]
    linarith
  change
    rightPoint + capInternalProjection shift =
      leftPoint at translated_eq
  rw [translated_eq] at translated_lower
  linarith

/-- Every finite hex-gap table canonically supplies all normals, cutoffs,
edge-invariance checks, and terminal separation checks of the abstract
rank/separator schema. -/
def rankSeparatorCertificate_of_hexGap
    (hex : FiniteTerminalHexGapCertificate) :
    FiniteTerminalRankSeparatorCertificate where
  normal node :=
    capHexSupportLinear
      (hex.direction node.shift
        (match node.side with
         | .left => .left
         | .right => .right))
  cutoff node :=
    -capComponentSupportBound node.active
      (oppositeHexDirection
        (hex.direction node.shift
          (match node.side with
           | .left => .left
           | .right => .right)))
  finish_above node finish point point_mem := by
    exact finish_lower_support node finish
      (hex.direction node.shift
        (match node.side with
         | .left => .left
         | .right => .right))
      point point_mem
  step_above node step point point_above := by
    exact step_lower_support node step
      (hex.direction node.shift
        (match node.side with
         | .left => .left
         | .right => .right))
      point point_above
  both_no_contact state reachable exhausted left_f0 right_f0 := by
    exact sourceT_translate_disjoint_of_hex_gap
      state.shift.1 (hex.direction state.shift .both)
      (hex.both_gap state reachable exhausted left_f0 right_f0)
  left_source_below state reachable exhausted left_f0
      point point_mem := by
    have source_upper :=
      sourceT_subset_f0ComponentUpperPolyhedron
        (interior_subset point_mem)
        (hex.direction state.shift .left)
    have gap :=
      hex.left_gap state reachable exhausted left_f0
    change
      capHexSupport (hex.direction state.shift .left) point <
        -capComponentSupportBound state.rightCurrent
            (oppositeHexDirection
              (hex.direction state.shift .left)) +
          capHexSupport (hex.direction state.shift .left)
            (capInternalProjection state.shift.1)
    linarith
  right_source_below state reachable exhausted right_f0
      point point_mem := by
    have source_upper :=
      sourceT_subset_f0ComponentUpperPolyhedron
        (interior_subset point_mem)
        (hex.direction state.shift .right)
    have gap :=
      hex.right_gap state reachable exhausted right_f0
    change
      capHexSupport (hex.direction state.shift .right)
          (point + capInternalProjection state.shift.1) <
        -capComponentSupportBound state.leftCurrent
          (oppositeHexDirection
            (hex.direction state.shift .right))
    rw [capHexSupport_add]
    linarith

/-- The finite scalar hex-gap table proves the exact terminal set
certificate. -/
theorem terminalSetCertificate_of_hexGap
    (hex : FiniteTerminalHexGapCertificate) :
    FiniteTerminalSetNoContactCertificate :=
  terminalSetCertificate_of_rankSeparator
    (rankSeparatorCertificate_of_hexGap hex)

/-- End-to-end all-depth packing consequence of the finite scalar table. -/
theorem firstReturnBarycentricPacking_of_hexGap
    (hex : FiniteTerminalHexGapCertificate) :
    CAPFWindowFirstReturnTriangleFixedPoint.FirstReturnBarycentricPacking :=
  firstReturnBarycentricPacking_of_rankSeparator
    (rankSeparatorCertificate_of_hexGap hex)

end

end EEPRH.HatHull.CAPFWindowFiniteTerminalHexCertificate
