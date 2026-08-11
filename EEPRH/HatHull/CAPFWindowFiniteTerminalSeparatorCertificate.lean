import EEPRH.HatHull.CAPFWindowFiniteTerminalSetCertificate

/-!
# A finite separator schema for terminal first-passage languages

The terminal interface is finite, but a one-sided terminal state denotes all
finite first-passage words from one active Hat component.  This file removes
that last word quantifier from the *certificate data*.

The residual language is a finite-state graph.  A certificate assigns one
affine half-space separator to each finite state and checks only:

* every finishing occurrence edge enters the certified half-space;
* every non-finishing occurrence edge preserves the certified half-space;
* the exhausted source triangle lies strictly on the opposite side; and
* the finite source/source terminal cases are disjoint.

Structural induction on the first-passage rank then proves the separator for
every word, including arbitrarily long words and cycles in the component
graph.  Thus the remaining geometric obligation is exposed as a genuinely
finite table of state/edge separator checks, rather than an infinite family
of word comparisons.
-/

namespace EEPRH.HatHull.CAPFWindowFiniteTerminalSeparatorCertificate

open Set
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPFWindowTriangleReturnCover
open CAPFWindowFirstReturn
open CAPFWindowFiniteTerminalPacking
open CAPFWindowFiniteTerminalSetCertificate

noncomputable section

/-! ## Finite residual transition graph -/

/-- The side whose first-passage language remains active after the other side
has exhausted. -/
inductive ResidualSide
  | left
  | right
  deriving DecidableEq

instance residualSideFintype : Fintype ResidualSide where
  elems := {.left, .right}
  complete := by
    intro side
    cases side <;> simp

/-- A finite symbolic state for one residual first-passage language. -/
structure FiniteTerminalResidualNode where
  shift : FiniteTerminalShift
  side : ResidualSide
  active : CAPWindowClass
  deriving DecidableEq, Fintype

/-- A non-finishing one-step transition of the first-passage automaton. -/
abbrev ActiveFirstPassageStep
    (initial : CAPWindowClass) :=
  {edge : CAPWindowEdge //
    edgeTarget edge = initial ∧
      edgeSource edge ≠ f0WindowClass}

/-- A finishing edge of the first-passage automaton. -/
abbrev ActiveFirstPassageFinish
    (initial : CAPWindowClass) :=
  {edge : CAPWindowEdge //
    edgeTarget edge = initial ∧
      edgeSource edge = f0WindowClass}

/-- The finite successor obtained by consuming one non-finishing edge. -/
def residualSuccessor
    (node : FiniteTerminalResidualNode)
    (step : ActiveFirstPassageStep node.active) :
    FiniteTerminalResidualNode :=
  { shift := node.shift
    side := node.side
    active := edgeSource step.1 }

/-- Each residual node has only finitely many outgoing symbolic steps. -/
theorem finite_activeFirstPassageSteps
    (initial : CAPWindowClass) :
    (Set.univ : Set (ActiveFirstPassageStep initial)).Finite :=
  Set.finite_univ

/-- Each residual node has only finitely many finishing edges. -/
theorem finite_activeFirstPassageFinishes
    (initial : CAPWindowClass) :
    (Set.univ : Set (ActiveFirstPassageFinish initial)).Finite :=
  Set.finite_univ

/-- Structural rank of a first-passage derivation.  It decreases strictly
when a non-finishing head edge is removed, independently of graph cycles. -/
def firstPassageRank :
    {depth : ℕ} → {initial : CAPWindowClass} →
      CAPF0FirstPassageWord depth initial → ℕ
  | depth, _, _ => depth

@[simp] theorem firstPassageRank_finish
    {initial : CAPWindowClass}
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = initial)
    (source_eq : edgeSource edge = f0WindowClass) :
    firstPassageRank
        (.finish edge target_eq source_eq) = 1 :=
  rfl

@[simp] theorem firstPassageRank_step
    {depth : ℕ}
    {initial next : CAPWindowClass}
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = initial)
    (source_eq : edgeSource edge = next)
    (next_ne_f0 : next ≠ f0WindowClass)
    (tail : CAPF0FirstPassageWord depth next) :
    firstPassageRank
        (.step edge target_eq source_eq next_ne_f0 tail) =
      firstPassageRank tail + 1 :=
  rfl

theorem firstPassageRank_tail_lt_step
    {depth : ℕ}
    {initial next : CAPWindowClass}
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = initial)
    (source_eq : edgeSource edge = next)
    (next_ne_f0 : next ≠ f0WindowClass)
    (tail : CAPF0FirstPassageWord depth next) :
    firstPassageRank tail <
      firstPassageRank
        (.step edge target_eq source_eq next_ne_f0 tail) := by
  simp

/-! ## Finite affine-separator certificate -/

/--
A finite-state affine-separator proof object.

`normal` and `cutoff` are indexed by the finite residual-node carrier.
`finish_above` and `step_above` are local obligations indexed by the finite
occurrence-edge table.  They imply, by rank induction, that every point in
every residual first-passage cylinder is on or above the relevant cutoff.

The final three fields separate this invariant region from the exhausted
triangle for the finitely many reachable terminal states.
-/
structure FiniteTerminalRankSeparatorCertificate where
  normal :
    FiniteTerminalResidualNode →
      CAPProjectionPlane →ₗ[ℝ] ℝ
  cutoff : FiniteTerminalResidualNode → ℝ
  finish_above :
    ∀ (node : FiniteTerminalResidualNode)
      (finish : ActiveFirstPassageFinish node.active)
      (point : CAPProjectionPlane),
      point ∈ interior sourceT →
        cutoff node ≤
          normal node (edgeAffine finish.1 point)
  step_above :
    ∀ (node : FiniteTerminalResidualNode)
      (step : ActiveFirstPassageStep node.active)
      (point : CAPProjectionPlane),
      cutoff (residualSuccessor node step) ≤
          normal (residualSuccessor node step) point →
        cutoff node ≤
          normal node (edgeAffine step.1 point)
  both_no_contact :
    ∀ state : FiniteTerminalInterface,
      DivergentPairedReachable
          state.shift.1
          state.leftCurrent state.rightCurrent →
      state.exhausted = .both →
      state.leftCurrent = f0WindowClass →
      state.rightCurrent = f0WindowClass →
        Disjoint
          (interior sourceT)
          (internalTranslate state.shift.1
            (interior sourceT))
  left_source_below :
    ∀ state : FiniteTerminalInterface,
      DivergentPairedReachable
          state.shift.1
          state.leftCurrent state.rightCurrent →
      state.exhausted = .left →
      state.leftCurrent = f0WindowClass →
      ∀ point : CAPProjectionPlane,
        point ∈ interior sourceT →
          normal
              { shift := state.shift
                side := .left
                active := state.rightCurrent }
              point <
            cutoff
                { shift := state.shift
                  side := .left
                  active := state.rightCurrent } +
              normal
                { shift := state.shift
                  side := .left
                  active := state.rightCurrent }
                (capInternalProjection state.shift.1)
  right_source_below :
    ∀ state : FiniteTerminalInterface,
      DivergentPairedReachable
          state.shift.1
          state.leftCurrent state.rightCurrent →
      state.exhausted = .right →
      state.rightCurrent = f0WindowClass →
      ∀ point : CAPProjectionPlane,
        point ∈ interior sourceT →
          normal
              { shift := state.shift
                side := .right
                active := state.leftCurrent }
              (point + capInternalProjection state.shift.1) <
            cutoff
              { shift := state.shift
                side := .right
                active := state.leftCurrent }

/-! ## Rank induction over the residual language -/

/-- The local finite edge obligations place every arbitrary-depth
first-passage cylinder above its node cutoff. -/
theorem firstPassagePoint_above
    (certificate : FiniteTerminalRankSeparatorCertificate)
    (shift : FiniteTerminalShift)
    (side : ResidualSide)
    {depth : ℕ}
    {initial : CAPWindowClass}
    (word : CAPF0FirstPassageWord depth initial)
    (point : CAPProjectionPlane)
    (point_mem : point ∈ interior sourceT) :
    certificate.cutoff
        { shift := shift, side := side, active := initial } ≤
      certificate.normal
        { shift := shift, side := side, active := initial }
        (windowWordAffine word.toFiniteWord point) := by
  induction word with
  | @finish initial edge target_eq source_eq =>
      let node : FiniteTerminalResidualNode :=
        { shift := shift, side := side, active := initial }
      let finish : ActiveFirstPassageFinish initial :=
        ⟨edge, target_eq, source_eq⟩
      exact certificate.finish_above node finish point point_mem
  | @step depth initial next edge target_eq source_eq
      next_ne_f0 tail inductionHypothesis =>
      let node : FiniteTerminalResidualNode :=
        { shift := shift, side := side, active := initial }
      let step : ActiveFirstPassageStep initial :=
        ⟨edge, target_eq,
          fun source_f0 =>
            next_ne_f0 (source_eq.symm.trans source_f0)⟩
      have tail_above :
          certificate.cutoff (residualSuccessor node step) ≤
            certificate.normal (residualSuccessor node step)
              (windowWordAffine tail.toFiniteWord point) := by
        simpa [node, step, residualSuccessor, source_eq] using
          inductionHypothesis
      exact certificate.step_above node step
        (windowWordAffine tail.toFiniteWord point) tail_above

/-- Every point in a residual-attractor union lies above the separator
assigned to its finite active component. -/
theorem firstPassageTriangleInteriorUnion_above
    (certificate : FiniteTerminalRankSeparatorCertificate)
    (shift : FiniteTerminalShift)
    (side : ResidualSide)
    (initial : CAPWindowClass)
    (point : CAPProjectionPlane)
    (point_mem :
      point ∈ firstPassageTriangleInteriorUnion initial) :
    certificate.cutoff
        { shift := shift, side := side, active := initial } ≤
      certificate.normal
        { shift := shift, side := side, active := initial }
        point := by
  rw [firstPassageTriangleInteriorUnion] at point_mem
  rcases Set.mem_iUnion.1 point_mem with ⟨depth, point_mem⟩
  rcases Set.mem_iUnion.1 point_mem with
    ⟨word, sourcePoint, source_mem, point_eq⟩
  rw [← point_eq]
  exact firstPassagePoint_above certificate
    shift side word sourcePoint source_mem

/-! ## Discharging the exact terminal certificate -/

/-- A left-exhausted reachable terminal state cannot contact its residual
language under the finite rank/separator certificate. -/
theorem not_left_set_contact_of_rankSeparator
    (certificate : FiniteTerminalRankSeparatorCertificate)
    (state : FiniteTerminalInterface)
    (reachable :
      DivergentPairedReachable
        state.shift.1
        state.leftCurrent state.rightCurrent)
    (exhausted : state.exhausted = .left)
    (left_current : state.leftCurrent = f0WindowClass) :
    Disjoint
      (interior sourceT)
      (internalTranslate state.shift.1
        (firstPassageTriangleInteriorUnion
          state.rightCurrent)) := by
  rw [Set.disjoint_left]
  intro leftPoint left_mem common_mem
  rcases common_mem with
    ⟨rightPoint, right_mem, common_eq⟩
  let node : FiniteTerminalResidualNode :=
    { shift := state.shift
      side := .left
      active := state.rightCurrent }
  have above :
      certificate.cutoff node ≤
        certificate.normal node rightPoint := by
    exact firstPassageTriangleInteriorUnion_above
      certificate state.shift .left state.rightCurrent
        rightPoint right_mem
  have below :
      certificate.normal node leftPoint <
        certificate.cutoff node +
          certificate.normal node
            (capInternalProjection state.shift.1) := by
    exact certificate.left_source_below
      state reachable exhausted left_current leftPoint left_mem
  have translated_above :
      certificate.cutoff node +
          certificate.normal node
            (capInternalProjection state.shift.1) ≤
        certificate.normal node
          (rightPoint + capInternalProjection state.shift.1) := by
    rw [map_add]
    exact add_le_add above le_rfl
  change
    rightPoint + capInternalProjection state.shift.1 =
      leftPoint at common_eq
  rw [common_eq] at translated_above
  exact (not_lt_of_ge translated_above) below

/-- Symmetric no-contact theorem for a right-exhausted terminal state. -/
theorem not_right_set_contact_of_rankSeparator
    (certificate : FiniteTerminalRankSeparatorCertificate)
    (state : FiniteTerminalInterface)
    (reachable :
      DivergentPairedReachable
        state.shift.1
        state.leftCurrent state.rightCurrent)
    (exhausted : state.exhausted = .right)
    (right_current : state.rightCurrent = f0WindowClass) :
    Disjoint
      (firstPassageTriangleInteriorUnion
        state.leftCurrent)
      (internalTranslate state.shift.1
        (interior sourceT)) := by
  rw [Set.disjoint_left]
  intro leftPoint left_mem common_mem
  rcases common_mem with
    ⟨rightPoint, right_mem, common_eq⟩
  let node : FiniteTerminalResidualNode :=
    { shift := state.shift
      side := .right
      active := state.leftCurrent }
  have above :
      certificate.cutoff node ≤
        certificate.normal node leftPoint := by
    exact firstPassageTriangleInteriorUnion_above
      certificate state.shift .right state.leftCurrent
        leftPoint left_mem
  have below :
      certificate.normal node
          (rightPoint + capInternalProjection state.shift.1) <
        certificate.cutoff node := by
    exact certificate.right_source_below
      state reachable exhausted right_current rightPoint right_mem
  change
    rightPoint + capInternalProjection state.shift.1 =
      leftPoint at common_eq
  rw [common_eq] at below
  exact (not_lt_of_ge above) below

/-- The finite transition/rank/separator object discharges the exact finite
terminal no-contact certificate. -/
theorem terminalSetCertificate_of_rankSeparator
    (certificate : FiniteTerminalRankSeparatorCertificate) :
    FiniteTerminalSetNoContactCertificate := by
  intro state reachable
  rcases state with
    ⟨shift, leftCurrent, rightCurrent, exhausted⟩
  cases exhausted with
  | both =>
      rintro ⟨left_f0, right_f0, contact⟩
      exact contact
        (certificate.both_no_contact
          ⟨shift, leftCurrent, rightCurrent, .both⟩
          reachable rfl left_f0 right_f0)
  | left =>
      rintro ⟨left_f0, contact⟩
      exact contact
        (not_left_set_contact_of_rankSeparator
          certificate
          ⟨shift, leftCurrent, rightCurrent, .left⟩
          reachable rfl left_f0)
  | right =>
      rintro ⟨right_f0, contact⟩
      exact contact
        (not_right_set_contact_of_rankSeparator
          certificate
          ⟨shift, leftCurrent, rightCurrent, .right⟩
          reachable rfl right_f0)

/-- End-to-end consequence: a finite rank/separator certificate proves the
complete all-depth first-return barycentric packing theorem. -/
theorem firstReturnBarycentricPacking_of_rankSeparator
    (certificate : FiniteTerminalRankSeparatorCertificate) :
    CAPFWindowFirstReturnTriangleFixedPoint.FirstReturnBarycentricPacking :=
  firstReturnBarycentricPacking_of_terminalSetCertificate
    (terminalSetCertificate_of_rankSeparator certificate)

end

end EEPRH.HatHull.CAPFWindowFiniteTerminalSeparatorCertificate
