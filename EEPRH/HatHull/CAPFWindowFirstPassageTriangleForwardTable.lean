import EEPRH.HatHull.CAPFWindowFirstPassageTriangleBadStateIntegration
import Std.Data.HashSet.Lemmas

/-!
# Exact forward table for native triangle separation

This is an independent executable certificate for the native triangle gap.
It starts with every genuinely unequal first-edge state, closes forward under
the exact stopped first-passage transition, and retains a child only inside
the sharp integral energy carrier `833 = 28^2 + 7^2`.

The proof has two deliberately separate layers.

* Symbolic induction proves that a reachable triangle-bad terminal and every
  prefix on its path lie inside the energy carrier and therefore occur in any
  saturated forward table.
* Native evaluation proves only finite saturation and that no table member
  with an exhausted `F0` side is triangle-bad.

Thus the native computation never proves a real inequality or an all-depth
geometric claim directly.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardTable

open MetaTile
open CAPReturnFourierModule
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPFWindowFirstReturn
open CAPFWindowFirstPassageTerminalPacking
open CAPFWindowFirstPassageCarryCertificate
open CAPFWindowFirstPassageCarryTable
open CAPFWindowFirstPassageTriangleBadStateTable
open CAPFWindowFirstPassageTriangleBadStateIntegration
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option maxRecDepth 100000

/-! ## Exact finite occurrence lists -/

/-- Stable numerical code used only by the hash function. -/
def forwardWindowClassHashCode (state : CAPWindowClass) : Nat :=
  6 * (match state.1 with
    | .H => 0
    | .T => 1
    | .P => 2
    | .F => 3) + state.2.1

local instance : Hashable CAPWindowContactState where
  hash state :=
    mixHash (hash (forwardWindowClassHashCode state.left))
      (mixHash (hash (forwardWindowClassHashCode state.right))
        (mixHash (hash state.shift.re.re)
          (mixHash (hash state.shift.re.im)
            (mixHash (hash state.shift.im.re)
              (hash state.shift.im.im)))))

/-- Explicit computable metatile enumeration. -/
def allForwardMetaTiles : List MetaTile := [.H, .T, .P, .F]

@[simp] theorem metaTile_mem_allForwardMetaTiles
    (kind : MetaTile) : kind ∈ allForwardMetaTiles := by
  cases kind <;> simp [allForwardMetaTiles]

/-- Explicit computable enumeration of all 24 oriented window colours. -/
def allForwardWindowClasses : List CAPWindowClass :=
  allForwardMetaTiles.flatMap fun kind =>
    (List.finRange 6).map fun orientation => (kind, orientation)

@[simp] theorem windowClass_mem_allForwardWindowClasses
    (state : CAPWindowClass) :
    state ∈ allForwardWindowClasses := by
  rcases state with ⟨kind, orientation⟩
  simp only [allForwardWindowClasses, List.mem_flatMap]
  refine ⟨kind, metaTile_mem_allForwardMetaTiles kind, ?_⟩
  simp

/-- Exact outgoing occurrences of one oriented source colour. -/
def forwardEdgesFromClass
    (source : CAPWindowClass) : List CAPWindowEdge :=
  (List.finRange (substitutionWord source.1).length).map fun slot =>
    ⟨source, slot⟩

@[simp] theorem edge_mem_forwardEdgesFromClass
    (edge : CAPWindowEdge) :
    edge ∈ forwardEdgesFromClass (edgeSource edge) := by
  rcases edge with ⟨source, slot⟩
  simp [forwardEdgesFromClass, edgeSource]

/-- Every oriented CAP occurrence edge, by explicit finite lists only. -/
def allForwardWindowEdges : List CAPWindowEdge :=
  allForwardWindowClasses.flatMap forwardEdgesFromClass

@[simp] theorem edge_mem_allForwardWindowEdges
    (edge : CAPWindowEdge) :
    edge ∈ allForwardWindowEdges := by
  simp only [allForwardWindowEdges, List.mem_flatMap]
  exact ⟨edgeSource edge,
    windowClass_mem_allForwardWindowClasses (edgeSource edge),
    edge_mem_forwardEdgesFromClass edge⟩

/-- Every genuinely unequal same-target first-edge pair inside the exact
energy carrier.  Symbolic bad-coreachability proves this restriction for any
hypothetical counterexample; it is not an extra geometric assumption. -/
def energyFirstEdgeStates : List CAPWindowContactState :=
  allForwardWindowEdges.flatMap fun leftEdge =>
    allForwardWindowEdges.filterMap fun rightEdge =>
      let state :=
        carryState (descendShift 0 leftEdge rightEdge)
          (edgeSource leftEdge) (edgeSource rightEdge)
      if edgeTarget leftEdge = edgeTarget rightEdge ∧
          leftEdge ≠ rightEdge ∧ CarryEnergyBound state.shift then
        some state
      else
        none

theorem first_state_mem_energyFirstEdgeStates
    (leftEdge rightEdge : CAPWindowEdge)
    (sameTarget : edgeTarget leftEdge = edgeTarget rightEdge)
    (different : leftEdge ≠ rightEdge)
    (energy : CarryEnergyBound (descendShift 0 leftEdge rightEdge)) :
    carryState (descendShift 0 leftEdge rightEdge)
        (edgeSource leftEdge) (edgeSource rightEdge) ∈
      energyFirstEdgeStates := by
  simp only [energyFirstEdgeStates, List.mem_flatMap]
  refine ⟨leftEdge, edge_mem_allForwardWindowEdges leftEdge, ?_⟩
  simp only [List.mem_filterMap]
  refine ⟨rightEdge, edge_mem_allForwardWindowEdges rightEdge, ?_⟩
  simp [sameTarget, different]
  simpa [descendShift, capDeflate, carryState] using energy

/-- Exact incoming occurrence edges for a current target colour. -/
def forwardIncomingEdges
    (target : CAPWindowClass) : List CAPWindowEdge :=
  allForwardWindowEdges.filter fun edge => edgeTarget edge = target

@[simp] theorem incoming_mem_forwardIncomingEdges
    {target : CAPWindowClass}
    (edge : IncomingEdge target) :
    edge.1 ∈ forwardIncomingEdges target := by
  simp [forwardIncomingEdges, edge.2]

/-! ## Forward stopped transition -/

/-- Every legal one-step descendant of a live stopped state, restricted to
the exact energy carrier. -/
def forwardChildren
    (parent : CAPWindowContactState) : List CAPWindowContactState :=
  if parent.left = f0WindowClass ∨ parent.right = f0WindowClass then
    []
  else
    (forwardIncomingEdges parent.left).flatMap fun leftEdge =>
      (forwardIncomingEdges parent.right).filterMap fun rightEdge =>
        let child :=
          carryState
            (descendShift parent.shift leftEdge rightEdge)
            (edgeSource leftEdge) (edgeSource rightEdge)
        if CarryEnergyBound child.shift then some child else none

theorem child_mem_forwardChildren
    (parent : CAPWindowContactState)
    (left_live : parent.left ≠ f0WindowClass)
    (right_live : parent.right ≠ f0WindowClass)
    (leftEdge : IncomingEdge parent.left)
    (rightEdge : IncomingEdge parent.right)
    (child_energy :
      CarryEnergyBound
        (descendShift parent.shift leftEdge.1 rightEdge.1)) :
    carryState
        (descendShift parent.shift leftEdge.1 rightEdge.1)
        (edgeSource leftEdge.1) (edgeSource rightEdge.1) ∈
      forwardChildren parent := by
  have live :
      ¬ (parent.left = f0WindowClass ∨
        parent.right = f0WindowClass) := by
    simp [left_live, right_live]
  have childEnergyState :
      CarryEnergyBound
        (carryState
          (descendShift parent.shift leftEdge.1 rightEdge.1)
          (edgeSource leftEdge.1) (edgeSource rightEdge.1)).shift := by
    exact child_energy
  simp only [forwardChildren, live, if_false, List.mem_flatMap]
  refine ⟨leftEdge.1, incoming_mem_forwardIncomingEdges leftEdge, ?_⟩
  simp only [List.mem_filterMap]
  refine ⟨rightEdge.1, incoming_mem_forwardIncomingEdges rightEdge, ?_⟩
  simp
  change CarryEnergyBound
    (descendShift parent.shift leftEdge.1 rightEdge.1)
  exact child_energy

/-! ## Efficient inflationary hash closure -/

def forwardClosureStep
    (states : Std.HashSet CAPWindowContactState) :
    Std.HashSet CAPWindowContactState :=
  states.fold
    (fun accumulated parent =>
      accumulated.insertMany (forwardChildren parent))
    states

def forwardSeedSet : Std.HashSet CAPWindowContactState :=
  (∅ : Std.HashSet CAPWindowContactState).insertMany
    energyFirstEdgeStates

def forwardClosureAt :
    ℕ → Std.HashSet CAPWindowContactState
  | 0 => forwardSeedSet
  | rounds + 1 => forwardClosureStep (forwardClosureAt rounds)

/-- Diagnostic size trace computed by one sequential traversal.  It is not
used by any proof. -/
def forwardClosureSizeTrace :
    ℕ → Std.HashSet CAPWindowContactState → List Nat
  | 0, states => [states.size]
  | rounds + 1, states =>
      states.size ::
        forwardClosureSizeTrace rounds (forwardClosureStep states)

/-! ## Structural closure lemmas -/

theorem mem_foldl_forward_of_mem
    (items : List CAPWindowContactState)
    (initial : Std.HashSet CAPWindowContactState)
    {state : CAPWindowContactState}
    (member : state ∈ initial) :
    state ∈
      items.foldl
        (fun accumulated parent =>
          accumulated.insertMany (forwardChildren parent)) initial := by
  induction items generalizing initial with
  | nil => exact member
  | cons head tail inductionHypothesis =>
      apply inductionHypothesis
      exact Std.HashSet.mem_insertMany_of_mem member

theorem mem_foldl_forward_of_child
    (items : List CAPWindowContactState)
    (initial : Std.HashSet CAPWindowContactState)
    {parent child : CAPWindowContactState}
    (parentMember : parent ∈ items)
    (childMember : child ∈ forwardChildren parent) :
    child ∈
      items.foldl
        (fun accumulated current =>
          accumulated.insertMany (forwardChildren current)) initial := by
  induction items generalizing initial with
  | nil => simp at parentMember
  | cons head tail inductionHypothesis =>
      simp only [List.mem_cons] at parentMember
      rcases parentMember with rfl | parentMember
      · exact mem_foldl_forward_of_mem tail _
          ((Std.HashSet.mem_insertMany_list
            (m := initial) (l := forwardChildren parent)
            (k := child)).2 (Or.inr (by simpa using childMember)))
      · exact inductionHypothesis
          (initial := initial.insertMany (forwardChildren head))
          parentMember

theorem mem_forwardClosureStep_of_mem
    {states : Std.HashSet CAPWindowContactState}
    {state : CAPWindowContactState}
    (member : state ∈ states) :
    state ∈ forwardClosureStep states := by
  rw [forwardClosureStep, Std.HashSet.fold_eq_foldl_toList]
  exact mem_foldl_forward_of_mem _ _ member

theorem mem_forwardClosureStep_of_child
    {states : Std.HashSet CAPWindowContactState}
    {parent child : CAPWindowContactState}
    (parentMember : parent ∈ states)
    (childMember : child ∈ forwardChildren parent) :
    child ∈ forwardClosureStep states := by
  rw [forwardClosureStep, Std.HashSet.fold_eq_foldl_toList]
  apply mem_foldl_forward_of_child
  · exact (Std.HashSet.mem_toList (m := states) (k := parent)).2
      parentMember
  · exact childMember

theorem mem_forwardClosureAt_of_seed
    {state : CAPWindowContactState}
    (member : state ∈ forwardSeedSet) :
    ∀ rounds, state ∈ forwardClosureAt rounds := by
  intro rounds
  induction rounds with
  | zero => exact member
  | succ rounds inductionHypothesis =>
      exact mem_forwardClosureStep_of_mem inductionHypothesis

theorem mem_forwardClosureAt_of_initial
    {state : CAPWindowContactState}
    (member : state ∈ energyFirstEdgeStates) :
    ∀ rounds, state ∈ forwardClosureAt rounds := by
  intro rounds
  apply mem_forwardClosureAt_of_seed
  exact (Std.HashSet.mem_insertMany_list
    (m := (∅ : Std.HashSet CAPWindowContactState))
    (l := energyFirstEdgeStates) (k := state)).2
      (Or.inr (by simpa using member))

/-! ## Symbolic forward-certificate interface -/

/-- Abstract finite forward certificate.  The native layer will instantiate
these four fields with one saturated hash set. -/
structure FirstPassageTriangleForwardCertificate where
  reached : Std.HashSet CAPWindowContactState
  first_mem :
    ∀ (leftEdge rightEdge : CAPWindowEdge),
      edgeTarget leftEdge = edgeTarget rightEdge →
      leftEdge ≠ rightEdge →
      CarryEnergyBound (descendShift 0 leftEdge rightEdge) →
        carryState (descendShift 0 leftEdge rightEdge)
            (edgeSource leftEdge) (edgeSource rightEdge) ∈ reached
  step_mem :
    ∀ (parent : CAPWindowContactState),
      parent ∈ reached →
      ∀ (leftEdge : IncomingEdge parent.left)
        (rightEdge : IncomingEdge parent.right),
        parent.left ≠ f0WindowClass →
        parent.right ≠ f0WindowClass →
        CarryEnergyBound
          (descendShift parent.shift leftEdge.1 rightEdge.1) →
          carryState
              (descendShift parent.shift leftEdge.1 rightEdge.1)
              (edgeSource leftEdge.1) (edgeSource rightEdge.1) ∈ reached
  terminal_good :
    ∀ state : CAPWindowContactState,
      state ∈ reached →
      (state.left = f0WindowClass ∨
        state.right = f0WindowClass) →
        triangleGapExactBool state = true

/-- Every all-depth stopped state that is both forward reachable and
triangle-bad-coreachable occurs in an abstract forward certificate.  The
energy restriction is discharged symbolically by
`triangleBad_joint_energy_le_833` at every prefix. -/
theorem mem_forwardCertificate_of_reachable_badCoreachable
    (certificate : FirstPassageTriangleForwardCertificate)
    {shift : CAPCoeff}
    {left right : CAPWindowClass}
    (reachable : FirstPassageDivergentReachable shift left right)
    (coreachable : TriangleBadCoreachable shift left right) :
    carryState shift left right ∈ certificate.reached := by
  induction reachable with
  | first leftEdge rightEdge sameTarget different =>
      have energy :
          CarryEnergyBound (descendShift 0 leftEdge rightEdge) :=
        triangleBad_joint_energy_le_833
          (FirstPassageDivergentReachable.first
            leftEdge rightEdge sameTarget different)
          coreachable
      exact certificate.first_mem
        leftEdge rightEdge sameTarget different energy
  | @step parentShift parentLeft parentRight parentReachable
      parent_left_ne parent_right_ne leftEdge rightEdge
      inductionHypothesis =>
      have parentCoreachable :
          TriangleBadCoreachable
            parentShift parentLeft parentRight := by
        have ascended :=
          TriangleBadCoreachable.step leftEdge rightEdge
            parent_left_ne parent_right_ne coreachable
        rw [ascendShift_descendShift] at ascended
        exact ascended
      have parentMem := inductionHypothesis parentCoreachable
      have childEnergy :
          CarryEnergyBound
            (descendShift parentShift leftEdge.1 rightEdge.1) :=
        triangleBad_joint_energy_le_833
          (FirstPassageDivergentReachable.step
            parentReachable parent_left_ne parent_right_ne
            leftEdge rightEdge)
          coreachable
      exact certificate.step_mem
        (carryState parentShift parentLeft parentRight)
        parentMem leftEdge rightEdge
        parent_left_ne parent_right_ne childEnergy

/-- A saturated forward certificate excludes every reachable bad terminal,
at arbitrary substitution depth. -/
theorem triangleGapExactBool_of_firstPassage_terminal
    (certificate : FirstPassageTriangleForwardCertificate)
    {shift : CAPCoeff}
    {left right : CAPWindowClass}
    (reachable : FirstPassageDivergentReachable shift left right)
    (terminal :
      left = f0WindowClass ∨ right = f0WindowClass) :
    triangleGapExactBool (carryState shift left right) = true := by
  by_contra notGood
  have bad :
      triangleGapExactBool (carryState shift left right) = false :=
    Bool.eq_false_of_not_eq_true notGood
  have coreachable : TriangleBadCoreachable shift left right := by
    rcases terminal with left_f0 | right_f0
    · subst left
      exact TriangleBadCoreachable.terminal_left shift right bad
    · subst right
      exact TriangleBadCoreachable.terminal_right shift left bad
  have reached :=
    mem_forwardCertificate_of_reachable_badCoreachable
      certificate reachable coreachable
  exact notGood
    (certificate.terminal_good
      (carryState shift left right) reached terminal)

/-- The forward certificate supplies exactly the weakened terminal-only
coverage interface used by the symbolic integration module. -/
def exactTerminalCoverageOfForwardCertificate
    (certificate : FirstPassageTriangleForwardCertificate) :
    ExactTerminalTriangleGapCoverage := by
  intro state reachable
  rcases state with ⟨shift, left, right, exhausted⟩
  cases exhausted with
  | both =>
      intro left_f0 right_f0
      exact triangleGapExactBool_of_firstPassage_terminal
        certificate reachable (Or.inl left_f0)
  | left =>
      intro left_f0
      exact triangleGapExactBool_of_firstPassage_terminal
        certificate reachable (Or.inl left_f0)
  | right =>
      intro right_f0
      exact triangleGapExactBool_of_firstPassage_terminal
        certificate reachable (Or.inr right_f0)

/-- All-depth barycentric packing from any exact forward certificate. -/
theorem firstReturnBarycentricPackingOfForwardCertificate
    (certificate : FirstPassageTriangleForwardCertificate) :
    CAPFWindowFirstReturnTriangleFixedPoint.FirstReturnBarycentricPacking :=
  firstReturnBarycentricPackingOfTerminalCoverage
    (exactTerminalCoverageOfForwardCertificate certificate)

/-! ## Concrete million-state forward certificate -/

/-- The exact forward carrier.  Six proper expansion rounds are enough for
saturation. -/
def exactForwardReachable : Std.HashSet CAPWindowContactState :=
  forwardClosureAt 6

/-- Executable terminal scan.  Nonterminal states pass vacuously. -/
def forwardTerminalGoodAt (state : CAPWindowContactState) : Bool :=
  if state.left = f0WindowClass ∨
      state.right = f0WindowClass then
    triangleGapExactBool state
  else
    true

def exactForwardTerminalGood : Bool :=
  exactForwardReachable.toList.all forwardTerminalGoodAt

theorem exactForward_initial_mem
    (leftEdge rightEdge : CAPWindowEdge)
    (sameTarget : edgeTarget leftEdge = edgeTarget rightEdge)
    (different : leftEdge ≠ rightEdge)
    (energy : CarryEnergyBound (descendShift 0 leftEdge rightEdge)) :
    carryState (descendShift 0 leftEdge rightEdge)
        (edgeSource leftEdge) (edgeSource rightEdge) ∈
      exactForwardReachable := by
  exact mem_forwardClosureAt_of_initial
    (first_state_mem_energyFirstEdgeStates
      leftEdge rightEdge sameTarget different energy) 6

end

end EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardTable
