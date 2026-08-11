import EEPRH.HatHull.CAPFWindowFirstPassageCarryCertificate
import EEPRH.HatHull.CAPFWindowJointCarryEnergyBound
import Std.Data.HashSet.Lemmas

/-!
# Executable reverse-carry table for stopped CAP first passage

This file constructs the finite table required by the stopped-code
injectivity argument directly from the authenticated oriented CAP occurrence
graph.

Starting at `(F0,F0,0)`, one reverse step enumerates every pair of occurrence
edges whose sources match the current colours, forms the exact parent carry

`d(left) - d(right) + eta * child`,

and retains the parent precisely when both parent colours are nonterminal and
its two integral Minkowski energies are at most `833 = 28² + 7²`.

The executable closure uses `Std.HashSet`; this is important proof
engineering, not a mathematical relaxation.  The prior `Finset` rendering
performed quadratic duplicate elimination and made the exact fourteen-
thousand-state certificate unnecessarily expensive to compile.  Hash-set
membership is connected to ordinary propositions by the standard library's
lawful membership theorems.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageCarryTable

open CAPReturnFourierModule
open CAPMinkowskiTorus
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPFWindowFirstReturn
open CAPFWindowFirstPassageTerminalPacking
open CAPFWindowFirstPassageZeroCollision
open CAPFWindowFirstPassageCodeInjectivity
open CAPFWindowFirstPassageCarryCertificate
open CAPFWindowJointCarryEnergyBound
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Sharp integral carrier and abstract certificate -/

/-- Sharp rank-four Minkowski-energy carrier. -/
def CarryEnergyBound (coefficient : CAPCoeff) : Prop :=
  integralMinkowskiForm (capRealFrequency coefficient) ≤ 833 ∧
    integralMinkowskiForm (capXiFrequency coefficient) ≤ 833

instance instDecidableCarryEnergyBound
    (coefficient : CAPCoeff) :
    Decidable (CarryEnergyBound coefficient) := by
  unfold CarryEnergyBound
  infer_instance

/-- Analytic entry condition for the sharp carrier. -/
def JointReachableCoreachableInsideCarryEnergy : Prop :=
  ∀ (shift : CAPCoeff)
    (left right : CAPWindowClass),
    FirstPassageDivergentReachable shift left right →
      ZeroCoreachable shift left right →
        CarryEnergyBound shift

/-- A zero-coreachability certificate needs only a decidable predicate.
Finiteness is used to *construct* the predicate, not by the soundness
induction itself. -/
structure FirstPassageEnergyCarryCertificate where
  canReachZero : CAPWindowContactState → Prop
  zero_mem :
    canReachZero (carryState 0 f0WindowClass f0WindowClass)
  reverse_closed :
    ∀ (parentShift : CAPCoeff)
      (parentLeft parentRight : CAPWindowClass)
      (leftEdge : IncomingEdge parentLeft)
      (rightEdge : IncomingEdge parentRight),
      parentLeft ≠ f0WindowClass →
      parentRight ≠ f0WindowClass →
      CarryEnergyBound parentShift →
      canReachZero
        (carryState
          (descendShift parentShift leftEdge.1 rightEdge.1)
          (edgeSource leftEdge.1) (edgeSource rightEdge.1)) →
      canReachZero
        (carryState parentShift parentLeft parentRight)
  excludes_first :
    ∀ (leftEdge rightEdge : CAPWindowEdge)
      (sameTarget : edgeTarget leftEdge = edgeTarget rightEdge),
      leftEdge ≠ rightEdge →
      ¬ canReachZero
        (carryState (descendShift 0 leftEdge rightEdge)
          (edgeSource leftEdge) (edgeSource rightEdge))

theorem false_of_reachable_coreachable_energy
    (bounds : JointReachableCoreachableInsideCarryEnergy)
    (certificate : FirstPassageEnergyCarryCertificate)
    {shift : CAPCoeff}
    {left right : CAPWindowClass}
    (reachable : FirstPassageDivergentReachable shift left right)
    (coreachable : ZeroCoreachable shift left right)
    (marked : certificate.canReachZero
      (carryState shift left right)) :
    False := by
  induction reachable with
  | first leftEdge rightEdge sameTarget different =>
      exact certificate.excludes_first
        leftEdge rightEdge sameTarget different marked
  | @step parentShift parentLeft parentRight parentReachable
      parent_left_ne parent_right_ne leftEdge rightEdge
      inductionHypothesis =>
      have parentCoreachable :
          ZeroCoreachable parentShift parentLeft parentRight := by
        have ascended :
            ZeroCoreachable
              (ascendShift
                (descendShift parentShift leftEdge.1 rightEdge.1)
                leftEdge.1 rightEdge.1)
              parentLeft parentRight :=
          ZeroCoreachable.step leftEdge rightEdge
            parent_left_ne parent_right_ne coreachable
        rw [ascendShift_descendShift] at ascended
        exact ascended
      have parentEnergy : CarryEnergyBound parentShift :=
        bounds parentShift parentLeft parentRight
          parentReachable parentCoreachable
      have parentMarked :
          certificate.canReachZero
            (carryState parentShift parentLeft parentRight) :=
        certificate.reverse_closed
          parentShift parentLeft parentRight leftEdge rightEdge
          parent_left_ne parent_right_ne parentEnergy marked
      exact inductionHypothesis parentCoreachable parentMarked

theorem firstPassageFiniteWordCodeInjective_of_energyCertificate
    (bounds : JointReachableCoreachableInsideCarryEnergy)
    (certificate : FirstPassageEnergyCarryCertificate) :
    FirstPassageFiniteWordCodeInjective := by
  rw [← firstPassageZeroCollisionFree_iff_finiteWordCodeInjective]
  intro reachable
  exact false_of_reachable_coreachable_energy
    bounds certificate reachable ZeroCoreachable.zero
      certificate.zero_mem

/-! ## Efficient exact carrier -/

/-- Stable numerical code used only by the hash function. -/
def windowClassHashCode (state : CAPWindowClass) : Nat :=
  6 * (match state.1 with
    | .H => 0
    | .T => 1
    | .P => 2
    | .F => 3) + state.2.1

/-- A structural hash of all six exact state coordinates. -/
local instance : Hashable CAPWindowContactState where
  hash state :=
    mixHash (hash (windowClassHashCode state.left))
      (mixHash (hash (windowClassHashCode state.right))
        (mixHash (hash state.shift.re.re)
          (mixHash (hash state.shift.re.im)
            (mixHash (hash state.shift.im.re)
              (hash state.shift.im.im)))))

/-- The terminal seed of the backward calculation. -/
def zeroCarryState : CAPWindowContactState :=
  carryState 0 f0WindowClass f0WindowClass

/-- Exact outgoing occurrence edges of one oriented source colour. -/
def edgesFromWindowClass
    (source : CAPWindowClass) :
    List CAPWindowEdge :=
  (List.finRange (substitutionWord source.1).length).map fun slot =>
    ⟨source, slot⟩

@[simp] theorem edge_mem_edgesFromWindowClass
    (edge : CAPWindowEdge) :
    edge ∈ edgesFromWindowClass (edgeSource edge) := by
  rcases edge with ⟨source, slot⟩
  simp [edgesFromWindowClass, edgeSource]

/-- Exact admissible parents of one child state. -/
def reverseCarryParents
    (child : CAPWindowContactState) :
    List CAPWindowContactState :=
  (edgesFromWindowClass child.left).flatMap fun leftEdge =>
    (edgesFromWindowClass child.right).filterMap fun rightEdge =>
      let parentShift :=
        ascendShift child.shift leftEdge rightEdge
      if edgeTarget leftEdge ≠ f0WindowClass ∧
          edgeTarget rightEdge ≠ f0WindowClass ∧
          CarryEnergyBound parentShift then
        some
          (carryState parentShift
            (edgeTarget leftEdge) (edgeTarget rightEdge))
      else
        none

theorem parent_mem_reverseCarryParents
    (child : CAPWindowContactState)
    (leftEdge rightEdge : CAPWindowEdge)
    (leftSource : edgeSource leftEdge = child.left)
    (rightSource : edgeSource rightEdge = child.right)
    (leftTarget : edgeTarget leftEdge ≠ f0WindowClass)
    (rightTarget : edgeTarget rightEdge ≠ f0WindowClass)
    (inside :
      CarryEnergyBound
        (ascendShift child.shift leftEdge rightEdge)) :
    carryState
        (ascendShift child.shift leftEdge rightEdge)
        (edgeTarget leftEdge) (edgeTarget rightEdge) ∈
      reverseCarryParents child := by
  have leftMem :
      leftEdge ∈ edgesFromWindowClass child.left := by
    rw [← leftSource]
    exact edge_mem_edgesFromWindowClass leftEdge
  have rightMem :
      rightEdge ∈ edgesFromWindowClass child.right := by
    rw [← rightSource]
    exact edge_mem_edgesFromWindowClass rightEdge
  simp only [reverseCarryParents, List.mem_flatMap]
  refine ⟨leftEdge, leftMem, ?_⟩
  simp only [List.mem_filterMap]
  refine ⟨rightEdge, rightMem, ?_⟩
  simp [leftTarget, rightTarget, inside]

/-- One inflationary hash-set closure step. -/
def reverseCarryClosureStep
    (states : Std.HashSet CAPWindowContactState) :
    Std.HashSet CAPWindowContactState :=
  states.fold
    (fun accumulated child =>
      accumulated.insertMany (reverseCarryParents child))
    states

/-- Closure after `rounds` iterations. -/
def reverseCarryClosureAt
    (rounds : ℕ) :
    Std.HashSet CAPWindowContactState :=
  (reverseCarryClosureStep^[rounds])
    ((∅ : Std.HashSet CAPWindowContactState).insert zeroCarryState)

/-- Exact saturated energy table. -/
def energyCanReachZero :
    Std.HashSet CAPWindowContactState :=
  reverseCarryClosureAt 7

/-! ## Structural hash-closure soundness -/

theorem mem_foldl_insertMany_of_mem
    (items : List CAPWindowContactState)
    (initial : Std.HashSet CAPWindowContactState)
    {state : CAPWindowContactState}
    (member : state ∈ initial) :
    state ∈
      items.foldl
        (fun accumulated child =>
          accumulated.insertMany (reverseCarryParents child))
        initial := by
  induction items generalizing initial with
  | nil =>
      exact member
  | cons head tail inductionHypothesis =>
      apply inductionHypothesis
      exact Std.HashSet.mem_insertMany_of_mem member

theorem mem_foldl_insertMany_of_parent
    (items : List CAPWindowContactState)
    (initial : Std.HashSet CAPWindowContactState)
    {child parent : CAPWindowContactState}
    (childMember : child ∈ items)
    (parentMember : parent ∈ reverseCarryParents child) :
    parent ∈
      items.foldl
        (fun accumulated current =>
          accumulated.insertMany (reverseCarryParents current))
        initial := by
  induction items generalizing initial with
  | nil =>
      simp at childMember
  | cons head tail inductionHypothesis =>
      simp only [List.mem_cons] at childMember
      rcases childMember with rfl | childMember
      · exact
          mem_foldl_insertMany_of_mem tail
            (initial.insertMany (reverseCarryParents child))
            ((Std.HashSet.mem_insertMany_list
              (m := initial)
              (l := reverseCarryParents child)
              (k := parent)).2
              (Or.inr (by simpa using parentMember)))
      · exact
          inductionHypothesis
            (initial := initial.insertMany
              (reverseCarryParents head))
            childMember

theorem mem_reverseCarryClosureStep_of_mem
    {states : Std.HashSet CAPWindowContactState}
    {state : CAPWindowContactState}
    (member : state ∈ states) :
    state ∈ reverseCarryClosureStep states := by
  rw [reverseCarryClosureStep,
    Std.HashSet.fold_eq_foldl_toList]
  exact mem_foldl_insertMany_of_mem _ _ member

theorem mem_reverseCarryClosureStep_of_parent
    {states : Std.HashSet CAPWindowContactState}
    {child parent : CAPWindowContactState}
    (childMember : child ∈ states)
    (parentMember : parent ∈ reverseCarryParents child) :
    parent ∈ reverseCarryClosureStep states := by
  rw [reverseCarryClosureStep,
    Std.HashSet.fold_eq_foldl_toList]
  apply mem_foldl_insertMany_of_parent
  · exact
      (Std.HashSet.mem_toList
        (m := states) (k := child)).2 childMember
  · exact parentMember

/-! ## Exact fixed-point computation -/

/-- The hash-set closure stabilizes after seven rounds. -/
theorem energyCanReachZero_fixed_beq :
    @BEq.beq (Std.HashSet CAPWindowContactState)
        Std.HashSet.instBEq
        (reverseCarryClosureStep energyCanReachZero)
        energyCanReachZero = true := by
  native_decide

/-- Extensional form of the exact fixed-point computation. -/
theorem energyCanReachZero_fixed :
    Std.HashSet.Equiv
      (reverseCarryClosureStep energyCanReachZero)
      energyCanReachZero :=
  Std.HashSet.equiv_of_beq energyCanReachZero_fixed_beq

theorem zero_mem_energyCanReachZero :
    zeroCarryState ∈ energyCanReachZero := by
  native_decide

/-! ## Certificate fields -/

theorem energy_reverse_closed
    (parentShift : CAPCoeff)
    (parentLeft parentRight : CAPWindowClass)
    (leftEdge : IncomingEdge parentLeft)
    (rightEdge : IncomingEdge parentRight)
    (parent_left_ne : parentLeft ≠ f0WindowClass)
    (parent_right_ne : parentRight ≠ f0WindowClass)
    (parent_energy : CarryEnergyBound parentShift)
    (child_mem :
      carryState
          (descendShift parentShift leftEdge.1 rightEdge.1)
          (edgeSource leftEdge.1) (edgeSource rightEdge.1) ∈
        energyCanReachZero) :
    carryState parentShift parentLeft parentRight ∈
      energyCanReachZero := by
  let child :=
    carryState
      (descendShift parentShift leftEdge.1 rightEdge.1)
      (edgeSource leftEdge.1) (edgeSource rightEdge.1)
  have parent_mem :
      carryState
          (ascendShift child.shift leftEdge.1 rightEdge.1)
          (edgeTarget leftEdge.1) (edgeTarget rightEdge.1) ∈
        reverseCarryParents child := by
    apply parent_mem_reverseCarryParents
    · rfl
    · rfl
    · simpa [leftEdge.2] using parent_left_ne
    · simpa [rightEdge.2] using parent_right_ne
    · change
        CarryEnergyBound
          (ascendShift
            (descendShift parentShift
              leftEdge.1 rightEdge.1)
            leftEdge.1 rightEdge.1)
      rw [ascendShift_descendShift]
      exact parent_energy
  have in_step :
      carryState
          (ascendShift child.shift leftEdge.1 rightEdge.1)
          (edgeTarget leftEdge.1) (edgeTarget rightEdge.1) ∈
        reverseCarryClosureStep energyCanReachZero :=
    mem_reverseCarryClosureStep_of_parent child_mem parent_mem
  have in_fixed :
      carryState
          (ascendShift child.shift leftEdge.1 rightEdge.1)
          (edgeTarget leftEdge.1) (edgeTarget rightEdge.1) ∈
        energyCanReachZero :=
    energyCanReachZero_fixed.mem_iff.mp in_step
  have child_shift :
      child.shift =
        descendShift parentShift leftEdge.1 rightEdge.1 :=
    rfl
  rw [child_shift, ascendShift_descendShift,
    leftEdge.2, rightEdge.2] at in_fixed
  exact in_fixed

/-- No unequal first-edge state is in the saturated backward table. -/
theorem energy_excludes_first :
    ∀ (leftEdge rightEdge : CAPWindowEdge)
      (sameTarget :
        edgeTarget leftEdge = edgeTarget rightEdge),
      leftEdge ≠ rightEdge →
        ¬
          (carryState (descendShift 0 leftEdge rightEdge)
              (edgeSource leftEdge) (edgeSource rightEdge) ∈
            energyCanReachZero) := by
  native_decide

/-- Executable all-depth zero-return certificate. -/
def energyCarryCertificate :
    FirstPassageEnergyCarryCertificate where
  canReachZero := fun state => state ∈ energyCanReachZero
  zero_mem := zero_mem_energyCanReachZero
  reverse_closed := energy_reverse_closed
  excludes_first := energy_excludes_first

/-! ## Unconditional all-depth consequence -/

/--
The analytic invariant and the exact saturated reverse-carry table together
prove injectivity of the normalized integral CAP code on every stopped
first-passage word, with no depth cutoff.
-/
theorem firstPassageFiniteWordCodeInjective_exactCarry :
    FirstPassageFiniteWordCodeInjective :=
  firstPassageFiniteWordCodeInjective_of_energyCertificate
    (fun shift left right reachable coreachable =>
      jointReachableCoreachableInsideCarryEnergy_raw
        shift left right reachable coreachable)
    energyCarryCertificate

/--
Equivalently, two genuinely divergent stopped Hat paths cannot return to the
zero-shift `F0/F0` terminal state.
-/
theorem firstPassageZeroCollisionFree_exactCarry :
    CAPFWindowFirstPassageTerminalHexTable.FirstPassageZeroCollisionFree :=
  firstPassageZeroCollisionFree_of_finiteWordCodeInjective
    firstPassageFiniteWordCodeInjective_exactCarry

end

end EEPRH.HatHull.CAPFWindowFirstPassageCarryTable
