import EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardFrontierAudit

/-!
# Hoisted exact forward-frontier audit

This module is a symbolic-only optimization of the exact frontier audit.  It
does not contain `native_decide` and does not evaluate the million-state
carrier.

The original `forwardChildren` recomputes
`forwardIncomingEdges parent.right` inside the outer `flatMap`, once for each
left incoming edge.  `forwardChildrenHoisted` binds that same exact list once
per parent and reuses it.  The two definitions are definitionally equal after
zeta reduction.  The theorems below propagate that equality through the
closure tower, frontier predicate, terminal predicate, and exact cardinality
clause.  Thus a future native replay of the hoisted Boolean has precisely the
same mathematical semantics as `exactForwardFrontierCertifiedAudit`.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardHoistedFrontierAudit

open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPFWindowFirstReturn
open CAPFWindowFirstPassageCarryCertificate
open CAPFWindowFirstPassageCarryTable
open CAPFWindowFirstPassageTriangleBadStateTable
open CAPFWindowFirstPassageTriangleForwardTable
open CAPFWindowFirstPassageTriangleForwardFrontierAudit

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/- The hash is extensionally the hash used by the published carrier.  A
`Std.HashSet` does not retain its hash function as data. -/
local instance : Hashable CAPWindowContactState where
  hash state :=
    mixHash (hash (forwardWindowClassHashCode state.left))
      (mixHash (hash (forwardWindowClassHashCode state.right))
        (mixHash (hash state.shift.re.re)
          (mixHash (hash state.shift.re.im)
            (mixHash (hash state.shift.im.re)
              (hash state.shift.im.im)))))

/-! ## Hoisted child generation -/

/-- The exact stopped child list with the right incoming-edge list shared
across every iteration of the outer left-edge traversal. -/
def forwardChildrenHoisted
    (parent : CAPWindowContactState) : List CAPWindowContactState :=
  if parent.left = f0WindowClass ∨ parent.right = f0WindowClass then
    []
  else
    let rightEdges := forwardIncomingEdges parent.right
    (forwardIncomingEdges parent.left).flatMap fun leftEdge =>
      rightEdges.filterMap fun rightEdge =>
        let child :=
          carryState
            (descendShift parent.shift leftEdge rightEdge)
            (edgeSource leftEdge) (edgeSource rightEdge)
        if CarryEnergyBound child.shift then some child else none

/-- Hoisting changes evaluation sharing only, not the child list. -/
theorem forwardChildrenHoisted_eq_forwardChildren
    (parent : CAPWindowContactState) :
    forwardChildrenHoisted parent = forwardChildren parent := by
  rfl

/-! ## The same closure tower with the hoisted evaluator -/

/-- One inflationary closure step using the hoisted child generator. -/
def forwardClosureStepHoisted
    (states : Std.HashSet CAPWindowContactState) :
    Std.HashSet CAPWindowContactState :=
  states.fold
    (fun accumulated parent =>
      accumulated.insertMany (forwardChildrenHoisted parent))
    states

/-- The hoisted closure step is exactly the original closure step. -/
theorem forwardClosureStepHoisted_eq_forwardClosureStep
    (states : Std.HashSet CAPWindowContactState) :
    forwardClosureStepHoisted states = forwardClosureStep states := by
  simp only [forwardClosureStepHoisted, forwardClosureStep,
    forwardChildrenHoisted_eq_forwardChildren]

/-- The complete finite closure tower using the hoisted step. -/
def forwardClosureAtHoisted :
    ℕ → Std.HashSet CAPWindowContactState
  | 0 => forwardSeedSet
  | rounds + 1 => forwardClosureStepHoisted (forwardClosureAtHoisted rounds)

/-- Every depth of the hoisted closure tower is the published exact tower. -/
theorem forwardClosureAtHoisted_eq_forwardClosureAt
    (rounds : ℕ) :
    forwardClosureAtHoisted rounds = forwardClosureAt rounds := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      rw [forwardClosureAtHoisted, forwardClosureAt,
        forwardClosureStepHoisted_eq_forwardClosureStep, ih]

/-- Hoisted carrier immediately before the final proper closure round. -/
def exactForwardPreviousHoisted : Std.HashSet CAPWindowContactState :=
  forwardClosureAtHoisted 5

/-- Hoisted sixth closure step. -/
def exactForwardReachedHoisted : Std.HashSet CAPWindowContactState :=
  forwardClosureStepHoisted exactForwardPreviousHoisted

theorem exactForwardPreviousHoisted_eq_exactForwardPrevious :
    exactForwardPreviousHoisted = exactForwardPrevious := by
  simpa only [exactForwardPreviousHoisted, exactForwardPrevious] using
    forwardClosureAtHoisted_eq_forwardClosureAt 5

theorem exactForwardReachedHoisted_eq_exactForwardReachable :
    exactForwardReachedHoisted = exactForwardReachable := by
  rw [exactForwardReachedHoisted,
    forwardClosureStepHoisted_eq_forwardClosureStep,
    exactForwardPreviousHoisted_eq_exactForwardPrevious]
  exact exactForwardReachedFromPrevious_eq

/-! ## Equivalent frontier and certified Booleans -/

/-- The existing frontier predicate with the hoisted child evaluator. -/
def forwardFrontierGoodAtHoisted
    (previous reached : Std.HashSet CAPWindowContactState)
    (state : CAPWindowContactState) : Bool :=
  (if decide (state ∈ previous) then
      true
    else
      (forwardChildrenHoisted state).all fun child =>
        decide (child ∈ reached)) &&
    forwardTerminalGoodAt state

/-- Local frontier and terminal semantics are exactly preserved. -/
theorem forwardFrontierGoodAtHoisted_eq_forwardFrontierGoodAt
    (previous reached : Std.HashSet CAPWindowContactState)
    (state : CAPWindowContactState) :
    forwardFrontierGoodAtHoisted previous reached state =
      forwardFrontierGoodAt previous reached state := by
  simp only [forwardFrontierGoodAtHoisted, forwardFrontierGoodAt,
    forwardChildrenHoisted_eq_forwardChildren]

/-- Function-level form used to rewrite the predicate passed to
`Std.HashSet.all`. -/
theorem forwardFrontierGoodAtHoisted_fun_eq
    (previous reached : Std.HashSet CAPWindowContactState) :
    forwardFrontierGoodAtHoisted previous reached =
      forwardFrontierGoodAt previous reached := by
  funext state
  exact forwardFrontierGoodAtHoisted_eq_forwardFrontierGoodAt
    previous reached state

/-- Frontier-only traversal over the exact hoisted six-round carrier. -/
def exactForwardHoistedFrontierAudit : Bool :=
  let previous := forwardClosureAtHoisted 5
  let reached := forwardClosureStepHoisted previous
  reached.all (forwardFrontierGoodAtHoisted previous reached)

/-- The hoisted native target, including the same exact carrier cardinality.
It is deliberately not evaluated in this module. -/
def exactForwardHoistedFrontierCertifiedAudit : Bool :=
  let previous := forwardClosureAtHoisted 5
  let reached := forwardClosureStepHoisted previous
  reached.all (forwardFrontierGoodAtHoisted previous reached) &&
    decide (reached.size = 1068046)

/-- The optimized frontier Boolean is the original frontier Boolean. -/
theorem exactForwardHoistedFrontierAudit_eq_exactForwardFrontierAudit :
    exactForwardHoistedFrontierAudit = exactForwardFrontierAudit := by
  simp only [exactForwardHoistedFrontierAudit, exactForwardFrontierAudit,
    forwardClosureAtHoisted_eq_forwardClosureAt,
    forwardClosureStepHoisted_eq_forwardClosureStep,
    forwardFrontierGoodAtHoisted_fun_eq]

/-- The optimized certified Boolean preserves the exact reached set,
terminal predicate, child-closure predicate, and cardinality clause. -/
theorem exactForwardHoistedFrontierCertifiedAudit_eq_existing :
    exactForwardHoistedFrontierCertifiedAudit =
      exactForwardFrontierCertifiedAudit := by
  simp only [exactForwardHoistedFrontierCertifiedAudit,
    exactForwardFrontierCertifiedAudit,
    forwardClosureAtHoisted_eq_forwardClosureAt,
    forwardClosureStepHoisted_eq_forwardClosureStep,
    forwardFrontierGoodAtHoisted_fun_eq]

/-- A successful optimized replay can be consumed by the already-audited
symbolic extraction without changing any downstream theorem. -/
theorem exactForwardFrontierCertifiedAudit_of_hoisted
    (certified : exactForwardHoistedFrontierCertifiedAudit = true) :
    exactForwardFrontierCertifiedAudit = true := by
  rw [exactForwardHoistedFrontierCertifiedAudit_eq_existing] at certified
  exact certified

end

end EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardHoistedFrontierAudit
