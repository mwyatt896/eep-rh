import EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardTable

/-!
# Frontier-only native audit for the exact forward triangle carrier

This module is a lower-workload fallback for the full streaming audit.  It
contains no `native_decide` and performs no expensive evaluation.

Write

* `S5 = forwardClosureAt 5`; and
* `S6 = forwardClosureStep S5 = exactForwardReachable`.

Every child of a parent already in `S5` belongs to `S6` by the symbolic
definition of `forwardClosureStep`.  Consequently a concrete audit only has
to check child closure for the newly discovered frontier `S6 \ S5`.  Terminal
separation is still checked for every member of `S6`.

The executable Boolean uses `Std.HashSet.all` directly.  Unlike
`HashSet.toList.all`, this does not first allocate a million-element list.
Once a separate concrete module supplies

`exactForwardFrontierCertifiedAudit = true`,

the theorems below extract the same `FirstPassageTriangleForwardCertificate`
and all-depth packing consequence as the full streaming route.  Thus the
trust boundary remains one exact native Boolean replay; no digest,
probabilistic fingerprint, or collision-resistance assumption is introduced.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardFrontierAudit

open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPFWindowFirstReturn
open CAPFWindowFirstPassageCarryCertificate
open CAPFWindowFirstPassageCarryTable
open CAPFWindowFirstPassageTriangleBadStateTable
open CAPFWindowFirstPassageTriangleForwardTable

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/- The hash agrees extensionally with the hash used to build the two closure
carriers.  Hash sets do not retain the hash function as data. -/
local instance : Hashable CAPWindowContactState where
  hash state :=
    mixHash (hash (forwardWindowClassHashCode state.left))
      (mixHash (hash (forwardWindowClassHashCode state.right))
        (mixHash (hash state.shift.re.re)
          (mixHash (hash state.shift.re.im)
            (mixHash (hash state.shift.im.re)
              (hash state.shift.im.im)))))

/-! ## The S5-to-S6 frontier split -/

/-- The carrier before the final proper forward-closure round. -/
def exactForwardPrevious : Std.HashSet CAPWindowContactState :=
  forwardClosureAt 5

/-- The sixth closure step, definitionally the published exact carrier. -/
def exactForwardReachedFromPrevious : Std.HashSet CAPWindowContactState :=
  forwardClosureStep exactForwardPrevious

theorem exactForwardReachedFromPrevious_eq :
    exactForwardReachedFromPrevious = exactForwardReachable := by
  rfl

/-- At an old state, child closure follows symbolically.  At a newly reached
state, it is checked by exact membership in `reached`.  The terminal predicate
is checked in both cases. -/
def forwardFrontierGoodAt
    (previous reached : Std.HashSet CAPWindowContactState)
    (state : CAPWindowContactState) : Bool :=
  (if decide (state ∈ previous) then
      true
    else
      (forwardChildren state).all fun child =>
        decide (child ∈ reached)) &&
    forwardTerminalGoodAt state

/-- The frontier-only Boolean.  The `let` bindings cause `S5` to be built
once and shared while `S6` is formed and audited. -/
def exactForwardFrontierAudit : Bool :=
  let previous := forwardClosureAt 5
  let reached := forwardClosureStep previous
  reached.all (forwardFrontierGoodAt previous reached)

/-- The concrete replay target, including the exact reported carrier size.
This definition is deliberately not evaluated in this module. -/
def exactForwardFrontierCertifiedAudit : Bool :=
  let previous := forwardClosureAt 5
  let reached := forwardClosureStep previous
  reached.all (forwardFrontierGoodAt previous reached) &&
    decide (reached.size = 1068046)

/-! ## Symbolic extraction -/

theorem exactForwardFrontierAudit_of_certified
    (certified : exactForwardFrontierCertifiedAudit = true) :
    exactForwardFrontierAudit = true := by
  have parts :
      (forwardClosureStep (forwardClosureAt 5)).all
          (forwardFrontierGoodAt (forwardClosureAt 5)
            (forwardClosureStep (forwardClosureAt 5))) = true ∧
        (forwardClosureStep (forwardClosureAt 5)).size = 1068046 := by
    simpa only [exactForwardFrontierCertifiedAudit,
      Bool.and_eq_true, decide_eq_true_eq] using certified
  simpa only [exactForwardFrontierAudit] using parts.1

theorem exactForwardReachable_cardinality_of_frontierCertified
    (certified : exactForwardFrontierCertifiedAudit = true) :
    exactForwardReachable.size = 1068046 := by
  have parts :
      (forwardClosureStep (forwardClosureAt 5)).all
          (forwardFrontierGoodAt (forwardClosureAt 5)
            (forwardClosureStep (forwardClosureAt 5))) = true ∧
        (forwardClosureStep (forwardClosureAt 5)).size = 1068046 := by
    simpa only [exactForwardFrontierCertifiedAudit,
      Bool.and_eq_true, decide_eq_true_eq] using certified
  rw [← exactForwardReachedFromPrevious_eq]
  simpa only [exactForwardReachedFromPrevious,
    exactForwardPrevious] using parts.2

/-- Every member of `S6` passes the combined frontier/terminal predicate. -/
theorem forwardFrontierGoodAt_of_audit
    (audit : exactForwardFrontierAudit = true)
    (state : CAPWindowContactState)
    (member : state ∈ exactForwardReachable) :
    forwardFrontierGoodAt exactForwardPrevious
        exactForwardReachable state = true := by
  have audit' :
      exactForwardReachedFromPrevious.all
          (forwardFrontierGoodAt exactForwardPrevious
            exactForwardReachedFromPrevious) = true := by
    simpa only [exactForwardFrontierAudit,
      exactForwardReachedFromPrevious,
      exactForwardPrevious] using audit
  have member' : state ∈ exactForwardReachedFromPrevious := by
    rw [exactForwardReachedFromPrevious_eq]
    exact member
  have allGood :=
    (Std.HashSet.all_eq_true_iff_forall_mem.mp audit') state member'
  rw [exactForwardReachedFromPrevious_eq] at allGood
  simpa only [Bool.coe_iff_coe] using allGood

/-- Child closure for `S5` is symbolic; only a parent in the final frontier
uses the native Boolean premise. -/
theorem exactForward_child_mem_of_frontierAudit
    (audit : exactForwardFrontierAudit = true)
    (parent child : CAPWindowContactState)
    (parentMember : parent ∈ exactForwardReachable)
    (childMember : child ∈ forwardChildren parent) :
    child ∈ exactForwardReachable := by
  by_cases old : parent ∈ exactForwardPrevious
  · rw [← exactForwardReachedFromPrevious_eq]
    simpa only [exactForwardReachedFromPrevious,
      exactForwardPrevious] using
      (mem_forwardClosureStep_of_child old childMember)
  · have localGood :=
      forwardFrontierGoodAt_of_audit audit parent parentMember
    simp only [forwardFrontierGoodAt, old, decide_false,
      Bool.and_eq_true] at localGood
    have childGood :=
      (List.all_eq_true.mp localGood.1) child childMember
    simpa only [decide_eq_true_eq] using childGood

/-- The same frontier Boolean checks terminal separation over all of `S6`. -/
theorem exactForward_terminal_good_of_frontierAudit
    (audit : exactForwardFrontierAudit = true)
    (state : CAPWindowContactState)
    (member : state ∈ exactForwardReachable)
    (terminal : state.left = f0WindowClass ∨
      state.right = f0WindowClass) :
    triangleGapExactBool state = true := by
  have localGood :=
    forwardFrontierGoodAt_of_audit audit state member
  simp only [forwardFrontierGoodAt, Bool.and_eq_true] at localGood
  have terminalGood : forwardTerminalGoodAt state = true :=
    localGood.2
  simpa [forwardTerminalGoodAt, terminal] using terminalGood

/-- Package a successful frontier replay as the same abstract all-depth
forward certificate used by the original route. -/
def exactForwardCertificateOfFrontierAudit
    (audit : exactForwardFrontierAudit = true) :
    FirstPassageTriangleForwardCertificate where
  reached := exactForwardReachable
  first_mem := exactForward_initial_mem
  step_mem := by
    intro parent parentMember leftEdge rightEdge
      left_live right_live child_energy
    exact exactForward_child_mem_of_frontierAudit
      audit parent
        (carryState
          (descendShift parent.shift leftEdge.1 rightEdge.1)
          (edgeSource leftEdge.1) (edgeSource rightEdge.1))
      parentMember
      (child_mem_forwardChildren parent
        left_live right_live leftEdge rightEdge child_energy)
  terminal_good :=
    exactForward_terminal_good_of_frontierAudit audit

theorem exists_forwardCertificate_of_frontierAudit
    (audit : exactForwardFrontierAudit = true) :
    Nonempty FirstPassageTriangleForwardCertificate :=
  ⟨exactForwardCertificateOfFrontierAudit audit⟩

/-- Complete all-depth barycentric packing from the lower-workload audit. -/
theorem firstReturnBarycentricPacking_of_frontierAudit
    (audit : exactForwardFrontierAudit = true) :
    CAPFWindowFirstReturnTriangleFixedPoint.FirstReturnBarycentricPacking :=
  firstReturnBarycentricPackingOfForwardCertificate
    (exactForwardCertificateOfFrontierAudit audit)

end

end EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardFrontierAudit
