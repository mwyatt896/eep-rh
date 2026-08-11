import EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardTable

/-!
# Streaming native audit for the exact forward triangle carrier

This experimental module replaces the allocation-heavy fixed-point check

`forwardClosureStep exactForwardReachable == exactForwardReachable`

with one streaming traversal of the already materialized carrier.  For each
reached state it checks simultaneously that

* every legal energy-bounded stopped child is already in the carrier; and
* every terminal state satisfies the exact three-normal triangle predicate.

The native Boolean is deliberately left unevaluated in this module.  All
lemmas below are symbolic: once a single equality
`exactForwardStreamingAudit = true` is supplied, they package the table as a
`FirstPassageTriangleForwardCertificate` and hence recover the existing
all-depth theorem chain.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardStreamingAudit

open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPFWindowFirstReturn
open CAPFWindowFirstPassageCarryCertificate
open CAPFWindowFirstPassageCarryTable
open CAPFWindowFirstPassageTriangleBadStateTable
open CAPFWindowFirstPassageTriangleForwardTable

noncomputable section

set_option maxRecDepth 100000

/- The hash must agree extensionally with the hash used to construct
`exactForwardReachable`; hash sets do not store the hash function. -/
local instance : Hashable CAPWindowContactState where
  hash state :=
    mixHash (hash (forwardWindowClassHashCode state.left))
      (mixHash (hash (forwardWindowClassHashCode state.right))
        (mixHash (hash state.shift.re.re)
          (mixHash (hash state.shift.re.im)
            (mixHash (hash state.shift.im.re)
              (hash state.shift.im.im)))))

/-! ## One-pass Boolean -/

/-- Local streaming check at one reached state.  Child closure is checked
before the terminal predicate so no second carrier traversal is required. -/
def forwardStreamingGoodAt
    (reached : Std.HashSet CAPWindowContactState)
    (state : CAPWindowContactState) : Bool :=
  ((forwardChildren state).all fun child =>
      decide (child ∈ reached)) &&
    forwardTerminalGoodAt state

/-- One streaming Boolean over the exact six-round carrier. -/
def exactForwardStreamingAudit : Bool :=
  exactForwardReachable.toList.all
    (forwardStreamingGoodAt exactForwardReachable)

/-! ## Symbolic extraction -/

theorem forwardStreamingGoodAt_of_audit
    (audit : exactForwardStreamingAudit = true)
    (state : CAPWindowContactState)
    (member : state ∈ exactForwardReachable) :
    forwardStreamingGoodAt exactForwardReachable state = true := by
  exact (List.all_eq_true.mp audit) state
    ((Std.HashSet.mem_toList
      (m := exactForwardReachable) (k := state)).2 member)

/-- Streaming child closure is exactly the `step_mem` information needed by
the abstract forward certificate. -/
theorem exactForward_child_mem_of_streamingAudit
    (audit : exactForwardStreamingAudit = true)
    (parent child : CAPWindowContactState)
    (parentMember : parent ∈ exactForwardReachable)
    (childMember : child ∈ forwardChildren parent) :
    child ∈ exactForwardReachable := by
  have localGood :=
    forwardStreamingGoodAt_of_audit audit parent parentMember
  simp only [forwardStreamingGoodAt, Bool.and_eq_true] at localGood
  have childrenGood :
      (forwardChildren parent).all
          (fun candidate => decide (candidate ∈ exactForwardReachable)) =
        true :=
    localGood.1
  have childGood :=
    (List.all_eq_true.mp childrenGood) child childMember
  simpa only [decide_eq_true_eq] using childGood

/-- The same streaming bit supplies exact terminal separation. -/
theorem exactForward_terminal_good_of_streamingAudit
    (audit : exactForwardStreamingAudit = true)
    (state : CAPWindowContactState)
    (member : state ∈ exactForwardReachable)
    (terminal : state.left = f0WindowClass ∨
      state.right = f0WindowClass) :
    triangleGapExactBool state = true := by
  have localGood :=
    forwardStreamingGoodAt_of_audit audit state member
  simp only [forwardStreamingGoodAt, Bool.and_eq_true] at localGood
  have terminalGood : forwardTerminalGoodAt state = true :=
    localGood.2
  simpa [forwardTerminalGoodAt, terminal] using terminalGood

/-- A successful one-pass audit packages the same all-depth symbolic
certificate as the allocation-heavy fixed-point comparison. -/
def exactForwardCertificateOfStreamingAudit
    (audit : exactForwardStreamingAudit = true) :
    FirstPassageTriangleForwardCertificate where
  reached := exactForwardReachable
  first_mem := exactForward_initial_mem
  step_mem := by
    intro parent parentMember leftEdge rightEdge
      left_live right_live child_energy
    exact exactForward_child_mem_of_streamingAudit
      audit parent
        (carryState
          (descendShift parent.shift leftEdge.1 rightEdge.1)
          (edgeSource leftEdge.1) (edgeSource rightEdge.1))
      parentMember
      (child_mem_forwardChildren parent
        left_live right_live leftEdge rightEdge child_energy)
  terminal_good :=
    exactForward_terminal_good_of_streamingAudit audit

/-- Direct symbolic extraction target requested by the experiment. -/
theorem exists_forwardCertificate_of_streamingAudit
    (audit : exactForwardStreamingAudit = true) :
    Nonempty FirstPassageTriangleForwardCertificate :=
  ⟨exactForwardCertificateOfStreamingAudit audit⟩

/-- The streaming audit retains the complete all-depth packing consequence;
no fixed-point equality or carrier-cardinality premise is used. -/
theorem firstReturnBarycentricPacking_of_streamingAudit
    (audit : exactForwardStreamingAudit = true) :
    CAPFWindowFirstReturnTriangleFixedPoint.FirstReturnBarycentricPacking :=
  firstReturnBarycentricPackingOfForwardCertificate
    (exactForwardCertificateOfStreamingAudit audit)

end

end EEPRH.HatHull.CAPFWindowFirstPassageTriangleForwardStreamingAudit
