import EEPRH.HatHull.CAPFWindowFirstPassageCarryTable

/-!
# Kernel-reduction prototype for the stopped-CAP carry table

This file is intentionally not imported by the construction.  It tests
whether the two large finite checks can be replayed by Lean's kernel rather
than admitted through the native-code evaluation boundary.
-/

namespace EEPRH.Tests.CAPFWindowFirstPassageCarryKernelPrototype

open EEPRH.HatHull.CAPFWindowFirstPassageCarryTable
open EEPRH.HatHull.CAPWindowContactScaffold

/-- The table's local structural hash, repeated verbatim for the audit. -/
local instance : Hashable CAPWindowContactState where
  hash state :=
    mixHash (hash (windowClassHashCode state.left))
      (mixHash (hash (windowClassHashCode state.right))
        (mixHash (hash state.shift.re.re)
          (mixHash (hash state.shift.re.im)
            (mixHash (hash state.shift.im.re)
              (hash state.shift.im.im)))))

/--
Kernel-only `decide` cannot evaluate the fixed-point equality because the
standard-library hash-map primitives are intentionally marked
`@[cbv_opaque]`.  The first practical replacement is therefore to prove the
non-computational certificate fields structurally.  This removes the native
axiom from the terminal seed immediately and illustrates the form of the
eventual generated closure certificate.
-/
theorem zero_mem_reverseCarryClosureAt_kernel
    (rounds : ℕ) :
    zeroCarryState ∈ reverseCarryClosureAt rounds := by
  induction rounds with
  | zero =>
      exact Std.HashSet.mem_insert_self
  | succ rounds inductionHypothesis =>
      rw [reverseCarryClosureAt, Function.iterate_succ_apply']
      apply mem_reverseCarryClosureStep_of_mem
      simpa [reverseCarryClosureAt] using inductionHypothesis

theorem zero_mem_energyCanReachZero_kernel :
    zeroCarryState ∈ energyCanReachZero := by
  exact zero_mem_reverseCarryClosureAt_kernel 7

#print axioms zero_mem_energyCanReachZero_kernel

end EEPRH.Tests.CAPFWindowFirstPassageCarryKernelPrototype
