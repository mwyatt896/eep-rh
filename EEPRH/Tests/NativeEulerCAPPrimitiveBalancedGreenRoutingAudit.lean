import EEPRH.AnalyticEEP.NativeEulerCAPPrimitiveBalancedGreenRouting

/-!
# Axiom audit for the primitive balanced Green route

The carrier, its source provenance, and the exact finite verification
boundary must depend only on ordinary Lean/Mathlib foundations.  In
particular, no RH or critical-line proposition is an axiom of the route.
-/

open EEPRH HatHull AnalyticEEP
open NativeEulerCAPPrimitiveBalancedGreenRouting

#print axioms primitiveBalancedGreenRouting_coarsening
#print axioms primitiveBalancedGreenDetail_coarsening
#print axioms primitiveBalancedGreenRouting_energy
#print axioms primitiveBalancedGreen_boundary_eq_foldTangent
#print axioms primitiveBalancedGreenDetail_eq_zero_of_boundary_zero
#print axioms primitiveBalancedOneCellGreenLaw_iff_mismatch_zero
#print axioms primitiveBalancedGreenMismatch_of_boundary_zero
#print axioms primitiveBalancedOneCellGreenLaw_iff_match
#print axioms primitiveBalancedOneCellGreenLaw_of_centered_boundary_zero
#print axioms centered_of_primitiveBalancedOneCellGreenLaw_of_boundary_zero
#print axioms primitiveBalancedOneCellGreenLaw_iff_centered_of_boundary_zero
