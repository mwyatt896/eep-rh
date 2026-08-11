import EEPRH.AnalyticEEP.NativeEulerCAPGradedGreenColligation

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPGradedGreenColligationAudit

open NativeEulerCAPGradedGreenColligation

/-!
Dependency audit for the graded Green colligation.  The unconditional
one-cell ledger must not depend on centeredness, a Xi-zero hypothesis, a
forward-admission premise, or a square-root detail.  The final flux-matching
theorem deliberately reports its exact closed-boundary logical strength.
-/

#print axioms norm_gradedGreenDetail_sq
#print axioms signedGreenFlux_gradedGreenPort
#print axioms gradedGreen_oneCellIdentity
#print axioms gradedGreen_augmentedLosslessBalance
#print axioms hierarchyGradedGreenDetail_eq_zero_iff_centered
#print axioms canonicalEulerSourceFlux_eq_zero_of_boundary_zero
#print axioms gradedArithmeticCAPFluxMatch_iff_centered_of_boundary_zero
#print axioms rawFiveRoleSourceReservoir_rejected_at_center

end NativeEulerCAPGradedGreenColligationAudit
end AnalyticEEP
end HatHull
end EEPRH
