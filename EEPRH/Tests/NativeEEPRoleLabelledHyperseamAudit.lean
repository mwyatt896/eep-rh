import EEPRH.AnalyticEEP.NativeEEPRoleLabelledHyperseam

/-! Focused audit for the role-labelled typed EEP hyperseam. -/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPRoleLabelledHyperseamAudit

open NativeEEPRoleLabelledHyperseam

#check EEPPortRole
#check TypedEEPPort
#check EEPAtomicHyperseam
#check EEPAtomicHyperseam.no_prime_pole_to_collar
#check EEPAtomicHyperseam.reflect_reflect_heq
#check canonicalEEPRoleState_satisfies
#check normalizedEEPRoleStateAt_eq
#check normalizedEEPRoleStateAt_satisfies
#check EEPHyperseamAt.recover_refine
#check EEPHyperseamAt.satisfies_refine_iff
#check authenticated_refinement_preserves_typed_hyperseam

#print axioms EEPAtomicHyperseam.no_prime_pole_to_collar
#print axioms canonicalEEPRoleState_satisfies
#print axioms authenticated_refinement_preserves_typed_hyperseam

end NativeEEPRoleLabelledHyperseamAudit
end AnalyticEEP
end HatHull
end EEPRH
