import EEPRH.AnalyticEEP.NativeHatCAPSignedPickConnection

/-!
# Audit: signed Hat/CAP Pick connection

This audit checks that the finite projective parent/shell identity, the
compatibility-defect energy estimate, and the vanishing-defect completion
theorem are present as ordinary Lean theorems and do not depend on newly
introduced axioms.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatCAPSignedPickConnection

#print axioms hatProjectiveStep_cross_difference
#print axioms pickNumerator_hatProjectiveStep
#print axioms child_pickNumerator_eq_parent_add_shell
#print axioms signedFeatureEnergy_lower_bound
#print axioms signedFeatureEnergy_limit_nonnegative_of_defect_tendsto_zero
#print axioms exists_contractiveRouting_with_negative_signedEnergy

end NativeHatCAPSignedPickConnection
end AnalyticEEP
end HatHull
end EEPRH
