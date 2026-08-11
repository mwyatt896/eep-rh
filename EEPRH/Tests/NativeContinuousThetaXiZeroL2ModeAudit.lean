import EEPRH.AnalyticEEP.NativeContinuousThetaXiZeroL2Mode

/-!
# Axiom audit for the closed Xi-zero `L²` mode
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaXiZeroL2ModeAudit

open NativeContinuousThetaXiZeroL2Mode

#print axioms norm_centeredThetaUpperMode_le
#print axioms norm_centeredThetaMode_le_of_nonpos
#print axioms integrable_sq_norm_centeredThetaMode_of_centeredXi
#print axioms memLp_two_centeredThetaMode_of_centeredXi
#print axioms centeredThetaModeLp_ne_zero

end NativeContinuousThetaXiZeroL2ModeAudit
end AnalyticEEP
end HatHull
end EEPRH
