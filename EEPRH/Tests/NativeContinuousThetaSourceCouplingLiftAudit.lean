import EEPRH.AnalyticEEP.NativeContinuousThetaSourceCouplingLift

/-!
# Axiom audit for the continuous theta source-coupling lift

This audit checks the finite positive-Hilbert lift and the exact assembly
boundary against the unmodified CAP companion.  Every declaration below must
depend only on ordinary foundational/classical axioms already admitted by
Mathlib; no critical-line, passivity, universal-admission, or RH premise is
hidden in the lift.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaSourceCouplingLiftAudit

open NativeContinuousThetaSourceCouplingLift

#print axioms thetaSourceConnectionRoleFiber_agrees
#print axioms thetaSourceConnectionRoleFiber_symmetric
#print axioms thetaSourceConnectionCoefficientFiber_commutes_positiveEmbedding
#print axioms thetaSourceConnectionCoefficientFiber_symmetric
#print axioms exists_closed_source_port_not_bareCAPCompanion
#print axioms closed_source_port_does_not_imply_bare_companion_mode

end NativeContinuousThetaSourceCouplingLiftAudit
end AnalyticEEP
end HatHull
end EEPRH
