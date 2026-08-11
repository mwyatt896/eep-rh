import EEPRH.AnalyticEEP.NativeGlobalEulerModeBoundary

/-! # Axiom audit for the global Euler-mode boundary -/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeGlobalEulerModeBoundaryAudit

open NativeGlobalEulerModeBoundary
open NativeRiemannReduction

example
    (hrealize : HasDiscreteGlobalEulerModeRealization) :
    NativeXiCriticalLineLaw :=
  nativeXiCriticalLine_of_discreteGlobalEulerModes hrealize

example
    (hrealize : HasDiscreteGlobalEulerModeRealization) :
    RiemannHypothesis :=
  riemannHypothesis_of_discreteGlobalEulerModes hrealize

#print axioms nativeXiCriticalLine_of_discreteGlobalEulerModes
#print axioms riemannHypothesis_of_discreteGlobalEulerModes

end NativeGlobalEulerModeBoundaryAudit
end AnalyticEEP
end HatHull
end EEPRH
