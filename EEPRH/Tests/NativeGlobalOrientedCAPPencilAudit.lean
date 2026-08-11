import EEPRH.AnalyticEEP.NativeGlobalDiscreteCAPPencil

/-!
# Audit of the global oriented CAP pencil

The audit checks that the global carrier, unitary bilateral shift, symmetric
scale adjacency, positive CAP lift, and real-parameter mode consequence are
available without importing an RH premise.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeGlobalOrientedCAPPencilAudit

open NativeCenteredThetaGaugePencil
open NativeChiralCAPFiberHilbertLift
open NativeGlobalDiscreteCAPPencil

example :
    IsSymmetricCenteredPencil
      discreteGlobalOrientedOperatorPair.1
      discreteGlobalOrientedOperatorPair.2 :=
  discreteGlobalOrientedOperatorPair_symmetric

example : Function.Injective discreteGlobalOrientedOperatorPair.1 :=
  discreteGlobalGauge_injective

example (state : ComplexHatScaleHilbert) :
    ‖complexHatScaleAdjacency state‖ ≤ ‖state‖ :=
  norm_complexHatScaleAdjacency_le state

example
    {alpha : ℂ}
    {mode : CAPFiberDomain ComplexHatScaleHilbert}
    (hmode :
      IsCenteredPencilMode
        discreteGlobalOrientedOperatorPair.1
        discreteGlobalOrientedOperatorPair.2
        alpha mode)
    (hmode_ne : mode ≠ 0) :
    alpha.im = 0 :=
  centeredParameter_real_of_discreteGlobalMode hmode hmode_ne

#print axioms complexHatScaleAdjacency_symmetric
#print axioms norm_complexHatScaleAdjacency_le
#print axioms discreteGlobalOrientedOperatorPair_symmetric
#print axioms centeredParameter_real_of_discreteGlobalMode

end NativeGlobalOrientedCAPPencilAudit
end AnalyticEEP
end HatHull
end EEPRH
