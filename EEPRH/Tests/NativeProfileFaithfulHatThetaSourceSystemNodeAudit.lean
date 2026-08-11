import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceSystemNode

namespace EEPRH
namespace Tests
namespace NativeProfileFaithfulHatThetaSourceSystemNodeAudit

open HatHull.AnalyticEEP.NativeContinuousThetaCAPHilbertCarrier
open HatHull.AnalyticEEP.NativeProfileFaithfulHatThetaScaleMemoryColligation
open HatHull.AnalyticEEP.NativeProfileFaithfulHatThetaSourceSystemNode

#check thetaProfileScaleMemoryColligation_energy
#check thetaProfileScaleMemoryColligation_refined_emptyMemory
#check thetaProfileScaleMemoryColligation_routes_detail
#check thetaProfileOccurrenceP_sourceSeed
#check thetaSourceOccurrenceDetail_energy
#check thetaSourceOccurrenceDetail_ne_zero
#check thetaSourceSystemNode_eq
#check thetaSourceSystemNode_energy
#check thetaSourceSystemNodeOutput_coarsening
#check thetaSourceSystemNodeOutput_detail
#check thetaSourceSystemNode_energy_explicit

example
    (parent : ThetaProfileParentHilbert 0)
    (sourceProfile : ContinuousThetaCAPCoefficientHilbert) :
    thetaProfileScaleMemoryColligation 0
        (thetaSourceSystemNodeInput parent sourceProfile) =
      thetaSourceSystemNodeOutput parent sourceProfile := by
  exact thetaSourceSystemNode_eq parent sourceProfile

end NativeProfileFaithfulHatThetaSourceSystemNodeAudit
end Tests
end EEPRH

