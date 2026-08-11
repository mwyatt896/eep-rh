import EEPRH.AnalyticEEP.NativeEulerCAPGradedScaleConnection

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPGradedScaleConnectionAudit

open NativeEulerCAPGradedScaleConnection

/-!
This audit records the trusted dependency boundary of the graded scale
connection.  Each printed theorem must depend only on Lean's ordinary
foundational axioms and the definitions/theorems imported from the
authenticated Hat/CAP development; none may depend on RH, centeredness, or a
forward-admission hypothesis.
-/

#print axioms degreeTwoOccurrenceP_W
#print axioms degreeThreeOccurrenceP_W
#print axioms degreeTwoOccurrenceW_fold
#print axioms degreeThreeOccurrenceW_fold
#print axioms gradedOccurrenceTransport_nativeTensorFold
#print axioms scaledDegreeTwoOccurrenceTransport_fold
#print axioms scaledDegreeThreeOccurrenceTransport_fold
#print axioms scaledGradedOccurrenceTransport_nativeTensorFold
#print axioms gradedOccurrenceCoarsen_scaledTransport
#print axioms degreeTwoCoarsen_scaled_eq_zero_iff
#print axioms degreeThreeCoarsen_scaled_eq_zero_iff
#print axioms degreeTwoOccurrenceDetail_W
#print axioms scaledDegreeTwo_contractive_iff
#print axioms hierarchyDegreeTwo_contractive_iff_upperHalf

end NativeEulerCAPGradedScaleConnectionAudit
end AnalyticEEP
end HatHull
end EEPRH
