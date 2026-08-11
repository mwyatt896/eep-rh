import EEPRH.AnalyticEEP.NativeEulerAPPrimeLogGenerator

/-! # Axiom audit: fixed prime logarithmic generator -/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPPrimeLogGeneratorAudit

open NativeEulerAPPrimeLogGenerator

#print axioms primeLogGeneratorMatrix_isHermitian
#print axioms primeLogSemigroupMatrix_eq_primeTransferMatrix
#print axioms det_primeLogRegularizedMatrix
#print axioms primeSourceSchurBlock_eq_logSemigroupBlock

end NativeEulerAPPrimeLogGeneratorAudit
end AnalyticEEP
end HatHull
end EEPRH
