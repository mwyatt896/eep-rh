import EEPRH.AnalyticEEP.NativeEulerMellinCrossCarrierFactorization

/-!
# Dependency audit for the native cross-carrier factorization

The first four prints audit unconditional geometry/Hilbert theorems.  The last
print audits the closed downstream implication; its explicit admission
argument is not manufactured by this file.
-/

open EEPRH HatHull AnalyticEEP
open EEPRH.HatHull.AnalyticEEP
  NativeEulerMellinCellwiseEmbedding
  NativeEulerMellinCrossCarrierFactorization

#print axioms
  NativeEulerMellinCellwiseEmbedding.norm_mellinCAPPureRefine
#print axioms
  NativeEulerMellinCrossCarrierFactorization.norm_mellinCAPJProjection_le
#print axioms
  NativeEulerMellinCrossCarrierFactorization.primitive_crossCarrier_factorization
#print axioms
  NativeEulerMellinCrossCarrierFactorization.weighted_eq_primitive_crossCarrier_iff_centered
#print axioms
  NativeEulerMellinCrossCarrierFactorization.nativeXiPrimitiveCrossCarrierAdmission_iff_criticalLine
#print axioms
  NativeEulerMellinCrossCarrierFactorization.riemannHypothesis_of_nativeXiPrimitiveCrossCarrierAdmission
