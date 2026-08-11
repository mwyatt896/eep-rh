import EEPRH.AnalyticEEP.NativeFoldCAPHermitianFredholmRealization

/-!
# Assumption audit for the Fold/CAP Hermitian/Fredholm realization

These commands expose the precise trusted kernel footprint of the operator
crosswalk.  No custom axiom, admission hypothesis, or spectral-convergence
oracle is used by the construction theorem.
-/

#print axioms
  EEPRH.Hat.AnalyticEEP.NativeFoldCAPHermitianFredholmRealization.finiteFoldCAPFredholmResponse_eq_finiteEulerTransferResponse

#print axioms
  EEPRH.Hat.AnalyticEEP.NativeFoldCAPHermitianFredholmRealization.finiteFoldCAPFredholmResponse_tendsto_eepXi

#print axioms
  EEPRH.Hat.AnalyticEEP.NativeFoldCAPHermitianFredholmRealization.foldCAPHermitianFredholmRealization
