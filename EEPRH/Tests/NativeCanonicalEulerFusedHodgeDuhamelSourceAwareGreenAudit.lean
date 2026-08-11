import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelSourceAwareGreen

/-!
# Axiom audit for the fused source-aware Duhamel Green law

The rejected two-term mixed-trace closure omitted the affine theta source.
This audit records the corrected, unconditional finite identity on one fused
arithmetic--geometry--topology carrier:

`return trace + positive bulk + endpoint collar = root/source trace`.

No Xi zero, admission, critical-line, passivity, or RH premise occurs.
-/

open EEPRH.HatHull.AnalyticEEP
open NativeCanonicalEulerFusedHodgeDuhamelSourceAwareGreen

#check canonicalFusedThetaDuhamelFiniteNormal_eq_scaleDefect
#check canonicalFusedThetaDuhamelFinitePhysicalEnergy_eq_root_sub_return
#check canonicalFusedThetaDuhamelFiniteReturn_add_energy_eq_root
#check canonicalFusedThetaDuhamelFiniteReturn_add_bulk_add_endpoint_eq_root
#check canonicalFusedThetaDuhamelFiniteSourceAwareResidual_eq_zero
#check canonicalFusedThetaDuhamelSourceAwareGreenCertificate

#print axioms canonicalFusedThetaDuhamelFiniteNormal_eq_scaleDefect
#print axioms canonicalFusedThetaDuhamelFinitePhysicalEnergy_eq_root_sub_return
#print axioms canonicalFusedThetaDuhamelFiniteReturn_add_energy_eq_root
#print axioms canonicalFusedThetaDuhamelFiniteReturn_add_bulk_add_endpoint_eq_root
#print axioms canonicalFusedThetaDuhamelFiniteSourceAwareResidual_eq_zero
#print axioms canonicalFusedThetaDuhamelSourceAwareGreenCertificate
