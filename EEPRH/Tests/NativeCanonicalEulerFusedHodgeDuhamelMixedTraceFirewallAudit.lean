import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelMixedTraceFirewall

/-!
# Axiom audit for the Duhamel mixed-trace firewall

This focused audit records the decisive correction to the proposed
two-term Stokes closure.  At any actual native Xi zero, that closure would
erase the affine theta source and force the explicit nonzero theta mode to
be both periodic along a positive logarithmic Hat step and decaying at the
upper end.  Hence the closure is impossible at such a zero.
-/

open EEPRH.HatHull.AnalyticEEP
open NativeCanonicalEulerFusedHodgeDuhamelMixedTraceFirewall

#check centeredThetaMode_tendsto_atTop_of_centeredXi
#check thetaDuhamelEnergyFiber_eq_zero_of_completedMemory_eq_zero
#check centeredThetaMode_pointwiseScaleEigen_of_closure
#check norm_centeredThetaMode_periodic_of_closure
#check centeredThetaMode_eq_zero_of_periodic_of_tendsto
#check not_duhamelPhysicalStokesClosure_of_nativeXiZero

#print axioms centeredThetaMode_tendsto_atTop_of_centeredXi
#print axioms thetaDuhamelEnergyFiber_eq_zero_of_completedMemory_eq_zero
#print axioms centeredThetaMode_pointwiseScaleEigen_of_closure
#print axioms norm_centeredThetaMode_periodic_of_closure
#print axioms centeredThetaMode_eq_zero_of_periodic_of_tendsto
#print axioms not_duhamelPhysicalStokesClosure_of_nativeXiZero
