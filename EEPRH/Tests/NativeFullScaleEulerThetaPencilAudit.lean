import EEPRH.AnalyticEEP.NativeFullScaleEulerThetaPencil

/-!
# Axiom audit for the full-scale Euler--theta CAP repair

The audit checks the concrete profile construction, the pointwise
differential equation, the injective CAP lift, and the final conditional
critical-line route separately.
-/

open EEPRH.HatHull.AnalyticEEP
open NativeFullScaleEulerThetaPencil

#print axioms fullScaleCutEvaluation_mode
#print axioms fullScaleCAPPositiveEmbedding_injective
#print axioms centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero
#print axioms fullScaleEulerThetaMode_equation
#print axioms FullScaleEulerThetaHilbertCompletion.nativeXiCriticalLine
#print axioms FullScaleEulerThetaHilbertCompletion.riemannHypothesis

