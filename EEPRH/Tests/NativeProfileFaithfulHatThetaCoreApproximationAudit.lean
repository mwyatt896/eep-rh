import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaCoreApproximation

/-!
# Audit: profile-faithful Hat--theta core approximation

This audit checks the unconditional half of the completed-graph program:
genuine Schwartz-core profiles are carried by authenticated Hat cylinders and
their positive readouts converge in norm to the canonical Xi-zero theta state.
No operator-residual convergence is included in these declarations.
-/

open EEPRH
open EEPRH.HatHull
open EEPRH.HatHull.AnalyticEEP
open EEPRH.HatHull.AnalyticEEP.NativeProfileFaithfulHatThetaCoreApproximation

#check CanonicalThetaCoreNormApproximation
#check exists_canonicalThetaCoreNormApproximation
#check coreCoefficientProfile
#check canonicalThetaCoreHatApproximation
#check canonicalThetaCoreHatApproximation_toPositive
#check canonicalThetaCoreHatApproximation_tendsto

#print axioms exists_canonicalThetaCoreNormApproximation
#print axioms canonicalThetaCoreHatApproximation_toPositive
#print axioms canonicalThetaCoreHatApproximation_tendsto
