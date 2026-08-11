import EEPRH.AnalyticEEP.NativeIntrinsicEulerCAPCurrent

/-!
# Audit of the intrinsic tile-first Euler current

The audited statements construct the Euler CAP seed and completed current,
then recover Xi and the Mellin mode as projections.  No admission,
critical-line, weighted-completion, or RH theorem is imported here.
-/

open EEPRH.HatHull.AnalyticEEP.NativeIntrinsicEulerCAPCurrent

#print axioms intrinsicEulerCAPSeed
#print axioms intrinsicEulerCAPCurrent
#print axioms closedCAPCoordinatesToReciprocal_roundtrip
#print axioms closedCAPCoordinatesToReciprocal_refine
#print axioms refineClosedCoordinates_phaseCompanion
#print axioms refinePhaseCompanion_reciprocalToPhaseCompanion
#print axioms refineClosedCoordinates_reciprocalToClosed
#print axioms intrinsicEulerCellReciprocalAt_succ
#print axioms intrinsicCAPReciprocalAt_succ
#print axioms intrinsicCAPOuterBoundary_eq_nativeXiEEP
#print axioms intrinsicCAPMellinAmplitude_eq
#print axioms intrinsicCAPMellinMode_eq
#print axioms intrinsicEulerCAPCurrent_scale
