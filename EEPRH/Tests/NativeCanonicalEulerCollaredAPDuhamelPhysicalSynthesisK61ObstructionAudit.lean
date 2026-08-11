import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPDuhamelPhysicalSynthesisK61Obstruction

/-!
# Focused axiom audit for the Gate K6.1 synthesis stop condition

The audited module constructs the maximal bounded phase-5 synthesis
determined by K6.0C and proves, using a second exact legal occurrence, that
it is not injective.  It does not assert that every future collar-aware
synthesis is impossible; it proves that the presently authenticated local
data are insufficient for the requested range inverse.
-/

open EEPRH.HatHull.AnalyticEEP
open NativeCanonicalEulerCollaredAPDuhamelPhysicalSynthesisK61Obstruction

#check k61AlternateContinuousOccurrenceAddress_legal
#check k61AlternateContinuousOccurrenceAddress_ne_primary
#check k61Phase5OccurrenceRead
#check k61Phase5OnlySynthesis
#check norm_k61Phase5OnlySynthesis_le
#check k61AlternateOccurrenceVector_ne_zero
#check k61Phase5OnlySynthesis_alternate_eq_zero
#check k61ConcreteNonzeroCoefficientProfile_ne_zero
#check k61ConcreteNonzeroPositiveProfile_ne_zero
#check not_injective_k61Phase5OnlySynthesis
#check k61PhysicalSynthesisObstructionCertificate

#print axioms k61AlternateContinuousOccurrenceAddress_legal
#print axioms k61AlternateContinuousOccurrenceAddress_ne_primary
#print axioms norm_k61Phase5OnlySynthesis_le
#print axioms k61AlternateOccurrenceVector_ne_zero
#print axioms k61Phase5OnlySynthesis_alternate_eq_zero
#print axioms k61ConcreteNonzeroCoefficientProfile_ne_zero
#print axioms k61ConcreteNonzeroPositiveProfile_ne_zero
#print axioms not_injective_k61Phase5OnlySynthesis
#print axioms k61PhysicalSynthesisObstructionCertificate
