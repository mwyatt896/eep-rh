import EEPRH.AnalyticEEP.NativeCanonicalEulerCorrectedBoundaryScaleFlux
import EEPRH.AnalyticEEP.NativeCanonicalEulerNormalizedClosingInterface
import EEPRH.Tests.NativeCanonicalEulerAnalyticOccurrenceGreenObstructionAudit

/-!
# Axiom audit for the corrected canonical Euler carrier checkpoint

These commands audit the strongest unconditional constructions in the current
corrected-carrier checkpoint.  They deliberately do not print a theorem of
type `RiemannHypothesis`, because no such premise-free terminal theorem has
yet been constructed on this route.
-/

open EEPRH.HatHull.AnalyticEEP

#print axioms
  NativeCanonicalEulerNormalizedTileCarrier.normalizedAllDepthCarrier

#print axioms
  NativeCanonicalEulerSameCurrentFoldGreen.carrierFoldScaleCollarGreenIdentity

#print axioms
  NativeCanonicalEulerCorrectedBoundaryScaleFlux.sameCurrentCorrectedBoundaryScaleFluxProvenance

#print axioms
  NativeCanonicalEulerNormalizedClosingInterface.normalizedClosingInterface

#print axioms
  NativeCanonicalEulerAnalyticOccurrenceGreenObstructionAudit.not_both_reflected_residuals_vanish
