import EEPRH.HatHull.CAPGeneratedSeamDescent
import EEPRH.HatHull.CAPDirectedEdgePairRefinement
import EEPRH.AnalyticEEP.NativeCanonicalEulerNormalizedTileCarrier
import EEPRH.AnalyticEEP.NativeCanonicalEulerSameCurrentFoldGreen
import EEPRH.AnalyticEEP.NativeCanonicalEulerCorrectedBoundaryScaleFlux
import EEPRH.AnalyticEEP.NativeCanonicalEulerPhase5AlgebraicCollarBridge
import EEPRH.AnalyticEEP.NativeCanonicalEulerPhase5SameCurrentTrace
import EEPRH.AnalyticEEP.NativeCanonicalEulerPhysicalColouredGreenFiniteInterface

/-!
# Physical-collared Green execution checkpoint

This import-only audit freezes the exact boundary of the active
physical-collared Hat-hull route.

The first group consists of closed constructions already available on the
corrected tile-native carrier.  The second group records the two deliberately
uninhabited physical/finite interfaces.  The last group records the quotient
firewall: choice is used only after phase constancy on every chart fibre has
been proved, and generated-seam descent requires an independent exhaustion
theorem for the physical chart fibres.

No frontier enumeration is imported or run by this file.
-/

open EEPRH.HatHull
open EEPRH.HatHull.AnalyticEEP

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerPhysicalCollaredGreenCheckpointAudit

open NativeCanonicalEulerNormalizedTileCarrier
open NativeCanonicalEulerSameCurrentFoldGreen
open NativeCanonicalEulerCorrectedBoundaryScaleFlux
open NativeCanonicalEulerPhase5AlgebraicCollarBridge
open NativeCanonicalEulerPhase5SameCurrentTrace
open NativeCanonicalEulerPhysicalColouredGreenFiniteInterface

-- Closed corrected-carrier foundations.
#check normalizedAllDepthCarrier
#check sameCurrentFoldGreenProvenance
#check sameCurrentCorrectedBoundaryScaleFluxProvenance
#check phase5AlgebraicRoleScaleOccurrenceCertificate
#check hasPhase5SameCurrentRoleScaleTrace

-- Exact physical and positive finite gates which remain to be constructed.
#check CAPDirectedEdgePairRefinement.CAPDirectedEdgePairPhysicalCrosswalk
#check CanonicalEulerPositiveGreenApproximation

-- The completed premise-free suffix once the finite positive witness exists.
#check riemannHypothesis_of_finitePhysicalColouredGreen

-- Quotient/choice firewall: descent consumes independently proved fibre
-- constancy; generated seams consume an independently proved exhaustion of
-- the actual physical chart fibres.
#check CAPPhysicalHullScaffold.CAPQuotientOriginChart.PhaseConstantOnFibres
#check CAPPhysicalHullScaffold.CAPQuotientOriginChart.descendedTorusCoordinate
#check CAPGeneratedSeamDescent.SeamGeneratorsExhaustChartFibres
#check CAPGeneratedSeamDescent.phaseConstantOnFibres_of_generatedSeams

end NativeCanonicalEulerPhysicalCollaredGreenCheckpointAudit
end AnalyticEEP
end HatHull
end EEPRH
