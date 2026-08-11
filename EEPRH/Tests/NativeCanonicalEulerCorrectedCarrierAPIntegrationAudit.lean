import EEPRH.Tests.NativeCanonicalEulerCorrectedCarrierAxiomAudit
import EEPRH.Tests.CAPAPDirectedWordsAudit
import EEPRH.Tests.CAPAPOrientedCellularChainsAudit
import EEPRH.Tests.CAPDirectedEdgeCollarAmbiguityAudit

/-!
# Focused integration audit for the corrected carrier and AP layers

This bounded audit verifies that the normalized tile-native carrier, its
same-current Fold/Green and closing interfaces, the ordered AP words, the
integral pre-Fourier chain square, and the exact physical-collar ambiguity
certificate coexist in one import graph.

It deliberately does not construct the uninhabited physical collar/refinement
certificate and therefore does not state an unconditional RH theorem.
-/

open EEPRH.HatHull
open EEPRH.HatHull.AnalyticEEP

#check NativeCanonicalEulerNormalizedTileCarrier.normalizedAllDepthCarrier
#check NativeCanonicalEulerSameCurrentFoldGreen.sameCurrentFoldGreenProvenance
#check NativeCanonicalEulerNormalizedClosingInterface.normalizedClosingInterface
#check CAPAPDirectedWords.orderedDirectedWords_boundary2_chainMap
#check CAPAPOrientedCellularChains.boundary2Integral_substitution_chainMap
#check CAPDirectedEdgeCollarAmbiguity.HMiddleBacktrackCollarCertificate

#print axioms
  NativeCanonicalEulerNormalizedClosingInterface.normalizedClosingInterface

#print axioms
  CAPAPDirectedWords.orderedDirectedWords_boundary2_chainMap

#print axioms
  CAPAPOrientedCellularChains.boundary2Integral_substitution_chainMap

