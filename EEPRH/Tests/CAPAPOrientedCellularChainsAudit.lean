import EEPRH.HatHull.CAPAPOrientedCellularChains

/-!
# Trust audit for the integral oriented CAP AP chain complex

This audit checks the 27/24 generator counts, the encoded half-turn relation,
the exact integral cellular square, and all three Fourier intertwiners.  The
module deliberately contains no physical collar-owner certificate.
-/

open EEPRH.HatHull.CAPAPOrientedCellularChains

#check OrientedEdgeGenerator
#check OrientedFaceGenerator

#print axioms card_orientedEdgeGenerator
#print axioms card_orientedFaceGenerator
#print axioms oppositeLongLetter_chain
#print axioms directedLetterGenerator_reverseDirectedEdgeLetter
#print axioms directedLetterCoefficient_reverseDirectedEdgeLetter
#print axioms reverseDirectedEdgeLetter_chain
#print axioms substitutedH_middle_backtrack_integralChain
#print axioms boundary2Integral_substitution_chainMap_entry
#print axioms boundary2Integral_substitution_chainMap
#print axioms edgeFourier_boundary2Integral
#print axioms edgeFourier_substitution1Integral
#print axioms faceFourier_substitution2Integral
#print axioms fourierSector_boundary2_substitution_chainMap
