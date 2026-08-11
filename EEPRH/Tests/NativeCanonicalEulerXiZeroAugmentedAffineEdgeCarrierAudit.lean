import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroAugmentedAffineEdgeCarrier

namespace EEPRH.HatHull.AnalyticEEP
namespace NativeCanonicalEulerXiZeroAugmentedAffineEdgeCarrier

#check StationaryHSourceEdgeFiber
#check AugmentedAffineEdgeState
#check AugmentedAffineEdgeCurrent
#check IsPhysicalAugmentedAffineEdgeCurrent
#check canonicalAugmentedAffineEdgeCurrent
#check canonicalAugmentedAffineEdgeCurrent_isPhysical
#check augmentedAffineForgetK4_canonical
#check augmentedAffineForgetK4_eq_zero
#check augmentedAffineForgetK5_canonical
#check stationaryHSourceOccurrenceInsertion
#check stationaryHPositiveBoundaryRead
#check stationaryHPositiveBoundaryRead_canonical
#check stationaryHPositiveBoundaryRead_canonicalAugmented

#synth NormedAddCommGroup AugmentedAffineEdgeState
#synth Module ℂ AugmentedAffineEdgeState
#synth NormedSpace ℂ AugmentedAffineEdgeState

/-!
The legacy edge-profile function space does not currently carry a Mathlib
`InnerProductSpace` instance.  This audit intentionally checks only the honest
normed complex-module structure.  The finite Hilbert realization needed by the
later metric gate must be constructed explicitly (for example through `PiLp 2`)
rather than inferred here.
-/

#print axioms canonicalAugmentedAffineEdgeCurrent_isPhysical
#print axioms augmentedAffineForgetK4_canonical
#print axioms augmentedAffineForgetK4_eq_zero
#print axioms augmentedAffineForgetK5_canonical
#print axioms stationaryHPositiveBoundaryRead_canonical
#print axioms stationaryHPositiveBoundaryRead_canonicalAugmented

end NativeCanonicalEulerXiZeroAugmentedAffineEdgeCarrier
end EEPRH.HatHull.AnalyticEEP
