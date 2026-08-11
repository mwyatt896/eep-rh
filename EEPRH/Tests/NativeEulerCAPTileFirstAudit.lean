import EEPRH.AnalyticEEP.NativeEulerCAPTileFirst

/-!
# Dependency audit for the tile-first Euler CAP carrier

This audit intentionally imports only the tile-first module and prints the
axioms of the load-bearing geometric statements.  In particular, no forward
admission, weighted completion, critical-line, or RH module is imported.
-/

open EEPRH.HatHull.AnalyticEEP.NativeEulerCAPTileFirst

#print axioms boundary2_capFaceSubstitutionOver
#print axioms boundary_closedCycleOneOver
#print axioms boundary_closedCycleTwoOver
#print axioms boundary_closedFaceCurrent
#print axioms refine_closedFaceCurrent
#print axioms eulerCAPFaceBoundary_refine
#print axioms refineEulerCAPLayer_totalCurrent
#print axioms ClosedCoordinateEulerCAPLayer.toLayer_refine
#print axioms CompletedEulerCAPCurrent.ofSeed
#print axioms CompletedEulerCAPCurrent.prefix
#print axioms ClosedCoordinateEulerCAPLayer.reciprocalCoordinates_refine
#print axioms CompletedClosedEulerCAPCurrent.ofSeed
#print axioms CompletedClosedEulerCAPCurrent.toCompletedCurrent
#print axioms CompletedClosedEulerCAPCurrent.reciprocalCoordinatesAt_succ
