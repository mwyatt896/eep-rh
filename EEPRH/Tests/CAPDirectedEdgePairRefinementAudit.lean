import EEPRH.HatHull.CAPDirectedEdgePairRefinement

/-!
# Trust audit for the finite CAP directed-edge pair refinement

This audit prints the dependencies of the finite, exact statements.  The
physical-hull/fractile crosswalk is checked only as a type; no inhabitant is
postulated or constructed.
-/

open EEPRH.HatHull.CAPDirectedEdgePairRefinement

#check CAPDirectedEdgePairPhysicalCrosswalk

#print axioms capPointedTileToPlacedMeta_toPointed
#print axioms hMiddleSeedPair_has_X_contact
#print axioms hMiddleFirstChildContactPairs_length
#print axioms hMiddleFirstXContactPairs_length
#print axioms hMiddleFirstFHContactPairs_length
#print axioms hMiddleFirstAddressStep_preservesFH
#print axioms hMiddleLoopAddressStep_preservesFH
#print axioms hMiddlePairAddress_eventually_constant
#print axioms hMiddleFirstFHContactPairs_eq_selected
#print axioms hMiddleFirstRefinement_eq_recurrentState
#print axioms hMiddleRecurrentState_refines_to_self
#print axioms hMiddleRecurrentStateA_contactLedger
#print axioms hMiddleRecurrentStateB_contactLedger
#print axioms hMiddleRecurrentOrbit_eq
#print axioms hMiddleRecurrentOrbit_has_X_contact
#print axioms hMiddleNormalizedContactCarrier_reachable_in_three
#print axioms hMiddleNormalizedContactCarrier_length
#print axioms hMiddleNormalizedContactCarrier_nodup
#print axioms hMiddleNormalizedContactCarrier_closed
#print axioms hMiddleNormalizedContactCarrier_selfLoop_count
#print axioms hMiddleNormalizedContactCarrier_kind_pairs
