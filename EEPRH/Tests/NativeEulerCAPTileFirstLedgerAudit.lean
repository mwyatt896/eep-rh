import EEPRH.AnalyticEEP.NativeEulerCAPTileFirstLedger

/-!
# Axiom audit for the tile-first Euler CAP ledger

The audited theorems construct both scale channels from the concrete CAP
current, prove the raw positive-energy law, and identify the remaining
parameter-weighted admission statement.  No admission or RH hypothesis is an
argument to the structural and raw-energy theorems.
-/

open EEPRH.HatHull.AnalyticEEP.NativeEulerCAPTileFirstLedger

#print axioms intrinsicCAPSpectralCurrentAt_succ
#print axioms intrinsicCAPSpectralCurrentAt_zero_expanding
#print axioms intrinsicCAPSpectralCurrentAt_zero_contracting
#print axioms intrinsic_zero_annihilates_expandingCAP
#print axioms intrinsic_zero_preserves_contractingCAP
#print axioms intrinsicCAPSpectralCurrentAt_one_of_zero
#print axioms aggregateCAPEnergy_reciprocalCAPSubstitution
#print axioms aggregateCAPEnergy_one_at_zero
#print axioms tileDerivedMellin_forward_contractive_iff
#print axioms weightedMellin_ne_rawCAP_at_right_zero
#print axioms tileFirst_forwardAdmission_iff_criticalLine
