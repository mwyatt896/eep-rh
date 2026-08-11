import EEPRH.HatHull.CAPFWindowFirstPassageCarryTable

/-!
# Trust audit for the exact stopped-CAP carry table

This file is deliberately separate from the construction.  It prints the
axiom dependencies of the two computed certificate facts and of the exported
injectivity theorem, so a build transcript records the precise trust boundary
without changing the proved interface.
-/

open EEPRH.HatHull.CAPFWindowFirstPassageCarryTable

#print axioms energyCanReachZero_fixed
#print axioms energy_excludes_first
#print axioms firstPassageFiniteWordCodeInjective_exactCarry

