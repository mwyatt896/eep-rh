import EEPRH.HatHull.CAPAPDirectedWords

/-!
# Trust audit for the abstract ordered CAP AP words

This audit is separate from the physical collar-occurrence audit.  It checks
the ordered word transcription, both abelianizations, the formal `H`
backtrack, and the exact degree-2-to-degree-1 chain-map square.
-/

open EEPRH.HatHull.CAPAPDirectedWords

#print axioms edgeWordAbelianization_eq_substitution1
#print axioms faceWordAbelianization_eq_boundary2
#print axioms substitutedFaceBoundaryWord_lengths
#print axioms substitutedH_middle_backtrack
#print axioms substitutedH_middle_backtrack_abelianizes_zero
#print axioms substitutedFaceWordAbelianization_eq_edge_mul_boundary
#print axioms orderedDirectedWords_boundary2_chainMap
#print axioms substitutedFaceWords_eq_faceSubstitution_boundary
