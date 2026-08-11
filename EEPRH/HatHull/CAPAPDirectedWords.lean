import EEPRH.HatHull.CAPAPFaceSubstitution

/-!
# Ordered directed words in the CAP Anderson--Putnam complex

The source figures determine two abstract cellular layers without choosing a
physical collar occurrence:

* five ordered signed edge-substitution words in `A/B/X/F/L`; and
* four ordered signed face-boundary words in `T/H/P/F` order.

This file records those words, proves that their abelianizations are exactly
the published matrices `AP.substitution1` and `AP.boundary2`, expands the face
boundaries by the ordered edge substitution, and reuses the occurrence-derived
face substitution to prove the exact degree-2-to-degree-1 chain-map square

`∂₂ σ₂ = σ₁ ∂₂`.

In particular, the middle two terms of the expanded `H` word are formally the
authenticated adjacent backtrack `[-X,+X]`.  That abstract cancellation needs
no physical tile owner.  This module does not label any term by a child or
collar occurrence and does not claim the separate degree-1-to-degree-0
substitution square, for which the repository has no vertex-substitution map.
-/

namespace EEPRH
namespace HatHull
namespace CAPAPDirectedWords

open CAPAPFaceSubstitution

noncomputable section

/-- One signed, sixfold-rotated AP edge letter. -/
structure APDirectedEdgeLetter where
  edge : AP.Edge
  rotation : Fin 6
  reversed : Bool
  deriving DecidableEq, Repr

/-- A positively traversed rotated AP edge. -/
def positiveLetter
    (edge : AP.Edge)
    (rotation : Fin 6) : APDirectedEdgeLetter :=
  { edge := edge
    rotation := rotation
    reversed := false }

/-- A negatively traversed rotated AP edge. -/
def negativeLetter
    (edge : AP.Edge)
    (rotation : Fin 6) : APDirectedEdgeLetter :=
  { edge := edge
    rotation := rotation
    reversed := true }

/-- Coefficient `±ξ^k` carried by one directed letter. -/
def APDirectedEdgeLetter.weight
    (letter : APDirectedEdgeLetter) : AP.XiCoeff ℤ :=
  if letter.reversed then
    -(AP.xi ^ letter.rotation.1)
  else
    AP.xi ^ letter.rotation.1

/-- Sum the signed coefficients of one requested edge type in a word. -/
def abelianizeDirectedWord
    (word : List APDirectedEdgeLetter)
    (edge : AP.Edge) : AP.XiCoeff ℤ :=
  (word.map fun letter =>
    if letter.edge = edge then letter.weight else 0).sum

/-! ## Five ordered edge words -/

/--
The ordered edge substitution read in the positive direction of each thick
reference edge in `edges0.pdf`.
-/
def orderedEdgeWord : AP.Edge → List APDirectedEdgeLetter
  | 0 =>
      [positiveLetter 1 0,
       positiveLetter 2 0,
       negativeLetter 2 4]
  | 1 =>
      [positiveLetter 2 1,
       negativeLetter 2 3,
       positiveLetter 0 0]
  | 2 =>
      [positiveLetter 2 5,
       negativeLetter 2 3,
       positiveLetter 4 0,
       positiveLetter 2 0,
       negativeLetter 3 4]
  | 3 =>
      [negativeLetter 2 3,
       positiveLetter 4 0,
       positiveLetter 2 0,
       negativeLetter 3 4]
  | 4 =>
      [positiveLetter 4 5]

/-- Abelianization matrix of the five ordered edge words. -/
def edgeWordAbelianization :
    Matrix AP.Edge AP.Edge (AP.XiCoeff ℤ) :=
  fun child parent =>
    abelianizeDirectedWord (orderedEdgeWord parent) child

/-- Forgetting order recovers the published edge-substitution matrix. -/
theorem edgeWordAbelianization_eq_substitution1 :
    edgeWordAbelianization = AP.substitution1 := by
  funext child parent
  fin_cases child <;> fin_cases parent <;> decide

/-! ## Four ordered face-boundary words -/

/--
The marker-directed elementary boundary words in AP face order `(T,H,P,F)`.
-/
def directedFaceBoundaryWord :
    AP.Face → List APDirectedEdgeLetter
  | 0 =>
      [positiveLetter 0 5,
       positiveLetter 0 1,
       negativeLetter 1 0]
  | 1 =>
      [negativeLetter 0 0,
       positiveLetter 2 3,
       negativeLetter 2 1,
       positiveLetter 1 5,
       positiveLetter 2 5,
       negativeLetter 2 3,
       positiveLetter 1 1,
       positiveLetter 2 1,
       negativeLetter 2 5]
  | 2 =>
      [positiveLetter 4 4,
       positiveLetter 2 4,
       negativeLetter 2 2,
       positiveLetter 0 5,
       positiveLetter 4 1,
       positiveLetter 2 1,
       negativeLetter 2 5,
       negativeLetter 1 5]
  | 3 =>
      [positiveLetter 4 4,
       positiveLetter 2 4,
       negativeLetter 2 2,
       positiveLetter 4 5,
       positiveLetter 2 5,
       negativeLetter 3 3,
       positiveLetter 3 1,
       negativeLetter 2 5,
       negativeLetter 1 5]

/-- Abelianization matrix of the four ordered face words. -/
def faceWordAbelianization :
    Matrix AP.Edge AP.Face (AP.XiCoeff ℤ) :=
  fun edge face =>
    abelianizeDirectedWord (directedFaceBoundaryWord face) edge

/-- Forgetting order recovers the published cellular boundary `∂₂`. -/
theorem faceWordAbelianization_eq_boundary2 :
    faceWordAbelianization = AP.boundary2 := by
  funext edge face
  fin_cases edge <;> fin_cases face <;> decide

/-! ## Ordered substitution of directed words -/

/-- Addition in the sixfold rotation group. -/
def addLetterRotation
    (left right : Fin 6) : Fin 6 :=
  ⟨(left.1 + right.1) % 6, Nat.mod_lt _ (by decide)⟩

/-- Rotate a directed edge letter without changing its traversal sign. -/
def rotateDirectedEdgeLetter
    (rotation : Fin 6)
    (letter : APDirectedEdgeLetter) : APDirectedEdgeLetter :=
  { letter with
    rotation := addLetterRotation rotation letter.rotation }

/-- Reverse one directed letter. -/
def reverseDirectedEdgeLetter
    (letter : APDirectedEdgeLetter) : APDirectedEdgeLetter :=
  { letter with reversed := !letter.reversed }

/--
Substitute one directed letter.  A negative outer letter reverses both the
order and traversal of the rotated positive word.
-/
def substituteDirectedLetter
    (letter : APDirectedEdgeLetter) : List APDirectedEdgeLetter :=
  let rotated :=
    (orderedEdgeWord letter.edge).map
      (rotateDirectedEdgeLetter letter.rotation)
  if letter.reversed then
    rotated.reverse.map reverseDirectedEdgeLetter
  else
    rotated

/-- Substitute every letter of an ordered directed word. -/
def substituteDirectedWord
    (word : List APDirectedEdgeLetter) : List APDirectedEdgeLetter :=
  word.flatMap substituteDirectedLetter

/-- Fully expanded ordered edge word around one AP face. -/
def substitutedFaceBoundaryWord
    (face : AP.Face) : List APDirectedEdgeLetter :=
  substituteDirectedWord (directedFaceBoundaryWord face)

/-- The four exact expanded lengths are `9,39,28,33`. -/
theorem substitutedFaceBoundaryWord_lengths :
    ((substitutedFaceBoundaryWord 0).length,
      (substitutedFaceBoundaryWord 1).length,
      (substitutedFaceBoundaryWord 2).length,
      (substitutedFaceBoundaryWord 3).length) =
      (9, 39, 28, 33) := by
  decide

/--
The two otherwise unowned middle `H` terms are an adjacent formal
`[-X,+X]` backtrack in the authenticated ordered word.
-/
theorem substitutedH_middle_backtrack :
    ((substitutedFaceBoundaryWord 1).drop 12).take 2 =
      [negativeLetter 2 0, positiveLetter 2 0] := by
  decide

/-- The middle formal backtrack has zero abelianization in every edge row. -/
theorem substitutedH_middle_backtrack_abelianizes_zero
    (edge : AP.Edge) :
    abelianizeDirectedWord
        [negativeLetter 2 0, positiveLetter 2 0] edge = 0 := by
  fin_cases edge <;> decide

/-- Abelianization of the fully expanded ordered face words. -/
def substitutedFaceWordAbelianization :
    Matrix AP.Edge AP.Face (AP.XiCoeff ℤ) :=
  fun edge face =>
    abelianizeDirectedWord (substitutedFaceBoundaryWord face) edge

/-- Ordered expansion abelianizes to `σ₁ ∂₂`. -/
theorem substitutedFaceWordAbelianization_eq_edge_mul_boundary :
    substitutedFaceWordAbelianization =
      edgeWordAbelianization * faceWordAbelianization := by
  funext edge face
  fin_cases edge <;> fin_cases face <;> decide

/--
The source-derived ordered words satisfy the exact degree-2-to-degree-1
cellular substitution square.
-/
theorem orderedDirectedWords_boundary2_chainMap :
    faceWordAbelianization * faceSubstitution =
      edgeWordAbelianization * faceWordAbelianization := by
  simpa only [edgeWordAbelianization_eq_substitution1,
    faceWordAbelianization_eq_boundary2] using
      boundary2_faceSubstitution

/--
Equivalently, substituting each ordered face word and then abelianizing agrees
with first applying the occurrence-derived face substitution and then taking
the ordered face boundary.
-/
theorem substitutedFaceWords_eq_faceSubstitution_boundary :
    substitutedFaceWordAbelianization =
      faceWordAbelianization * faceSubstitution := by
  rw [substitutedFaceWordAbelianization_eq_edge_mul_boundary]
  exact orderedDirectedWords_boundary2_chainMap.symm

end

end CAPAPDirectedWords
end HatHull
end EEPRH
