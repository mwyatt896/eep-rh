import EEPRH.HatHull.CAPAPDirectedWords

/-!
# Integral oriented cellular chains behind the CAP Fourier sector

`CAPAPDirectedWords` records the five ordered directed AP edge words and the
four ordered directed face-boundary words.  `CAPAPFaceSubstitution` records
the twenty-two typed, oriented face occurrences.  This file combines those
two authenticated finite sources *before* Fourier evaluation.

The degree-one carrier has twenty-seven integral generators:

* `(A,B,X,F) × Fin 6`, retaining all six rotations; and
* `L × Fin 3`, with the other three rotations encoded by
  `r^(k+3)L = -r^kL`.

The degree-two carrier has the twenty-four generators
`(T,H,P,F) × Fin 6`.  The boundary, edge substitution, and face substitution
are defined directly from the existing ordered words and typed source
occurrences.  A finite generatorwise calculation proves

`∂₂ S₂ = S₁ ∂₂`

over `ℤ`, without selecting a geometric child/collar owner for any boundary
segment.

The final section evaluates the integral chains in the `r = ξ` Fourier
sector.  It proves that the three integral maps recover the already verified
matrices `AP.boundary2`, `AP.substitution1`, and
`CAPAPFaceSubstitution.faceSubstitution`.

This is an abstract oriented AP cellular theorem.  It does **not** identify
an elementary boundary segment with a particular placed CAP child, and it
does not construct the physical collar trace needed by a same-current Green
gluing theorem.
-/

namespace EEPRH
namespace HatHull
namespace CAPAPOrientedCellularChains

open CAPAPDirectedWords
open CAPAPFaceSubstitution
open CAPSourceDisplacementTable

noncomputable section

/-! ## The twenty-seven degree-one generators -/

/--
Integral oriented AP edge generators.  The left summand is
`(A,B,X,F) × Fin 6`; the right summand is `L × Fin 3`.
-/
abbrev OrientedEdgeGenerator :=
  (Fin 4 × Fin 6) ⊕ Fin 3

/-- Oriented AP face generators `(T,H,P,F) × Fin 6`. -/
abbrev OrientedFaceGenerator :=
  AP.Face × Fin 6

/-- There are exactly twenty-seven integral oriented edge generators. -/
theorem card_orientedEdgeGenerator :
    Fintype.card OrientedEdgeGenerator = 27 := by
  decide

/-- There are exactly twenty-four integral oriented face generators. -/
theorem card_orientedFaceGenerator :
    Fintype.card OrientedFaceGenerator = 24 := by
  decide

/-- Embed one of `A,B,X,F` into the five-element AP edge order. -/
def regularBaseEdge (edge : Fin 4) : AP.Edge :=
  ⟨edge.1, lt_trans edge.2 (by decide)⟩

/-- Embed an `L` axis representative into the sixfold rotation order. -/
def longAxisRotation (axis : Fin 3) : Fin 6 :=
  ⟨axis.1, lt_trans axis.2 (by decide)⟩

/-- The opposite orientation of an `L` axis representative. -/
def oppositeLongAxisRotation (axis : Fin 3) : Fin 6 :=
  ⟨axis.1 + 3, by omega⟩

/--
Canonical generator underlying one arbitrary directed AP letter.  Rotations
`0,1,2` of `L` are retained; rotations `3,4,5` return to the same three axes
with the opposite coefficient.
-/
def directedLetterGenerator
    (letter : APDirectedEdgeLetter) : OrientedEdgeGenerator :=
  if hregular : letter.edge.1 < 4 then
    Sum.inl (⟨letter.edge.1, hregular⟩, letter.rotation)
  else
    Sum.inr
      ⟨letter.rotation.1 % 3,
        Nat.mod_lt _ (by decide)⟩

/-- Traversal sign of a directed AP edge letter. -/
def directedTraversalSign
    (letter : APDirectedEdgeLetter) : ℤ :=
  if letter.reversed then -1 else 1

/--
Extra sign imposed by the integral relation `r^3 L = -L`.  It is trivial on
`A,B,X,F`, and changes sign on rotations `3,4,5` of `L`.
-/
def longRotationRelationSign
    (letter : APDirectedEdgeLetter) : ℤ :=
  if letter.edge.1 = 4 ∧ 3 ≤ letter.rotation.1 then -1 else 1

/-- Total integral coefficient carried by one directed AP letter. -/
def directedLetterCoefficient
    (letter : APDirectedEdgeLetter) : ℤ :=
  directedTraversalSign letter * longRotationRelationSign letter

/-- One directed letter as a vector in the twenty-seven-generator lattice. -/
def directedLetterChain
    (letter : APDirectedEdgeLetter)
    (generator : OrientedEdgeGenerator) : ℤ :=
  if directedLetterGenerator letter = generator then
    directedLetterCoefficient letter
  else
    0

/-- Abelianized integral chain of an ordered directed AP word. -/
def directedWordChain
    (word : List APDirectedEdgeLetter)
    (generator : OrientedEdgeGenerator) : ℤ :=
  (word.map fun letter => directedLetterChain letter generator).sum

/-- The relation `r^(k+3)L = -r^kL` is literal in the chain encoder. -/
theorem oppositeLongLetter_chain
    (axis : Fin 3) :
    directedLetterChain
        (positiveLetter 4 (oppositeLongAxisRotation axis)) =
      fun generator =>
        -directedLetterChain
          (positiveLetter 4 (longAxisRotation axis)) generator := by
  funext generator
  revert axis generator
  decide

/-- Reversing traversal leaves the underlying oriented generator unchanged. -/
@[simp] theorem directedLetterGenerator_reverseDirectedEdgeLetter
    (letter : APDirectedEdgeLetter) :
    directedLetterGenerator (reverseDirectedEdgeLetter letter) =
      directedLetterGenerator letter := by
  rcases letter with ⟨edge, rotation, reversed⟩
  rfl

/-- Reversing traversal negates the integral coefficient of a letter. -/
@[simp] theorem directedLetterCoefficient_reverseDirectedEdgeLetter
    (letter : APDirectedEdgeLetter) :
    directedLetterCoefficient (reverseDirectedEdgeLetter letter) =
      -directedLetterCoefficient letter := by
  rcases letter with ⟨edge, rotation, reversed⟩
  cases reversed <;>
    by_cases hlong : edge.1 = 4 ∧ 3 ≤ rotation.1 <;>
      simp [directedLetterCoefficient, directedTraversalSign,
        longRotationRelationSign, reverseDirectedEdgeLetter, hlong]

/-- Reversing traversal negates the integral chain of every letter. -/
theorem reverseDirectedEdgeLetter_chain
    (letter : APDirectedEdgeLetter) :
    directedLetterChain (reverseDirectedEdgeLetter letter) =
      fun generator => -directedLetterChain letter generator := by
  funext generator
  rw [directedLetterChain,
    directedLetterGenerator_reverseDirectedEdgeLetter,
    directedLetterCoefficient_reverseDirectedEdgeLetter]
  by_cases hgenerator :
      directedLetterGenerator letter = generator
  · simp [directedLetterChain, hgenerator]
  · simp [directedLetterChain, hgenerator]

/-- The authenticated middle `[-X,+X]` word is already zero integrally. -/
theorem substitutedH_middle_backtrack_integralChain :
    directedWordChain
        [negativeLetter 2 0, positiveLetter 2 0] = 0 := by
  funext generator
  revert generator
  decide

/-! ## Integral boundary and substitution matrices -/

/-- Rotate every letter of an ordered directed word. -/
def rotateDirectedWord
    (rotation : Fin 6)
    (word : List APDirectedEdgeLetter) :
    List APDirectedEdgeLetter :=
  word.map (rotateDirectedEdgeLetter rotation)

/-- Ordered boundary word of one oriented AP face generator. -/
def orientedFaceBoundaryWord
    (face : OrientedFaceGenerator) :
    List APDirectedEdgeLetter :=
  rotateDirectedWord face.2
    (directedFaceBoundaryWord face.1)

/--
Integral oriented cellular boundary `∂₂`, read directly from the four
authenticated ordered face words.
-/
def boundary2Integral :
    Matrix OrientedEdgeGenerator OrientedFaceGenerator ℤ :=
  fun edge face =>
    directedWordChain (orientedFaceBoundaryWord face) edge

/-- Canonical positive directed letter representing one edge generator. -/
def edgeGeneratorLetter :
    OrientedEdgeGenerator → APDirectedEdgeLetter
  | Sum.inl edge =>
      positiveLetter (regularBaseEdge edge.1) edge.2
  | Sum.inr axis =>
      positiveLetter 4 (longAxisRotation axis)

/--
Integral oriented edge substitution `S₁`, obtained by substituting the
canonical directed letter of each of the twenty-seven generators.
-/
def substitution1Integral :
    Matrix OrientedEdgeGenerator OrientedEdgeGenerator ℤ :=
  fun child parent =>
    directedWordChain
      (substituteDirectedLetter (edgeGeneratorLetter parent)) child

/-- Oriented child face selected by one authenticated source occurrence. -/
def orientedChildFace
    (parent : OrientedFaceGenerator)
    (slot : ChildSlot (faceMetaTile parent.1)) :
    OrientedFaceGenerator :=
  (metaTileFace (childType (faceMetaTile parent.1) slot),
    addLetterRotation parent.2
      (sourceChildOrientation (faceMetaTile parent.1) slot))

/--
Integral oriented face substitution `S₂`, obtained from the twenty-two
typed source occurrences and their authenticated relative orientations.
-/
def substitution2Integral :
    Matrix OrientedFaceGenerator OrientedFaceGenerator ℤ :=
  fun child parent =>
    ∑ slot : ChildSlot (faceMetaTile parent.1),
      if orientedChildFace parent slot = child then 1 else 0

/--
The pre-Fourier oriented AP cellular square commutes entry by entry over
`ℤ`.  This finite theorem uses only the ordered boundary/edge words and the
typed oriented face-occurrence table.
-/
theorem boundary2Integral_substitution_chainMap_entry
    (edge : OrientedEdgeGenerator)
    (face : OrientedFaceGenerator) :
    (boundary2Integral * substitution2Integral) edge face =
      (substitution1Integral * boundary2Integral) edge face := by
  revert edge face
  decide

/-- Matrix form of `∂₂ S₂ = S₁ ∂₂` over the 27-generator lattice. -/
theorem boundary2Integral_substitution_chainMap :
    boundary2Integral * substitution2Integral =
      substitution1Integral * boundary2Integral := by
  funext edge face
  exact boundary2Integral_substitution_chainMap_entry edge face

/-! ## Fourier evaluation at the primitive sixth root -/

/-- Integral scalar embedded into the exact `r = ξ` coefficient ring. -/
def xiOfInt (value : ℤ) : AP.XiCoeff ℤ :=
  value

/-- Entrywise extension of an integral matrix to `AP.XiCoeff ℤ`. -/
def xiMatrix
    {m n : Type*}
    (matrix : Matrix m n ℤ) :
    Matrix m n (AP.XiCoeff ℤ) :=
  fun row column => xiOfInt (matrix row column)

/-- Fourier evaluation of the twenty-seven edge generators at `r = ξ`. -/
def edgeFourierProjection :
    Matrix AP.Edge OrientedEdgeGenerator (AP.XiCoeff ℤ) :=
  fun edge generator =>
    match generator with
    | Sum.inl regular =>
        if edge = regularBaseEdge regular.1 then
          AP.xi ^ regular.2.1
        else
          0
    | Sum.inr axis =>
        if edge = 4 then
          AP.xi ^ axis.1
        else
          0

/-- Fourier evaluation of the twenty-four oriented face generators. -/
def faceFourierProjection :
    Matrix AP.Face OrientedFaceGenerator (AP.XiCoeff ℤ) :=
  fun face orientedFace =>
    if face = orientedFace.1 then
      AP.xi ^ orientedFace.2.1
    else
      0

/-- Fourier evaluation of the integral boundary recovers `AP.boundary2`. -/
theorem edgeFourier_boundary2Integral :
    edgeFourierProjection * xiMatrix boundary2Integral =
      (AP.boundary2 (R := ℤ)) * faceFourierProjection := by
  funext edge face
  revert edge face
  decide

/--
Fourier evaluation of the integral edge substitution recovers
`AP.substitution1`.
-/
theorem edgeFourier_substitution1Integral :
    edgeFourierProjection * xiMatrix substitution1Integral =
      (AP.substitution1 (R := ℤ)) * edgeFourierProjection := by
  funext edge generator
  revert edge generator
  decide

/--
Fourier evaluation of the occurrence-derived integral face substitution
recovers `CAPAPFaceSubstitution.faceSubstitution`.
-/
theorem faceFourier_substitution2Integral :
    faceFourierProjection * xiMatrix substitution2Integral =
      faceSubstitution * faceFourierProjection := by
  funext face generator
  revert face generator
  decide

/--
The existing `r = ξ` AP chain square is the Fourier-sector image of the
stronger integral oriented cellular square.
-/
theorem fourierSector_boundary2_substitution_chainMap :
    (AP.boundary2 (R := ℤ)) * faceSubstitution =
      (AP.substitution1 (R := ℤ)) * (AP.boundary2 (R := ℤ)) :=
  boundary2_faceSubstitution

end

end CAPAPOrientedCellularChains
end HatHull
end EEPRH
