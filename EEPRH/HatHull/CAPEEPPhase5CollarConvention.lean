import EEPRH.HatHull.CAPAPDirectedWords
import EEPRH.HatHull.CAPDirectedEdgeCollarAmbiguity

/-!
# A fixed phase-5 EEP convention for the missing CAP collar backtrack

`CAPDirectedEdgeCollarAmbiguity` proves that exact CAP coordinates leave one
three-way AP phase choice for the reverse side of the middle `H` backtrack.
This file makes one explicit **EEP convention**: use the phase-5 `H` side for
the reverse traversal, and the uniquely strongest `F` candidate for the
positive traversal.

After making that convention, everything in this file is a finite exact
calculation.  The four expanded directed face words contain 109 contextual
terms.  Exact typed endpoint matching assigns 107 of them to the official
247-side CAP ledger; the remaining two are assigned to the two sides selected
by the convention.  The resulting contextual walks close and project back to
the already authenticated abstract AP words.

This is intentionally only a convention and finite consistency layer.  It
does **not** claim that the selected placements occur in the published
physical Hat hull, that they have canonical addresses in an enforced `H`
collar, or that they imply any Green, Mellin, Xi, passivity, or RH statement.
-/

namespace EEPRH
namespace HatHull
namespace CAPEEPPhase5CollarConvention

open MetaTile
open CAPReturnFourierModule
open CAPControlPointSource
open CAPDisplacementDerivation
open CAPPlacementInterpreter
open CAPAPDirectedWords
open CAPDirectedEdgeCollarAmbiguity

noncomputable section

/-! ## The explicit convention -/

/--
The finite placement data chosen for the otherwise ambiguous middle `H`
collar backtrack.  Proof obligations are kept outside the structure so that
the data itself remains visibly a convention rather than an authentication
claim about the physical hull.
-/
structure EEPHMiddleCollarConvention where
  positivePlacement : CAPPlacedMeta
  positiveStep : ℕ
  reversePlacement : CAPPlacedMeta
  reverseStep : ℕ
  deriving DecidableEq

/--
The fixed EEP choice used here: the strongest positive `F` candidate and the
phase-5 reverse `H` presentation.
-/
def phase5EEPHMiddleCollarConvention : EEPHMiddleCollarConvention :=
  { positivePlacement := hMiddlePositiveCandidate
    positiveStep := 1
    reversePlacement := hMiddleReverseHPhase5
    reverseStep := 2 }

/-- The fixed positive placement realizes the exact missing `p → q` side. -/
theorem phase5Convention_positiveSide :
    capPlacedElementarySide?
        phase5EEPHMiddleCollarConvention.positivePlacement
        phase5EEPHMiddleCollarConvention.positiveStep =
      some hMiddlePositiveSide := by
  decide

/-- The fixed phase-5 placement realizes the exact missing `q → p` side. -/
theorem phase5Convention_reverseSide :
    capPlacedElementarySide?
        phase5EEPHMiddleCollarConvention.reversePlacement
        phase5EEPHMiddleCollarConvention.reverseStep =
      some hMiddleReverseSide := by
  decide

/-! ## Exact contextual walks -/

/-- Exact displacement of one signed and rotated AP letter. -/
def directedLetterDisplacement
    (letter : APDirectedEdgeLetter) : CAPCoeff :=
  let displacement :=
    capFigureBoundaryStepCoefficient (letter.edge, letter.rotation)
  if letter.reversed then -displacement else displacement

/--
Exact translation aligning each expanded face word with the official CAP
patch.  Faces are in AP order `(T,H,P,F)`.
-/
def contextualFaceTranslation : AP.Face → CAPCoeff
  | 0 => capMk 3 (-5) (-4) 8
  | 1 => capMk 2 (-2) (-2) 5
  | 2 => capMk 1 2 0 (-3)
  | 3 => capMk 1 3 (-3) 4

/--
Sixfold placement rotation aligning each marker-directed abstract walk with
the corresponding exact CAP occurrence.  The abstract words retain their own
letter rotations; this is the additional rotation of the contextual parent
face in the placed patch.
-/
def contextualFaceRotation : AP.Face → ℕ
  | 0 => 5
  | 1 => 0
  | 2 => 2
  | 3 => 2

/-- One natural-number address in an expanded contextual face word. -/
structure CAPContextualFineTermAddress where
  face : AP.Face
  index : ℕ
  deriving DecidableEq, Repr

/-- All valid contextual addresses for one face. -/
def contextualFineTermAddressesForFace
    (face : AP.Face) : List CAPContextualFineTermAddress :=
  (List.range (substitutedFaceBoundaryWord face).length).map fun index =>
    { face := face, index := index }

/-- The complete four-face contextual address table. -/
def allContextualFineTermAddresses : List CAPContextualFineTermAddress :=
  ([0, 1, 2, 3] : List AP.Face).flatMap
    contextualFineTermAddressesForFace

/-- The complete contextual table has exactly `9+39+28+33=109` terms. -/
theorem allContextualFineTermAddresses_length :
    allContextualFineTermAddresses.length = 109 := by
  native_decide

/-- Read the abstract directed letter at one contextual address. -/
def contextualFineLetter?
    (address : CAPContextualFineTermAddress) :
    Option APDirectedEdgeLetter :=
  (substitutedFaceBoundaryWord address.face)[address.index]?

/-- Exact vertex after the first `index` fine terms of a contextual walk. -/
def contextualFineVertexAt
    (face : AP.Face)
    (index : ℕ) : CAPCoeff :=
  contextualFaceTranslation face +
    (((substitutedFaceBoundaryWord face).take index).map fun letter =>
      capXi ^ contextualFaceRotation face *
        directedLetterDisplacement letter).sum

/-- Exact typed placed side at one valid contextual address. -/
def contextualFineSide?
    (address : CAPContextualFineTermAddress) :
    Option CAPPlacedElementarySide := do
  let letter ← contextualFineLetter? address
  pure
    { edge := letter.edge
      start := contextualFineVertexAt address.face address.index
      finish := contextualFineVertexAt address.face (address.index + 1) }

/-- The contextual walk of each expanded face closes at its chosen basepoint. -/
theorem contextualFineWalk_closes
    (face : AP.Face) :
    contextualFineVertexAt face (substitutedFaceBoundaryWord face).length =
      contextualFaceTranslation face := by
  fin_cases face <;> native_decide

/--
Forget contextual geometry and owners.  What remains is exactly the existing
abstract substituted AP word, in the same order and with the same signs.
-/
def contextualWordProjection
    (face : AP.Face) : List APDirectedEdgeLetter :=
  (contextualFineTermAddressesForFace face).filterMap contextualFineLetter?

/-- Contextualization introduces no change to any abstract directed word. -/
theorem contextualWordProjection_eq_substitutedFaceBoundaryWord
    (face : AP.Face) :
    contextualWordProjection face = substitutedFaceBoundaryWord face := by
  fin_cases face <;> native_decide

/-! ## Exact owner assignment -/

/--
Owner of one contextual fine term.  Most terms point into the official CAP
ledger; the two new constructors name precisely the convention-chosen middle
backtrack sides.
-/
inductive CAPCollarOwner where
  | official (address : CAPElementarySideAddress)
  | chosenPositive
  | chosenReverse
  deriving DecidableEq

/-- Recover the official typed side at a recorded finite address. -/
def officialSideAtAddress?
    (address : CAPElementarySideAddress) :
    Option CAPPlacedElementarySide :=
  (officialCAPElementarySideLedger.find? fun entry =>
    decide (entry.1 = address)).map Prod.snd

/-- Recover the exact typed side carried by an owner. -/
def CAPCollarOwner.side? : CAPCollarOwner → Option CAPPlacedElementarySide
  | .official address => officialSideAtAddress? address
  | .chosenPositive =>
      capPlacedElementarySide?
        phase5EEPHMiddleCollarConvention.positivePlacement
        phase5EEPHMiddleCollarConvention.positiveStep
  | .chosenReverse =>
      capPlacedElementarySide?
        phase5EEPHMiddleCollarConvention.reversePlacement
        phase5EEPHMiddleCollarConvention.reverseStep

/-- Choose the first exact official owner when one exists. -/
def officialOwnerForSide?
    (side : CAPPlacedElementarySide) : Option CAPCollarOwner :=
  (officialCAPElementarySideLedger.find? fun entry =>
    capPlacedElementarySidesCoincide side entry.2).map fun entry =>
      .official entry.1

/--
Owner map for the full contextual table.  Only `H/12` and `H/13` use the new
convention; every other address is resolved by exact official-ledger search.
-/
def contextualCollarOwner?
    (address : CAPContextualFineTermAddress) : Option CAPCollarOwner := do
  let side ← contextualFineSide? address
  if address.face = 1 ∧ address.index = 12 then
    pure .chosenReverse
  else if address.face = 1 ∧ address.index = 13 then
    pure .chosenPositive
  else
    officialOwnerForSide? side

/-- Exact typed endpoint coincidence between a contextual term and its owner. -/
def contextualOwnerMatches
    (address : CAPContextualFineTermAddress) : Bool :=
  match contextualFineSide? address, contextualCollarOwner? address with
  | some contextualSide, some owner =>
      match owner.side? with
      | some ownerSide =>
          capPlacedElementarySidesCoincide contextualSide ownerSide
      | none => false
  | _, _ => false

/-- Diagnostic list retained as data: contextual terms lacking an owner. -/
def contextualFineTermsWithoutOwners :
    List CAPContextualFineTermAddress :=
  allContextualFineTermAddresses.filter fun address =>
    !(contextualCollarOwner? address).isSome

/-- Diagnostic list retained as data: owner assignments failing exact match. -/
def contextualFineTermsWithOwnerMismatch :
    List CAPContextualFineTermAddress :=
  allContextualFineTermAddresses.filter fun address =>
    !contextualOwnerMatches address

/-- Boolean classifier for official owner assignments. -/
def contextualOwnerIsOfficial
    (address : CAPContextualFineTermAddress) : Bool :=
  match contextualCollarOwner? address with
  | some (.official _) => true
  | _ => false

/-- Boolean classifier for the convention-chosen positive owner. -/
def contextualOwnerIsChosenPositive
    (address : CAPContextualFineTermAddress) : Bool :=
  decide (contextualCollarOwner? address = some .chosenPositive)

/-- Boolean classifier for the convention-chosen reverse owner. -/
def contextualOwnerIsChosenReverse
    (address : CAPContextualFineTermAddress) : Bool :=
  decide (contextualCollarOwner? address = some .chosenReverse)

/-- Exact computable census `(official, chosen-positive, chosen-reverse)`. -/
def contextualOwnerCensus : ℕ × ℕ × ℕ :=
  ((allContextualFineTermAddresses.filter
      contextualOwnerIsOfficial).length,
   (allContextualFineTermAddresses.filter
      contextualOwnerIsChosenPositive).length,
   (allContextualFineTermAddresses.filter
      contextualOwnerIsChosenReverse).length)

/--
One finite computation certifies both total exact matching and the census.
Keeping these checks in one theorem avoids recomputing the 109-by-247 exact
ledger search in several independent `native_decide` invocations.
-/
theorem contextualOwner_finiteAudit :
    contextualFineTermsWithoutOwners = [] ∧
      contextualFineTermsWithOwnerMismatch = [] ∧
      contextualOwnerCensus = (107, 1, 1) := by
  native_decide

/-- Exact contextual placement leaves no term without an owner. -/
theorem contextualFineTermsWithoutOwners_eq_nil :
    contextualFineTermsWithoutOwners = [] :=
  contextualOwner_finiteAudit.1

/-- Exact contextual placement leaves no owner-side mismatch. -/
theorem contextualFineTermsWithOwnerMismatch_eq_nil :
    contextualFineTermsWithOwnerMismatch = [] :=
  contextualOwner_finiteAudit.2.1

/--
The exact owner census is `107` official sides plus one use of each convention
side.  Thus the convention changes only the two previously unowned terms.
-/
theorem contextualOwner_exact_census :
    contextualOwnerCensus = (107, 1, 1) :=
  contextualOwner_finiteAudit.2.2

/-- The negative middle `H` term uses the fixed phase-5 reverse side. -/
theorem contextualH12_owner :
    contextualCollarOwner? { face := 1, index := 12 } =
      some .chosenReverse := by
  native_decide

/-- The positive middle `H` term uses the strongest `F` candidate. -/
theorem contextualH13_owner :
    contextualCollarOwner? { face := 1, index := 13 } =
      some .chosenPositive := by
  native_decide

/-- The two special contextual terms are exactly the missing directed sides. -/
theorem contextualH_middle_sides :
    contextualFineSide? { face := 1, index := 12 } =
        some hMiddleReverseSide ∧
      contextualFineSide? { face := 1, index := 13 } =
        some hMiddlePositiveSide := by
  native_decide

/-- The two chosen owners carry exactly the opposite middle backtrack sides. -/
theorem chosenOwners_are_exact_middle_sides :
    CAPCollarOwner.side? .chosenReverse = some hMiddleReverseSide ∧
      CAPCollarOwner.side? .chosenPositive = some hMiddlePositiveSide := by
  native_decide

end

end CAPEEPPhase5CollarConvention
end HatHull
end EEPRH
