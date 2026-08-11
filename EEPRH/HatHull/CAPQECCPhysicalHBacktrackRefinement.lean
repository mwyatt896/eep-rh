import EEPRH.HatHull.CAPQECCPhysicalHBacktrack

/-!
# Refinement of the physical H-panel backtrack

The B0/H-panel certificate identifies one physical segment traversed as
`[-X,+X]`.  The ordered CAP substitution refines a negatively traversed word
as the reversed, orientation-reversed refinement of the positive word.

This file proves that statement at every finite hierarchy depth.  It is the
exact path-level refinement fact needed before introducing Green weights:
the two roles remain distinct labelled traversals, while forgetting the role
labels gives one path followed by its reverse.

No spectral parameter, Xi zero, passivity premise, or RH statement occurs in
the construction.
-/

namespace EEPRH
namespace HatHull
namespace CAPQECCPhysicalHBacktrackRefinement

open CAPAPDirectedWords
open CAPQECCPhysicalHBacktrack

noncomputable section

/-- Reverse both the order and direction of a directed AP word. -/
def reverseDirectedWord
    (word : List APDirectedEdgeLetter) :
    List APDirectedEdgeLetter :=
  word.reverse.map reverseDirectedEdgeLetter

@[simp] theorem reverseDirectedEdgeLetter_involutive
    (letter : APDirectedEdgeLetter) :
    reverseDirectedEdgeLetter
        (reverseDirectedEdgeLetter letter) = letter := by
  cases letter with
  | mk edge rotation reversed =>
      cases reversed <;> rfl

@[simp] theorem reverseDirectedWord_nil :
    reverseDirectedWord [] = [] := by
  rfl

theorem reverseDirectedWord_append
    (left right : List APDirectedEdgeLetter) :
    reverseDirectedWord (left ++ right) =
      reverseDirectedWord right ++ reverseDirectedWord left := by
  simp [reverseDirectedWord, List.reverse_append, List.map_append]

@[simp] theorem reverseDirectedWord_singleton
    (letter : APDirectedEdgeLetter) :
    reverseDirectedWord [letter] =
      [reverseDirectedEdgeLetter letter] := by
  simp [reverseDirectedWord]

@[simp] theorem reverseDirectedWord_involutive
    (word : List APDirectedEdgeLetter) :
    reverseDirectedWord (reverseDirectedWord word) = word := by
  induction word with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      rw [show reverseDirectedWord (head :: tail) =
          reverseDirectedWord tail ++
            [reverseDirectedEdgeLetter head] by
            simp [reverseDirectedWord]]
      rw [reverseDirectedWord_append]
      simp [inductionHypothesis]

/-- Substitution of one reversed letter is the reversed substituted path. -/
theorem substituteDirectedLetter_reverse
    (letter : APDirectedEdgeLetter) :
    substituteDirectedLetter
        (reverseDirectedEdgeLetter letter) =
      reverseDirectedWord
        (substituteDirectedLetter letter) := by
  cases letter with
  | mk edge rotation reversed =>
      cases reversed <;>
        simp [substituteDirectedLetter,
          reverseDirectedEdgeLetter, reverseDirectedWord]

/-- Directed-word substitution distributes over concatenation. -/
theorem substituteDirectedWord_append
    (left right : List APDirectedEdgeLetter) :
    substituteDirectedWord (left ++ right) =
      substituteDirectedWord left ++
        substituteDirectedWord right := by
  simp [substituteDirectedWord, List.flatMap_append]

/-- Refinement commutes with path reversal. -/
theorem substituteDirectedWord_reverse
    (word : List APDirectedEdgeLetter) :
    substituteDirectedWord (reverseDirectedWord word) =
      reverseDirectedWord (substituteDirectedWord word) := by
  induction word with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      calc
        substituteDirectedWord (reverseDirectedWord (head :: tail)) =
            substituteDirectedWord
              (reverseDirectedWord tail ++
                [reverseDirectedEdgeLetter head]) := by
              simp [reverseDirectedWord]
        _ = substituteDirectedWord (reverseDirectedWord tail) ++
              substituteDirectedWord
                [reverseDirectedEdgeLetter head] := by
              rw [substituteDirectedWord_append]
        _ = reverseDirectedWord (substituteDirectedWord tail) ++
              reverseDirectedWord
                (substituteDirectedLetter head) := by
              rw [inductionHypothesis]
              simp [substituteDirectedWord,
                substituteDirectedLetter_reverse]
        _ = reverseDirectedWord
              (substituteDirectedLetter head ++
                substituteDirectedWord tail) := by
              rw [reverseDirectedWord_append]
        _ = reverseDirectedWord
              (substituteDirectedWord (head :: tail)) := by
              rfl

/-- Positive X path after `depth` ordered substitutions. -/
def positiveXRefinementPath : Nat → List APDirectedEdgeLetter
  | 0 => [positiveLetter 2 0]
  | depth + 1 =>
      substituteDirectedWord (positiveXRefinementPath depth)

/-- Negative X path after `depth` ordered substitutions. -/
def negativeXRefinementPath : Nat → List APDirectedEdgeLetter
  | 0 => [negativeLetter 2 0]
  | depth + 1 =>
      substituteDirectedWord (negativeXRefinementPath depth)

/-- At every depth the negative X path is the reverse positive path. -/
theorem negativeXRefinementPath_eq_reverse
    (depth : Nat) :
    negativeXRefinementPath depth =
      reverseDirectedWord (positiveXRefinementPath depth) := by
  induction depth with
  | zero =>
      rfl
  | succ depth inductionHypothesis =>
      rw [negativeXRefinementPath,
        positiveXRefinementPath,
        inductionHypothesis,
        substituteDirectedWord_reverse]

/-- Refine the selected physical backtrack a prescribed number of times. -/
def physicalHMiddleBacktrackRefinementWord :
    Nat → List APDirectedEdgeLetter
  | 0 => physicalHMiddleBacktrackWord
  | depth + 1 =>
      substituteDirectedWord
        (physicalHMiddleBacktrackRefinementWord depth)

/-- Every refined physical word splits into its negative and positive paths. -/
theorem physicalHMiddleBacktrackRefinementWord_eq_paths
    (depth : Nat) :
    physicalHMiddleBacktrackRefinementWord depth =
      negativeXRefinementPath depth ++
        positiveXRefinementPath depth := by
  induction depth with
  | zero =>
      rw [physicalHMiddleBacktrackRefinementWord,
        physicalHMiddleBacktrackWord_eq]
      rfl
  | succ depth inductionHypothesis =>
      rw [physicalHMiddleBacktrackRefinementWord,
        negativeXRefinementPath, positiveXRefinementPath,
        inductionHypothesis, substituteDirectedWord_append]

/--
At every hierarchy depth the physical backtrack is one refined path followed
by its exact reverse.  The two labelled occurrences remain available for the
role/scale Green pairing; the unlabelled cellular boundary cancels.
-/
theorem physicalHMiddleBacktrackRefinementWord_eq_reverse_append
    (depth : Nat) :
    physicalHMiddleBacktrackRefinementWord depth =
      reverseDirectedWord (positiveXRefinementPath depth) ++
        positiveXRefinementPath depth := by
  rw [physicalHMiddleBacktrackRefinementWord_eq_paths,
    negativeXRefinementPath_eq_reverse]

/-- The two refined paths always have equal length. -/
theorem negative_positive_refinement_length_eq
    (depth : Nat) :
    (negativeXRefinementPath depth).length =
      (positiveXRefinementPath depth).length := by
  rw [negativeXRefinementPath_eq_reverse]
  simp [reverseDirectedWord]

end

end CAPQECCPhysicalHBacktrackRefinement
end HatHull
end EEPRH
