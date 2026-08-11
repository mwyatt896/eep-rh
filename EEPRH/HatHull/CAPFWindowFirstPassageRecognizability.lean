import EEPRH.HatHull.CAPFWindowFirstPassageCodeInjectivity

/-!
# First-passage code injectivity from symbolic CAP recognizability

The exact first-passage reduction leaves two equal-depth backward occurrence
words with the same initial and terminal colours.  Their first edges are
genuinely different.  This file isolates the substitution-theoretic input
which rules out equality of their integral codes.

The input is **first-edge recognizability**: from the depth, the typed
endpoints, and the exact rank-four occurrence coefficient, one can recover
the first incoming CAP occurrence.  This is strictly the symbolic
desubstitution statement expected from a recognizable substitution.  It is
not an interior, source-triangle-fill, finite-depth-search, or numerical
premise.

Two equivalent interfaces are provided:

* a proposition saying equal exact codes have equal first edges; and
* a constructive decoder returning the first edge from the typed code.

Either interface proves `FirstPassageFiniteWordCodeInjective` at arbitrary
depth, because the stopped pair records unequal first edges by construction.
Thus the remaining zero collision is reduced to one precise published-Hat
recognizability obligation.
-/

namespace EEPRH.HatHull.CAPFWindowFirstPassageRecognizability

open CAPReturnFourierModule
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPWindowFiniteCoefficientCoding
open CAPFWindowFirstReturn
open CAPFWindowFirstPassageTerminalHexTable
open CAPFWindowFirstPassageZeroCollision
open CAPFWindowFirstPassageCodeInjectivity

noncomputable section

/-! ## Why ordinary radix reduction cannot recognize a CAP digit -/

/-- Hat inflation is a unit of the exact CAP coefficient ring. -/
theorem capEta_isUnit : IsUnit capEta := by
  refine
    ⟨{ val := capEta
       inv := capEtaInv
       val_inv := capEta_mul_capEtaInv
       inv_val := capEtaInv_mul_capEta }, rfl⟩

/-- Every exact CAP coefficient is divisible by the Hat inflation unit.
Consequently reduction modulo `capEta` has only the zero residue and cannot
serve as a radix-digit decoder. -/
theorem exists_eq_capEta_mul
    (coefficient : CAPCoeff) :
    ∃ quotient : CAPCoeff,
      coefficient = capEta * quotient := by
  refine ⟨capEtaInv * coefficient, ?_⟩
  rw [← mul_assoc, capEta_mul_capEtaInv, one_mul]

/-! ## The first edge retained by terminal append -/

/-- Appending a terminal edge appends exactly one entry to the ordinary edge
list and leaves its first entry untouched. -/
theorem windowWordEdges_appendWindowEdge
    {depth : ℕ}
    {initial terminal next : CAPWindowClass}
    (word : CAPWindowFiniteWord depth initial terminal)
    (edge : CAPWindowEdge)
    (target_eq : edgeTarget edge = terminal)
    (source_eq : edgeSource edge = next) :
    windowWordEdges
        (appendWindowEdge word edge target_eq source_eq) =
      windowWordEdges word ++ [edge] := by
  induction word with
  | nil component =>
      rfl
  | @cons tailDepth initial middle terminal head
      headTarget headSource tail inductionHypothesis =>
      simp only [appendWindowEdge, windowWordEdges,
        inductionHypothesis, List.cons_append]

/-- The edge list of the reconstructed left stopped word begins with the
unequal first edge stored by the stopped pair. -/
theorem head?_windowWordEdges_stoppedLeftWord
    {depth : ℕ}
    {leftCurrent rightCurrent : CAPWindowClass}
    (pair : StoppedDivergentPathPair
      depth leftCurrent rightCurrent) :
    (windowWordEdges (stoppedLeftWord pair)).head? =
      some (stoppedLeftHeadEdge pair) := by
  induction pair with
  | first leftEdge rightEdge sameTarget different =>
      rfl
  | @step depth leftCurrent rightCurrent path
      left_not_terminal right_not_terminal
      leftEdge rightEdge inductionHypothesis =>
      have nonempty :
          windowWordEdges (stoppedLeftWord path) ≠ [] := by
        intro empty
        rw [empty] at inductionHypothesis
        contradiction
      simp only [stoppedLeftWord, stoppedLeftHeadEdge,
        stoppedPairInitial]
      rw [windowWordEdges_appendWindowEdge]
      rw [List.head?_append_of_ne_nil _ nonempty]
      exact inductionHypothesis

/-- The edge list of the reconstructed right stopped word begins with the
other unequal first edge stored by the stopped pair. -/
theorem head?_windowWordEdges_stoppedRightWord
    {depth : ℕ}
    {leftCurrent rightCurrent : CAPWindowClass}
    (pair : StoppedDivergentPathPair
      depth leftCurrent rightCurrent) :
    (windowWordEdges (stoppedRightWord pair)).head? =
      some (stoppedRightHeadEdge pair) := by
  induction pair with
  | first leftEdge rightEdge sameTarget different =>
      rfl
  | @step depth leftCurrent rightCurrent path
      left_not_terminal right_not_terminal
      leftEdge rightEdge inductionHypothesis =>
      have nonempty :
          windowWordEdges (stoppedRightWord path) ≠ [] := by
        intro empty
        rw [empty] at inductionHypothesis
        contradiction
      simp only [stoppedRightWord, stoppedRightHeadEdge,
        stoppedPairInitial]
      rw [windowWordEdges_appendWindowEdge]
      rw [List.head?_append_of_ne_nil _ nonempty]
      exact inductionHypothesis

/-! ## Exact symbolic recognizability interfaces -/

/--
First-edge recognizability for the exact CAP finite-word language.

At fixed depth and typed endpoints, equal integral occurrence codes must
identify the same first incoming source occurrence.  This is a clean
sufficient desubstitution statement for the stopped first-passage argument;
no claim about window interior or geometric fill appears in it.  It can be
strictly stronger than injectivity restricted only to stopped divergent
pairs.
-/
def CAPFiniteWordFirstEdgeRecognizable : Prop :=
  ∀ (depth : ℕ)
    (initial terminal : CAPWindowClass)
    (left right :
      CAPWindowFiniteWord depth initial terminal),
    windowWordCoefficient left = windowWordCoefficient right →
      (windowWordEdges left).head? =
        (windowWordEdges right).head?

/-- A constructive form of exact first-edge recognizability.  The decoder
may use the word depth and both typed endpoints, but it sees only the exact
rank-four coefficient, not an occurrence path. -/
structure CAPFiniteWordFirstEdgeDecoder where
  decode :
    (depth : ℕ) →
      (initial terminal : CAPWindowClass) →
        CAPCoeff → Option CAPWindowEdge
  decode_correct :
    ∀ (depth : ℕ)
      (initial terminal : CAPWindowClass)
      (word : CAPWindowFiniteWord depth initial terminal),
      decode depth initial terminal
          (windowWordCoefficient word) =
        (windowWordEdges word).head?

/-- A correct symbolic first-edge decoder supplies first-edge
recognizability immediately. -/
theorem finiteWordFirstEdgeRecognizable_of_decoder
    (decoder : CAPFiniteWordFirstEdgeDecoder) :
    CAPFiniteWordFirstEdgeRecognizable := by
  intro depth initial terminal left right equality
  rw [← decoder.decode_correct depth initial terminal left,
    ← decoder.decode_correct depth initial terminal right,
    equality]

/-! ## Closure of the stopped zero-collision theorem -/

/-- First-edge recognizability rules out every equal-code stopped divergent
pair, uniformly over all depths. -/
theorem firstPassageFiniteWordCodeInjective_of_firstEdgeRecognizable
    (recognizable : CAPFiniteWordFirstEdgeRecognizable) :
    FirstPassageFiniteWordCodeInjective := by
  intro depth pair coefficientEquality
  have headEquality :=
    recognizable depth (stoppedPairInitial pair) f0WindowClass
      (stoppedLeftWord pair) (stoppedRightWord pair)
      coefficientEquality
  rw [head?_windowWordEdges_stoppedLeftWord,
    head?_windowWordEdges_stoppedRightWord] at headEquality
  exact stoppedHeadEdges_ne pair (Option.some.inj headEquality)

/-- Constructive CAP desubstitution therefore closes the exact finite-word
injectivity boundary. -/
theorem firstPassageFiniteWordCodeInjective_of_decoder
    (decoder : CAPFiniteWordFirstEdgeDecoder) :
    FirstPassageFiniteWordCodeInjective :=
  firstPassageFiniteWordCodeInjective_of_firstEdgeRecognizable
    (finiteWordFirstEdgeRecognizable_of_decoder decoder)

/-- First-edge recognizability closes the zero/F0/F0 stopped terminal state. -/
theorem firstPassageZeroCollisionFree_of_firstEdgeRecognizable
    (recognizable : CAPFiniteWordFirstEdgeRecognizable) :
    FirstPassageZeroCollisionFree :=
  firstPassageZeroCollisionFree_of_finiteWordCodeInjective
    (firstPassageFiniteWordCodeInjective_of_firstEdgeRecognizable
      recognizable)

/-- The constructive decoder version of the collision-freedom theorem. -/
theorem firstPassageZeroCollisionFree_of_decoder
    (decoder : CAPFiniteWordFirstEdgeDecoder) :
    FirstPassageZeroCollisionFree :=
  firstPassageZeroCollisionFree_of_firstEdgeRecognizable
    (finiteWordFirstEdgeRecognizable_of_decoder decoder)

end

end EEPRH.HatHull.CAPFWindowFirstPassageRecognizability
