import EEPRH.HatHull.CAPFWindowTriangleUpperBound
import EEPRH.HatHull.CAPWindowFiniteCoding

/-!
# Exact first-return words for the oriented `F⁰` CAP window

The sharp upper certificate identifies the only possible filled `F⁰`
candidate as the source triangle `conv{L,R,T}`.  The reverse inclusion is a
renewal problem: genuine finite words that leave `F⁰` and return for the
first time form a countably infinite regular language.

This file packages that language without enumerating, truncating, or sampling
it.  A first-passage word starts at an arbitrary target component, follows
incoming source edges backwards, and ends on its first source equal to
`F⁰`.  A first-return word is a first-passage word whose initial target is
also `F⁰`.

Every word is converted to the already authenticated
`CAPWindowFiniteWord`, hence carries its exact affine action.  Its triangle
image is defined by applying that action to the exact source triangle.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowFirstReturn

open Set
open MetaTile
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPFWindowTriangleVertices
open CAPFWindowTriangleUpperBound
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-- The distinguished oriented component whose source triangle is sharp. -/
abbrev f0WindowClass : CAPWindowClass :=
  (F, 0)

/--
A positive-length backward word from `initial` to `F⁰` with no intermediate
visit to `F⁰`.

The `finish` constructor takes the final edge whose source is `F⁰`.
The `step` constructor requires its next source component to be different
from `F⁰`, and recursively continues from there.
-/
inductive CAPF0FirstPassageWord :
    (depth : ℕ) → CAPWindowClass → Type
  | finish
      {initial : CAPWindowClass}
      (edge : CAPWindowEdge)
      (target_eq : edgeTarget edge = initial)
      (source_eq : edgeSource edge = f0WindowClass) :
      CAPF0FirstPassageWord 1 initial
  | step
      {depth : ℕ}
      {initial next : CAPWindowClass}
      (edge : CAPWindowEdge)
      (target_eq : edgeTarget edge = initial)
      (source_eq : edgeSource edge = next)
      (next_ne_f0 : next ≠ f0WindowClass)
      (tail : CAPF0FirstPassageWord depth next) :
      CAPF0FirstPassageWord (depth + 1) initial

/-- A genuine first return to `F⁰`, with its positive depth retained. -/
abbrev CAPF0FirstReturnWord :=
  Σ depth : ℕ,
    CAPF0FirstPassageWord depth f0WindowClass

/-- Forget first-passage minimality and retain the underlying typed finite
backward word. -/
def CAPF0FirstPassageWord.toFiniteWord :
    {depth : ℕ} →
      {initial : CAPWindowClass} →
      CAPF0FirstPassageWord depth initial →
      CAPWindowFiniteWord depth initial f0WindowClass
  | _, _, .finish edge target_eq source_eq =>
      .cons edge target_eq source_eq
        (.nil f0WindowClass)
  | _, _, .step edge target_eq source_eq
      next_ne_f0 tail =>
      .cons edge target_eq source_eq
        tail.toFiniteWord

/-- Underlying authenticated finite word of a first return. -/
def firstReturnFiniteWord
    (word : CAPF0FirstReturnWord) :
    CAPWindowFiniteWord word.1
      f0WindowClass f0WindowClass :=
  word.2.toFiniteWord

/-- Exact ordered edge list of a first return. -/
def firstReturnEdges
    (word : CAPF0FirstReturnWord) :
    List CAPWindowEdge :=
  windowWordEdges (firstReturnFiniteWord word)

@[simp] theorem length_firstReturnEdges
    (word : CAPF0FirstReturnWord) :
    (firstReturnEdges word).length = word.1 :=
  length_windowWordEdges
    (firstReturnFiniteWord word)

/-- Exact affine action carried by one first-return word. -/
def firstReturnAffine
    (word : CAPF0FirstReturnWord) :
    CAPProjectionPlane → CAPProjectionPlane :=
  windowWordAffine (firstReturnFiniteWord word)

/-- Closed code form of a first-return action. -/
theorem firstReturnAffine_eq_code
    (word : CAPF0FirstReturnWord)
    (point : CAPProjectionPlane) :
    firstReturnAffine word point =
      windowWordCode (firstReturnFiniteWord word) +
        (etaConjReal : ℝ) ^ word.1 • point := by
  exact
    windowWordAffine_eq_code
      (firstReturnFiniteWord word) point

/--
The exact source-triangle image of one genuine first-return word.
-/
def firstReturnTriangle
    (word : CAPF0FirstReturnWord) :
    Set CAPProjectionPlane :=
  firstReturnAffine word ''
    convexHull ℝ f0SourceTriangle

/-- Every first-return triangle lies in the sharp source triangle. -/
theorem firstReturnTriangle_subset_sourceTriangle
    (word : CAPF0FirstReturnWord) :
    firstReturnTriangle word ⊆
      convexHull ℝ f0SourceTriangle := by
  intro point membership
  rcases membership with ⟨sourcePoint,
    sourceMembership, rfl⟩
  have sourceUpper :
      sourcePoint ∈
        f0TriangleComponentUpperRegion
          f0WindowClass := by
    rw [f0TriangleComponentUpperRegion_F0_eq_convexHull]
    exact sourceMembership
  have finiteWordUpper :
      windowWordAffine (firstReturnFiniteWord word)
          sourcePoint ∈
        f0TriangleComponentUpperRegion
          f0WindowClass := by
    exact
      windowWordAffine_mem_f0TriangleComponentUpperRegion
        (firstReturnFiniteWord word)
        sourcePoint sourceUpper
  change
    windowWordAffine (firstReturnFiniteWord word)
        sourcePoint ∈
      convexHull ℝ f0SourceTriangle
  rw [← f0TriangleComponentUpperRegion_F0_eq_convexHull]
  exact finiteWordUpper

/--
The precise separation condition needed by the renewal triangulation:
distinct first-return triangle interiors are disjoint.
-/
def FirstReturnInteriorSeparation : Prop :=
  ∀ left right : CAPF0FirstReturnWord,
    left ≠ right →
      Disjoint
        (interior (firstReturnTriangle left))
        (interior (firstReturnTriangle right))

end

end CAPFWindowFirstReturn
end HatHull
end EEPRH
