import EEPRH.HatHull.CAPFWindowFirstReturnTriangleFixedPoint

/-!
# `L¹` and first-divergence form of CAP first-return packing

The exact source-triangle fixed-point theorem has been reduced to
`FirstReturnBarycentricPacking`.  This file removes the remaining `max`
notation and exposes the prefix dynamics.

For two return words `u,v`, let `ℓᵤ,ℓᵥ` be their lower barycentric vectors.
Because

`Σ ℓᵤ = 1 - η₋^|u|`,

the sharp parallel-simplex packing condition is equivalent to

`Σᵢ |ℓᵤᵢ - ℓᵥᵢ| ≥ η₋^|u| + η₋^|v|`.

The second half of the file defines the same lower vector for an arbitrary
typed finite word and proves that a common leading occurrence multiplies
both sides of this inequality by exactly `η₋`.  Hence common prefixes carry
no separation content: the remaining proof may start at the first
divergence.
-/

namespace EEPRH.HatHull.CAPFWindowFirstReturnPacking

open Set
open MetaTile
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPFWindowTriangleVertices
open CAPFWindowTriangleUpperBound
open CAPFWindowFirstReturn
open CAPFWindowFirstReturnTopology
open CAPFWindowFirstReturnTriangleFixedPoint
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-- `L¹` distance between the two lower barycentric vectors. -/
def firstReturnLowerL1
    (left right : CAPF0FirstReturnWord) : ℝ :=
  ∑ index : Fin 3,
    |firstReturnBarycentricLower index left -
      firstReturnBarycentricLower index right|

private theorem two_mul_max_eq
    (left right : ℝ) :
    2 * max left right =
      left + right + |left - right| := by
  rcases le_total left right with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Exact `max`/`L¹` ledger for two lower barycentric vectors. -/
theorem two_mul_sum_max_firstReturnBarycentricLower
    (left right : CAPF0FirstReturnWord) :
    2 *
        (∑ index : Fin 3,
          max
            (firstReturnBarycentricLower index left)
            (firstReturnBarycentricLower index right)) =
      2 -
        (etaConjReal ^ left.1 +
          etaConjReal ^ right.1) +
        firstReturnLowerL1 left right := by
  rw [Finset.mul_sum]
  simp_rw [two_mul_max_eq]
  rw [Finset.sum_add_distrib,
    Finset.sum_add_distrib,
    sum_firstReturnBarycentricLower,
    sum_firstReturnBarycentricLower]
  unfold firstReturnLowerL1
  ring

/--
Sharp equivalence between barycentric packing and the normalized `L¹`
separation inequality.
-/
theorem sum_max_lower_ge_one_iff_lowerL1
    (left right : CAPF0FirstReturnWord) :
    1 ≤
        ∑ index : Fin 3,
          max
            (firstReturnBarycentricLower index left)
            (firstReturnBarycentricLower index right) ↔
      etaConjReal ^ left.1 +
          etaConjReal ^ right.1 ≤
        firstReturnLowerL1 left right := by
  have hledger :=
    two_mul_sum_max_firstReturnBarycentricLower left right
  constructor <;> intro hypothesis <;> nlinarith

/-- Equivalent all-depth `L¹` formulation of the remaining packing theorem. -/
def FirstReturnLowerL1Packing : Prop :=
  ∀ left right : CAPF0FirstReturnWord,
    left ≠ right →
      etaConjReal ^ left.1 +
          etaConjReal ^ right.1 ≤
        firstReturnLowerL1 left right

theorem firstReturnBarycentricPacking_iff_lowerL1 :
    FirstReturnBarycentricPacking ↔
      FirstReturnLowerL1Packing := by
  constructor
  · intro hpacking left right hne
    exact
      (sum_max_lower_ge_one_iff_lowerL1 left right).1
        (hpacking left right hne)
  · intro hpacking left right hne
    exact
      (sum_max_lower_ge_one_iff_lowerL1 left right).2
        (hpacking left right hne)

/-! ## Arbitrary typed finite words -/

/--
Lower barycentric coordinate for an arbitrary finite word.  Its terminal
body is always the same source triangle; the initial component may vary.
-/
def finiteWordBarycentricLower
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (index : Fin 3)
    (word : CAPWindowFiniteWord depth initial terminal) : ℝ :=
  ((1 - etaConjReal ^ depth) *
        f0TriangleComponentSupportBound
          (F, 0) (f0BarycentricDirection index) -
      f0TriangleSupport
        (f0BarycentricDirection index)
        (windowWordCode word)) /
    f0VertexDeterminant

@[simp] theorem finiteWordBarycentricLower_firstReturn
    (index : Fin 3)
    (word : CAPF0FirstReturnWord) :
    finiteWordBarycentricLower index
        (firstReturnFiniteWord word) =
      firstReturnBarycentricLower index word := by
  rfl

/-- `L¹` distance between arbitrary typed-word lower vectors. -/
def finiteWordLowerL1
    {leftDepth rightDepth : ℕ}
    {initial leftTerminal rightTerminal : CAPWindowClass}
    (left :
      CAPWindowFiniteWord leftDepth initial leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth initial rightTerminal) : ℝ :=
  ∑ index : Fin 3,
    |finiteWordBarycentricLower index left -
      finiteWordBarycentricLower index right|

theorem finiteWordLowerL1_firstReturn
    (left right : CAPF0FirstReturnWord) :
    finiteWordLowerL1
        (firstReturnFiniteWord left)
        (firstReturnFiniteWord right) =
      firstReturnLowerL1 left right := by
  rfl

/--
A shared leading occurrence scales every lower-coordinate difference by
exactly `η₋`.
-/
theorem finiteWordBarycentricLower_cons_sub_cons
    {leftDepth rightDepth : ℕ}
    {initial next leftTerminal rightTerminal : CAPWindowClass}
    (edge : CAPWindowEdge)
    (leftTarget rightTarget : edgeTarget edge = initial)
    (leftSource rightSource : edgeSource edge = next)
    (left :
      CAPWindowFiniteWord leftDepth next leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth next rightTerminal)
    (index : Fin 3) :
    finiteWordBarycentricLower index
          (.cons edge leftTarget leftSource left) -
        finiteWordBarycentricLower index
          (.cons edge rightTarget rightSource right) =
      etaConjReal *
        (finiteWordBarycentricLower index left -
          finiteWordBarycentricLower index right) := by
  unfold finiteWordBarycentricLower
  simp only [windowWordCode]
  simp only [f0TriangleSupport_add,
    f0TriangleSupport_smul]
  field_simp [f0VertexDeterminant_ne_zero]
  ring

/-- A common leading occurrence scales the full lower `L¹` distance. -/
theorem finiteWordLowerL1_cons_cons
    {leftDepth rightDepth : ℕ}
    {initial next leftTerminal rightTerminal : CAPWindowClass}
    (edge : CAPWindowEdge)
    (leftTarget rightTarget : edgeTarget edge = initial)
    (leftSource rightSource : edgeSource edge = next)
    (left :
      CAPWindowFiniteWord leftDepth next leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth next rightTerminal) :
    finiteWordLowerL1
          (.cons edge leftTarget leftSource left)
          (.cons edge rightTarget rightSource right) =
      etaConjReal * finiteWordLowerL1 left right := by
  unfold finiteWordLowerL1
  simp_rw [
    finiteWordBarycentricLower_cons_sub_cons
      edge leftTarget rightTarget leftSource rightSource
        left right]
  simp only [abs_mul, abs_of_pos etaConjReal_pos]
  rw [Finset.mul_sum]

/--
The normalized `L¹` packing inequality is invariant under a common leading
occurrence.  This is the exact common-prefix cancellation theorem.
-/
theorem finiteWordLowerL1_packing_cons_iff
    {leftDepth rightDepth : ℕ}
    {initial next leftTerminal rightTerminal : CAPWindowClass}
    (edge : CAPWindowEdge)
    (leftTarget rightTarget : edgeTarget edge = initial)
    (leftSource rightSource : edgeSource edge = next)
    (left :
      CAPWindowFiniteWord leftDepth next leftTerminal)
    (right :
      CAPWindowFiniteWord rightDepth next rightTerminal) :
    etaConjReal ^ (leftDepth + 1) +
          etaConjReal ^ (rightDepth + 1) ≤
        finiteWordLowerL1
          (.cons edge leftTarget leftSource left)
          (.cons edge rightTarget rightSource right) ↔
      etaConjReal ^ leftDepth +
          etaConjReal ^ rightDepth ≤
        finiteWordLowerL1 left right := by
  rw [finiteWordLowerL1_cons_cons]
  simp only [pow_succ']
  constructor <;> intro hypothesis
  · have hscaled :
        etaConjReal *
              (etaConjReal ^ leftDepth +
                etaConjReal ^ rightDepth) ≤
            etaConjReal * finiteWordLowerL1 left right := by
        convert hypothesis using 1 <;> ring
    exact
      le_of_mul_le_mul_left hscaled etaConjReal_pos
  · have hscaled :
        etaConjReal *
              (etaConjReal ^ leftDepth +
                etaConjReal ^ rightDepth) ≤
            etaConjReal * finiteWordLowerL1 left right :=
      mul_le_mul_of_nonneg_left hypothesis
        etaConjReal_pos.le
    convert hscaled using 1 <;> ring

end

end EEPRH.HatHull.CAPFWindowFirstReturnPacking
