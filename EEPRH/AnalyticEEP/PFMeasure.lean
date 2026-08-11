import EEPRH.AnalyticEEP.CylinderHilbert
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact Perron--Frobenius data of the Hat hierarchy

The positive real Hat inflation root is

`η₊ = (3 + √5) / 2`,

and the area/substitution scale is

`Λ = η₊² = (7 + 3√5) / 2`.

For the published ordered substitution words, the exact positive right
Perron--Frobenius weights (normalized by `w(H)=1`) are

* `w(H) = 1`;
* `w(T) = 8 - 3η₊`;
* `w(P) = 2η₊ - 14/3`; and
* `w(F) = 2/3`.

This module proves positivity and the four exact balance equations

`∑_{child slot of parent} w(child) = Λ w(parent)`.

Consequently the slot weights obtained by dividing by `Λ w(parent)` are
honest probability distributions.  These are the normalization data needed
for the finite cylinder adjunction; they are derived from the published Hat
substitution rather than chosen afterward.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open MetaTile

/-- Positive real embedding of the native Hat inflation unit. -/
noncomputable def etaReal : ℝ :=
  (3 + Real.sqrt 5) / 2

/-- Real area/substitution scale of one Hat inflation. -/
noncomputable def areaScale : ℝ :=
  etaReal ^ 2

/-- The positive Hat root satisfies its defining polynomial. -/
theorem etaReal_relation :
    etaReal ^ 2 - 3 * etaReal + 1 = 0 := by
  have hsqrt : (Real.sqrt 5) ^ 2 = 5 := by
    norm_num
  rw [etaReal]
  nlinarith

/-- The exact closed form of the area scale. -/
theorem areaScale_eq :
    areaScale = (7 + 3 * Real.sqrt 5) / 2 := by
  have hsqrt : (Real.sqrt 5) ^ 2 = 5 := by
    norm_num
  rw [areaScale, etaReal]
  nlinarith

theorem etaReal_pos :
    0 < etaReal := by
  rw [etaReal]
  positivity

theorem areaScale_pos :
    0 < areaScale := by
  rw [areaScale]
  exact pow_pos etaReal_pos 2

/-- Exact positive right PF weight of one published Hat metatile. -/
noncomputable def pfWeight : MetaTile → ℝ
  | H => 1
  | T => 8 - 3 * etaReal
  | P => 2 * etaReal - 14 / 3
  | F => 2 / 3

/-- Every Hat metatile has strictly positive PF weight. -/
theorem pfWeight_pos
    (parent : MetaTile) :
    0 < pfWeight parent := by
  have hsqrtSq : (Real.sqrt 5) ^ 2 = 5 := by
    norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 5 :=
    Real.sqrt_nonneg 5
  cases parent with
  | H =>
      norm_num [pfWeight]
  | T =>
      rw [pfWeight, etaReal]
      nlinarith
  | P =>
      rw [pfWeight, etaReal]
      nlinarith
  | F =>
      norm_num [pfWeight]

/-- Sum of the PF weights of all ordered child slots. -/
noncomputable def childWeightSum
    (parent : MetaTile) :
    ℝ :=
  ((substitutionWord parent).map pfWeight).sum

/-- Exact Hat PF balance equation. -/
theorem childWeightSum_eq
    (parent : MetaTile) :
    childWeightSum parent =
      areaScale * pfWeight parent := by
  have heta := etaReal_relation
  cases parent <;>
    simp [childWeightSum, substitutionWord, pfWeight,
      areaScale] <;>
    nlinarith

/-- Probability assigned to one declared child slot. -/
noncomputable def slotProbability
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    ℝ :=
  pfWeight (childType parent slot) /
    (areaScale * pfWeight parent)

/-- Every declared child slot has positive probability. -/
theorem slotProbability_pos
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    0 < slotProbability parent slot := by
  apply div_pos
  · exact pfWeight_pos _
  · exact mul_pos areaScale_pos (pfWeight_pos parent)

/--
The ordered child-slot probabilities sum to one for each parent metatile.
-/
theorem sum_slotProbability
    (parent : MetaTile) :
    ∑ slot : ChildSlot parent,
      slotProbability parent slot = 1 := by
  have hdenom :
      areaScale * pfWeight parent ≠ 0 :=
    ne_of_gt (mul_pos areaScale_pos (pfWeight_pos parent))
  have hchildren :
      (∑ slot : ChildSlot parent,
        pfWeight (childType parent slot)) =
        childWeightSum parent := by
    simpa [childType, childWeightSum] using
      (Fin.sum_univ_fun_getElem
        (substitutionWord parent) pfWeight)
  calc
    (∑ slot : ChildSlot parent,
        slotProbability parent slot) =
        (∑ slot : ChildSlot parent,
          pfWeight (childType parent slot)) /
            (areaScale * pfWeight parent) := by
      rw [Finset.sum_div]
      rfl
    _ = childWeightSum parent /
          (areaScale * pfWeight parent) := by
      rw [hchildren]
    _ = 1 := by
      rw [childWeightSum_eq]
      exact div_self hdenom

/-- Slot probabilities are in the closed unit interval. -/
theorem slotProbability_le_one
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    slotProbability parent slot ≤ 1 := by
  have hsum := sum_slotProbability parent
  calc
    slotProbability parent slot ≤
        ∑ other : ChildSlot parent,
          slotProbability parent other := by
      exact
        Finset.single_le_sum
          (fun other _ => (slotProbability_pos parent other).le)
          (Finset.mem_univ slot)
    _ = 1 := hsum

end AnalyticEEP
end HatHull
end EEPRH
