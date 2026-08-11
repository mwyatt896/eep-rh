import EEPRH.AnalyticEEP.PFCylinderAdjunction

/-!
# Stationary Hat hierarchy weights

The right Perron--Frobenius weights normalize the children of one parent.
For a two-sided hierarchy flow one also needs the positive left weights.  In
the published `H,T,P,F` basis, with `Λ = η₊²`, an exact left eigenvector is

`(Λ, 1, Λ - 2, Λ + 1)`.

Multiplying the left and right weights produces a stationary parent mass.
Its total mass is exactly `15`.  This module proves those statements from the
four published substitution words and thereby supplies the finite-cylinder
stationary data required by a two-sided natural extension.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open MetaTile

/-- Positive left Perron--Frobenius weight of the Hat substitution. -/
noncomputable def pfLeftWeight : MetaTile → ℝ
  | H => areaScale
  | T => 1
  | P => areaScale - 2
  | F => areaScale + 1

theorem areaScale_gt_six :
    6 < areaScale := by
  rw [areaScale_eq]
  have hsqrt : 2 < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg (5 : ℝ),
      Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num)]
  nlinarith

/-- Every left PF weight is strictly positive. -/
theorem pfLeftWeight_pos
    (tile : MetaTile) :
    0 < pfLeftWeight tile := by
  cases tile with
  | H =>
      simpa [pfLeftWeight] using areaScale_pos
  | T =>
      norm_num [pfLeftWeight]
  | P =>
      simp only [pfLeftWeight]
      linarith [areaScale_gt_six]
  | F =>
      simp only [pfLeftWeight]
      linarith [areaScale_pos]

/-- Sum over the four source-visible Hat metatile types. -/
theorem sum_metaTile
    (value : MetaTile → ℝ) :
    ∑ tile : MetaTile, value tile =
      value H + value T + value P + value F := by
  classical
  have huniv :
      (Finset.univ : Finset MetaTile) =
        {H, T, P, F} := by
    ext tile
    cases tile <;> simp
  rw [huniv]
  simp [add_assoc]

/-- Explicit incidence table corresponding to the four published words. -/
def incidenceValue : MetaTile → MetaTile → ℕ
  | H, H => 3
  | H, T => 1
  | H, P => 3
  | H, F => 3
  | T, H => 1
  | T, T => 0
  | T, P => 0
  | T, F => 0
  | P, H => 2
  | P, T => 0
  | P, P => 1
  | P, F => 2
  | F, H => 2
  | F, T => 0
  | F, P => 1
  | F, F => 3

@[simp]
theorem incidence_eq_value
    (parent child : MetaTile) :
    incidence parent child = incidenceValue parent child := by
  cases parent <;> cases child <;> decide

/-- Exact column sum against the left PF weight. -/
noncomputable def parentWeightSum
    (child : MetaTile) :
    ℝ :=
  ∑ parent : MetaTile,
    pfLeftWeight parent * incidence parent child

/-- The declared left weights satisfy the exact Hat PF balance equation. -/
theorem parentWeightSum_eq
    (child : MetaTile) :
    parentWeightSum child =
      areaScale * pfLeftWeight child := by
  have hscale :
      areaScale ^ 2 - 7 * areaScale + 1 = 0 := by
    rw [areaScale, pow_two]
    nlinarith [etaReal_relation]
  rw [parentWeightSum, sum_metaTile]
  cases child <;>
    norm_num [pfLeftWeight, incidence_eq_value, incidenceValue] <;>
    nlinarith

/-- Unnormalized stationary mass of one metatile state. -/
noncomputable def stationaryMass
    (tile : MetaTile) :
    ℝ :=
  pfLeftWeight tile * pfWeight tile

/-- Every stationary parent mass is positive. -/
theorem stationaryMass_pos
    (tile : MetaTile) :
    0 < stationaryMass tile :=
  mul_pos (pfLeftWeight_pos tile) (pfWeight_pos tile)

/-- The four exact stationary masses have total mass `15`. -/
theorem sum_stationaryMass :
    ∑ tile : MetaTile, stationaryMass tile = 15 := by
  have hscale :
      areaScale ^ 2 - 7 * areaScale + 1 = 0 := by
    rw [areaScale, pow_two]
    nlinarith [etaReal_relation]
  rw [sum_metaTile]
  simp only [stationaryMass, pfLeftWeight, pfWeight]
  have hetaScale :
      areaScale = 3 * etaReal - 1 := by
    rw [areaScale]
    nlinarith [etaReal_relation]
  rw [hetaScale]
  nlinarith [etaReal_relation]

/-- Normalized stationary distribution on metatile types. -/
noncomputable def stationaryProbability
    (tile : MetaTile) :
    ℝ :=
  stationaryMass tile / 15

theorem stationaryProbability_pos
    (tile : MetaTile) :
    0 < stationaryProbability tile := by
  exact div_pos (stationaryMass_pos tile) (by norm_num)

theorem sum_stationaryProbability :
    ∑ tile : MetaTile, stationaryProbability tile = 1 := by
  unfold stationaryProbability
  rw [← Finset.sum_div, sum_stationaryMass]
  norm_num

/--
Aggregated probability that one child chosen from `parent` has type `child`.
-/
noncomputable def typeTransitionProbability
    (parent child : MetaTile) :
    ℝ :=
  incidence parent child * pfWeight child /
    (areaScale * pfWeight parent)

/-- Each aggregated transition probability is nonnegative. -/
theorem typeTransitionProbability_nonneg
    (parent child : MetaTile) :
    0 ≤ typeTransitionProbability parent child := by
  exact
    div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pfWeight_pos child).le)
      (mul_pos areaScale_pos (pfWeight_pos parent)).le

/-- Grouping the ordered child word by type recovers its PF weight sum. -/
theorem incidenceWeightSum_eq_childWeightSum
    (parent : MetaTile) :
    ∑ child : MetaTile,
      incidence parent child * pfWeight child =
      childWeightSum parent := by
  rw [sum_metaTile]
  cases parent <;>
    norm_num [incidence_eq_value, incidenceValue, pfWeight,
      childWeightSum, substitutionWord] <;>
    ring

/-- The aggregated child-type transitions from one parent sum to one. -/
theorem sum_typeTransitionProbability
    (parent : MetaTile) :
    ∑ child : MetaTile,
      typeTransitionProbability parent child = 1 := by
  unfold typeTransitionProbability
  rw [← Finset.sum_div]
  rw [incidenceWeightSum_eq_childWeightSum]
  rw [childWeightSum_eq]
  exact
    div_self
      (ne_of_gt
        (mul_pos areaScale_pos (pfWeight_pos parent)))

/-- One stationary transition summand in factored PF form. -/
theorem stationaryTransition_summand
    (parent child : MetaTile) :
    stationaryProbability parent *
        typeTransitionProbability parent child =
      (pfWeight child / (15 * areaScale)) *
        (pfLeftWeight parent * incidence parent child) := by
  have harea : areaScale ≠ 0 := ne_of_gt areaScale_pos
  have hweight : pfWeight parent ≠ 0 :=
    ne_of_gt (pfWeight_pos parent)
  unfold stationaryProbability stationaryMass
    typeTransitionProbability
  field_simp [harea, hweight]

/--
The normalized parent masses are stationary under one Hat substitution step.
-/
theorem stationaryProbability_transition
    (child : MetaTile) :
    ∑ parent : MetaTile,
      stationaryProbability parent *
        typeTransitionProbability parent child =
      stationaryProbability child := by
  have harea : areaScale ≠ 0 := ne_of_gt areaScale_pos
  simp_rw [stationaryTransition_summand]
  rw [← Finset.mul_sum]
  change
    (pfWeight child / (15 * areaScale)) *
        parentWeightSum child =
      stationaryProbability child
  rw [parentWeightSum_eq]
  unfold stationaryProbability stationaryMass
  field_simp [harea]

end AnalyticEEP
end HatHull
end EEPRH
