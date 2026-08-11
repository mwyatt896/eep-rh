import EEPRH.AnalyticEEP.NativePositiveRealCompletedEulerEEP

/-!
# Canonical native reflection completion on the two outer real rays

The completed EEP Euler cell has been constructed unconditionally for every
real `σ > 1`.  Native critical reflection sends that ray to `σ < 0`.
Consequently the positive construction determines, without analytic
continuation, a canonical reflected value on

`(-∞, 0) ∪ (1, ∞)`.

This module builds that two-ray object and proves its exact EEP reflection
law, positivity, nonvanishing, and chirality invariance.  No value is assigned
inside the closed strip `[0,1]`; hence this is not meromorphic continuation,
a completed functional equation on all parameters, Xi, or RH.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeOuterReflectionCompletion

open scoped QuadraticAlgebra

noncomputable section

open NativePositiveRealCompletedEuler

/-- The native real parameter lies on one of the two reflection-related rays. -/
def OuterEulerDomain (σ : ℝ) : Prop :=
  1 < σ ∨ σ < 0

/-- Critical reflection preserves the two-ray outer domain. -/
theorem outerEulerDomain_reflect
    {σ : ℝ}
    (hσ : OuterEulerDomain σ) :
    OuterEulerDomain (1 - σ) := by
  rcases hσ with hpos | hneg
  · right
    linarith
  · left
    linarith

/-- Critical reflection is involutive on real parameters. -/
@[simp]
theorem realParameterReflect_involutive
    (σ : ℝ) :
    1 - (1 - σ) = σ := by
  ring

/--
Choose the member of a reflected outer-domain pair which lies on the proved
Euler-convergence ray.
-/
def positiveRepresentative
    (σ : ℝ) :
    ℝ :=
  if 1 < σ then σ else 1 - σ

/-- On the positive ray the representative is the parameter itself. -/
theorem positiveRepresentative_of_pos
    {σ : ℝ}
    (hσ : 1 < σ) :
    positiveRepresentative σ = σ := by
  simp [positiveRepresentative, hσ]

/-- On the negative ray the representative is its critical reflection. -/
theorem positiveRepresentative_of_neg
    {σ : ℝ}
    (hσ : σ < 0) :
    positiveRepresentative σ = 1 - σ := by
  have hnot : ¬ 1 < σ := by
    linarith
  simp [positiveRepresentative, hnot]

/-- Every outer-domain pair has a representative strictly to the right of 1. -/
theorem positiveRepresentative_gt_one
    {σ : ℝ}
    (hσ : OuterEulerDomain σ) :
    1 < positiveRepresentative σ := by
  rcases hσ with hpos | hneg
  · simpa [positiveRepresentative_of_pos hpos] using hpos
  · rw [positiveRepresentative_of_neg hneg]
    linarith

/-- Both members of a reflected pair choose the same positive representative. -/
theorem positiveRepresentative_reflect
    {σ : ℝ}
    (hσ : OuterEulerDomain σ) :
    positiveRepresentative (1 - σ) =
      positiveRepresentative σ := by
  rcases hσ with hpos | hneg
  · have hreflectNeg : 1 - σ < 0 := by
      linarith
    rw [positiveRepresentative_of_neg hreflectNeg,
      positiveRepresentative_of_pos hpos]
    ring
  · have hreflectPos : 1 < 1 - σ := by
      linarith
    rw [positiveRepresentative_of_pos hreflectPos,
      positiveRepresentative_of_neg hneg]

/--
The full native completed Euler cell on the two outer rays.

The definition evaluates only the already-proved positive-real EEP object;
the negative ray is reached by native critical reflection.
-/
def outerCompletedEulerEEP
    (σ : ℝ) :
    NativeAnalyticEuler.AnalyticCarrier :=
  positiveRealCompletedEulerEEP
    (positiveRepresentative σ)

/-- Exact agreement with the positive-real construction on `σ > 1`. -/
theorem outerCompletedEulerEEP_of_pos
    {σ : ℝ}
    (hσ : 1 < σ) :
    outerCompletedEulerEEP σ =
      positiveRealCompletedEulerEEP σ := by
  simp [outerCompletedEulerEEP,
    positiveRepresentative_of_pos hσ]

/-- The negative-ray value is exactly the reflected positive-ray value. -/
theorem outerCompletedEulerEEP_of_neg
    {σ : ℝ}
    (hσ : σ < 0) :
    outerCompletedEulerEEP σ =
      positiveRealCompletedEulerEEP (1 - σ) := by
  simp [outerCompletedEulerEEP,
    positiveRepresentative_of_neg hσ]

/--
Exact native functional equation on the complete two-ray outer domain.

This is a theorem of the constructed object, not an assumed identification of
the two channels.
-/
theorem outerCompletedEulerEEP_reflect
    {σ : ℝ}
    (hσ : OuterEulerDomain σ) :
    outerCompletedEulerEEP (1 - σ) =
      outerCompletedEulerEEP σ := by
  unfold outerCompletedEulerEEP
  rw [positiveRepresentative_reflect hσ]

/-- The two-ray completion remains on the native scalar line. -/
@[simp]
theorem outerCompletedEulerEEP_hat
    (σ : ℝ) :
    (outerCompletedEulerEEP σ).im = 0 :=
  positiveRealCompletedEulerEEP_hat
    (positiveRepresentative σ)

/-- Strict positivity everywhere on the two outer rays. -/
theorem outerCompletedEulerEEP_re_pos
    {σ : ℝ}
    (hσ : OuterEulerDomain σ) :
    0 < (outerCompletedEulerEEP σ).re := by
  exact positiveRealCompletedEulerEEP_re_pos
    (positiveRepresentative_gt_one hσ)

/-- Nonvanishing everywhere on the two outer rays. -/
theorem outerCompletedEulerEEP_ne_zero
    {σ : ℝ}
    (hσ : OuterEulerDomain σ) :
    outerCompletedEulerEEP σ ≠ 0 :=
  positiveRealCompletedEulerEEP_ne_zero
    (positiveRepresentative_gt_one hσ)

/-- Native Hat chirality fixes the two-ray completed value. -/
@[simp]
theorem conj_outerCompletedEulerEEP
    (σ : ℝ) :
    Hat.conj (outerCompletedEulerEEP σ) =
      outerCompletedEulerEEP σ :=
  conj_positiveRealCompletedEulerEEP
    (positiveRepresentative σ)

/-- Summary of the exact achieved outer-domain completion. -/
theorem nativeOuterReflectionCompletion_characterization
    {σ : ℝ}
    (hσ : OuterEulerDomain σ) :
    outerCompletedEulerEEP (1 - σ) =
        outerCompletedEulerEEP σ ∧
      0 < (outerCompletedEulerEEP σ).re ∧
      (outerCompletedEulerEEP σ).im = 0 ∧
      outerCompletedEulerEEP σ ≠ 0 ∧
      Hat.conj (outerCompletedEulerEEP σ) =
        outerCompletedEulerEEP σ :=
  ⟨outerCompletedEulerEEP_reflect hσ,
    outerCompletedEulerEEP_re_pos hσ,
    outerCompletedEulerEEP_hat σ,
    outerCompletedEulerEEP_ne_zero hσ,
    conj_outerCompletedEulerEEP σ⟩

end

end NativeOuterReflectionCompletion
end AnalyticEEP
end HatHull
end EEPRH
