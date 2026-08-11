import EEPRH.ExpandingMode
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# From the EEP expanding-mode exclusion to a critical-line theorem

This file proves the final logical implication for an abstract predicate on
complex points.  A later file instantiates that predicate with the
nontrivial zeros of the Riemann zeta function.
-/

namespace EEPRH

open Complex
open scoped ComplexConjugate

/-- Every point selected by `IsRelevant` lies on the critical line. -/
def CriticalLineHypothesis (IsRelevant : ℂ → Prop) : Prop :=
  ∀ ρ : ℂ, IsRelevant ρ → ρ.re = (1 / 2 : ℝ)

/-- The reflection symmetry around the critical line. -/
def HasCriticalReflection (IsRelevant : ℂ → Prop) : Prop :=
  ∀ ρ : ℂ, IsRelevant ρ → IsRelevant (1 - conj ρ)

/--
The concrete bridge that remains to be instantiated for the completed zeta
function.  Its evolution field states the previously derived hierarchy-mode
law inside one unified global EEP state.
-/
structure EulerEEPRealization
    (S : GlobalEEPSystem)
    (IsRelevant : ℂ → Prop) where
  stateOfZero :
    ∀ ρ : ℂ, IsRelevant ρ → S.State
  observable :
    S.State → ℝ
  factor :
    ℂ → ℝ → ℝ
  observable_ne_zero :
    ∀ (ρ : ℂ) (hzero : IsRelevant ρ),
      observable (stateOfZero ρ hzero) ≠ 0
  factor_gt_one :
    ∀ (ρ : ℂ) (ω : ℝ),
      0 < ω →
      (1 / 2 : ℝ) + ω < ρ.re →
      1 < factor ρ ω
  evolution :
    ∀ (ρ : ℂ) (hzero : IsRelevant ρ) (ω : ℝ) (J : ℕ),
      S.recoveredAmplitude observable (stateOfZero ρ hzero) (J + 1) =
        factor ρ ω *
          S.recoveredAmplitude observable (stateOfZero ρ hzero) J

namespace EulerEEPRealization

variable
  {S : GlobalEEPSystem}
  {IsRelevant : ℂ → Prop}
  (E : EulerEEPRealization S IsRelevant)

include E

/-- At every positive offset, no zero lies to the right of that offset. -/
theorem zero_re_le_half_add
    (ρ : ℂ)
    (hzero : IsRelevant ρ)
    (ω : ℝ)
    (hω : 0 < ω) :
    ρ.re ≤ (1 / 2 : ℝ) + ω := by
  by_contra hnot
  have hright : (1 / 2 : ℝ) + ω < ρ.re := lt_of_not_ge hnot
  exact GlobalEEPSystem.no_expanding_recovered_mode S
    E.observable
    (E.stateOfZero ρ hzero)
    (E.factor ρ ω)
    (E.observable_ne_zero ρ hzero)
    (E.factor_gt_one ρ ω hω hright)
    (E.evolution ρ hzero ω)

/-- Letting the positive offset shrink excludes every zero right of `1/2`. -/
theorem zero_re_le_half
    (ρ : ℂ)
    (hzero : IsRelevant ρ) :
    ρ.re ≤ (1 / 2 : ℝ) := by
  by_contra hnot
  have hright : (1 / 2 : ℝ) < ρ.re := lt_of_not_ge hnot
  let ω : ℝ := (ρ.re - (1 / 2 : ℝ)) / 2
  have hω : 0 < ω := by
    dsimp [ω]
    linarith
  have hbound :=
    EulerEEPRealization.zero_re_le_half_add E ρ hzero ω hω
  dsimp [ω] at hbound
  linarith

/--
Critical reflection upgrades the one-sided EEP exclusion to the full
critical-line statement.
-/
theorem criticalLineHypothesis
    (hreflect : HasCriticalReflection IsRelevant) :
    CriticalLineHypothesis IsRelevant := by
  intro ρ hzero
  have hupper : ρ.re ≤ (1 / 2 : ℝ) :=
    EulerEEPRealization.zero_re_le_half E ρ hzero
  have hreflectedZero : IsRelevant (1 - conj ρ) :=
    hreflect ρ hzero
  have hreflectedUpper :
      (1 - conj ρ).re ≤ (1 / 2 : ℝ) :=
    EulerEEPRealization.zero_re_le_half E (1 - conj ρ) hreflectedZero
  simp only [sub_re, one_re, conj_re] at hreflectedUpper
  linarith

end EulerEEPRealization

end EEPRH
