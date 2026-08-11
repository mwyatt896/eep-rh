import EEPRH.CriticalLine
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The explicit Hat hierarchy factor

This file verifies the elementary analytic fact used by the expanding-mode
argument: an off-critical exponent gives a factor strictly larger than one
when the Hat inflation base is greater than one.
-/

namespace EEPRH

open Complex

/-- The hierarchy multiplier `η ^ (Re ρ - 1/2 - ω)`. -/
noncomputable def hierarchyFactor
    (η : ℝ)
    (ρ : ℂ)
    (ω : ℝ) : ℝ :=
  η ^ (ρ.re - (1 / 2 : ℝ) - ω)

theorem hierarchyFactor_gt_one
    {η : ℝ}
    (hη : 1 < η)
    (ρ : ℂ)
    (ω : ℝ)
    (hright : (1 / 2 : ℝ) + ω < ρ.re) :
    1 < hierarchyFactor η ρ ω := by
  apply Real.one_lt_rpow hη
  linarith

/--
The remaining concrete Euler–EEP data once the multiplier itself has been
fixed to the Hat hierarchy factor.
-/
structure HatEulerEEPData
    (S : GlobalEEPSystem)
    (IsRelevant : ℂ → Prop)
    (η : ℝ) where
  stateOfZero :
    ∀ ρ : ℂ, IsRelevant ρ → S.State
  observable :
    S.State → ℝ
  observable_ne_zero :
    ∀ (ρ : ℂ) (hzero : IsRelevant ρ),
      observable (stateOfZero ρ hzero) ≠ 0
  evolution :
    ∀ (ρ : ℂ) (hzero : IsRelevant ρ) (ω : ℝ) (J : ℕ),
      S.recoveredAmplitude observable (stateOfZero ρ hzero) (J + 1) =
        hierarchyFactor η ρ ω *
          S.recoveredAmplitude observable (stateOfZero ρ hzero) J

namespace HatEulerEEPData

/-- Package concrete Hat-factor data into the generic EEP realization. -/
noncomputable def toEulerEEPRealization
    {S : GlobalEEPSystem}
    {IsRelevant : ℂ → Prop}
    {η : ℝ}
    (D : HatEulerEEPData S IsRelevant η)
    (hη : 1 < η) :
    EulerEEPRealization S IsRelevant where
  stateOfZero := D.stateOfZero
  observable := D.observable
  factor := hierarchyFactor η
  observable_ne_zero := D.observable_ne_zero
  factor_gt_one := by
    intro ρ ω _hω hright
    exact hierarchyFactor_gt_one hη ρ ω hright
  evolution := D.evolution

end HatEulerEEPData

end EEPRH
