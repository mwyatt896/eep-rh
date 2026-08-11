import EEPRH.Riemann
import Mathlib.Tactic.NormNum

/-!
# The logical boundary of the abstract Euler--EEP realization

This file proves that mere existence of an abstract `EulerEEPRealization` is
equivalent to RH.  The reverse direction uses a one-state recovery system, so
it has no geometry.  Consequently a successful EEP proof must construct the
realization from independently stated Hat arithmetic laws; it is not enough to
postulate the fields of the structure.
-/

namespace EEPRH

/-- The one-state recovery system used only to audit the logical strength of
the abstract realization interface. -/
def oneStateGlobalEEPSystem : GlobalEEPSystem where
  HatState := Unit
  ArithmeticState := Unit
  View := fun _ => Unit
  view := fun _ _ => ()
  complement_forces := by
    intro J x y h
    cases x
    cases y
    rfl

/--
Under RH, the one-state system carries a vacuous abstract Euler realization.
This construction deliberately contains no Hat geometry.
-/
noncomputable def oneStateEulerRealization_of_rh
    (hRH : RiemannHypothesis) :
    EulerEEPRealization oneStateGlobalEEPSystem IsNontrivialRiemannZero := by
  classical
  exact
    { stateOfZero := fun _ _ => ⟨(), ()⟩
      observable := fun _ => 1
      factor := fun ρ _ => if IsNontrivialRiemannZero ρ then 1 else 2
      observable_ne_zero := by
        intro ρ hzero
        norm_num
      factor_gt_one := by
        intro ρ ω hω hright
        by_cases hrel : IsNontrivialRiemannZero ρ
        · have hcritical : ρ.re = (1 / 2 : ℝ) :=
            (riemannHypothesis_iff.mp hRH) ρ hrel
          rw [hcritical] at hright
          linarith
        · simp [hrel]
      evolution := by
        intro ρ hzero ω J
        simp [hzero, GlobalEEPSystem.recoveredAmplitude] }

/--
Existence of an abstract Euler realization on some recovery system is
logically equivalent to RH.
-/
theorem exists_eulerEEPRealization_iff_riemannHypothesis :
    (∃ S : GlobalEEPSystem,
        Nonempty (EulerEEPRealization S IsNontrivialRiemannZero)) ↔
      RiemannHypothesis := by
  constructor
  · rintro ⟨S, E⟩
    exact riemannHypothesis_of_eep E.some
  · intro hRH
    exact ⟨oneStateGlobalEEPSystem,
      ⟨oneStateEulerRealization_of_rh hRH⟩⟩

end EEPRH
