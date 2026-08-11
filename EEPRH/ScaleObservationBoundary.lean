import EEPRH.GlobalEEP
import Mathlib.Data.Real.Basic

/-!
# Recovery of a state versus observation at changing scale

Exact recovery says that every admissible view reconstructs the same complete
state.  It does not say that a *scale-indexed family* of observables takes the
same value on that state.

The model below makes the distinction explicit.  The complete arithmetic
state is one real sequence.  Every view contains and recovers that same
sequence exactly, while its coordinate at depth `J` can grow geometrically.
-/

namespace EEPRH

/-- A recovery system whose complete arithmetic state is one real sequence. -/
def sequenceGlobalEEPSystem : GlobalEEPSystem where
  HatState := Unit
  ArithmeticState := ℕ → ℝ
  View := fun _ => GlobalEEPState Unit (ℕ → ℝ)
  view := fun _ x => x
  complement_forces := by
    intro _ _ _ h
    exact h

namespace sequenceGlobalEEPSystem

/-- One complete state with the scale profile `q ^ J`. -/
def geometricState (q : ℝ) : sequenceGlobalEEPSystem.State where
  tiling := ()
  arithmetic := fun J => q ^ J

/-- Read the arithmetic coordinate belonging to hierarchy depth `J`. -/
def scaleRead (J : ℕ) :
    sequenceGlobalEEPSystem.State → ℝ :=
  fun x => x.arithmetic J

/-- Every hierarchy view reconstructs the same complete geometric-profile state. -/
theorem geometricState_stronglyRecovered (q : ℝ) :
    sequenceGlobalEEPSystem.StronglyRecovered (geometricState q) :=
  sequenceGlobalEEPSystem.stronglyRecovered (geometricState q)

/--
Despite exact recovery of the complete state, its readings at adjacent scales
obey a geometric evolution law.
-/
theorem scaleRead_geometricState_succ
    (q : ℝ)
    (J : ℕ) :
    scaleRead (J + 1) (geometricState q) =
      q * scaleRead J (geometricState q) := by
  simp [scaleRead, geometricState, pow_succ, mul_comm]

/--
Thus exact recovery is compatible with a genuinely expanding scale reading.
The contradiction used by `EulerEEPRealization` requires the Euler residue to
be one fixed observable after recovery, not merely a coordinate indexed by
the hierarchy depth.
-/
theorem recovered_state_can_have_expanding_scale_reading :
    ∃ (q : ℝ) (x : sequenceGlobalEEPSystem.State),
      1 < q ∧
      sequenceGlobalEEPSystem.StronglyRecovered x ∧
      ∀ J : ℕ, scaleRead (J + 1) x = q * scaleRead J x := by
  refine ⟨2, geometricState 2, by norm_num, geometricState_stronglyRecovered 2, ?_⟩
  intro J
  exact scaleRead_geometricState_succ 2 J

end sequenceGlobalEEPSystem

end EEPRH
