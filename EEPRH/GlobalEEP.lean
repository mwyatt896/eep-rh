import Mathlib.Data.Real.Basic

/-!
# Unified global EEP states and automatic recovery

The arithmetic register is part of the global EEP state.  Recovery therefore
acts on the pair `(tiling, arithmetic)` and not merely on a geometric
projection.

This file contains no zeta-function definitions.
-/

namespace EEPRH

/-- A global EEP state contains both its Hat state and its arithmetic state. -/
structure GlobalEEPState (HatState ArithmeticState : Type) where
  tiling : HatState
  arithmetic : ArithmeticState

/--
A global EEP recovery system. `view J x` is the available complement view at
hierarchy depth `J`.  The sole recovery input is the Hat/EEP forcing fact that
this view is injective on complete unified states.
-/
structure GlobalEEPSystem where
  HatState : Type
  ArithmeticState : Type
  View : ℕ → Type
  view :
    (J : ℕ) →
      GlobalEEPState HatState ArithmeticState →
      View J
  complement_forces :
    ∀ J : ℕ, Function.Injective (view J)

namespace GlobalEEPSystem

variable (S : GlobalEEPSystem)

abbrev State : Type :=
  GlobalEEPState S.HatState S.ArithmeticState

/-- A complement view known to arise from one legal global EEP state. -/
def AdmissibleView (J : ℕ) : Type :=
  Set.range (S.view J)

/-- The admissible complement view of a global EEP state. -/
def restrictedView (J : ℕ) (x : S.State) : S.AdmissibleView J :=
  ⟨S.view J x, ⟨x, rfl⟩⟩

/--
Recover the unique legal global state underlying an admissible complement
view.  Existence comes from admissibility; uniqueness comes from
`complement_forces`.
-/
noncomputable def recover (J : ℕ) (v : S.AdmissibleView J) : S.State :=
  Classical.choose v.property

/-- Recovery of a genuine complement view returns the original global state. -/
theorem recover_restrictedView (J : ℕ) (x : S.State) :
    S.recover J (S.restrictedView J x) = x := by
  apply S.complement_forces J
  exact Classical.choose_spec (S.restrictedView J x).property

/-- The complete state obtained from the depth-`J` complement view. -/
noncomputable def recoveredAt (J : ℕ) (x : S.State) : S.State :=
  S.recover J (S.restrictedView J x)

/--
Strong recovery is not a separate admission condition: every hierarchy view
recovers the same complete global state.
-/
def StronglyRecovered (x : S.State) : Prop :=
  ∀ J : ℕ, S.recoveredAt J x = x

/--
The complement-recovery structure makes every global EEP state strongly
recovered.
-/
theorem stronglyRecovered (x : S.State) : S.StronglyRecovered x := by
  intro J
  exact S.recover_restrictedView J x

/-- Any observable of the recovered unified state is independent of depth. -/
theorem observable_recoveredAt
    {R : Type}
    (observable : S.State → R)
    (x : S.State)
    (J : ℕ) :
    observable (S.recoveredAt J x) = observable x := by
  rw [S.stronglyRecovered x J]

/--
Every real-valued observable of a global EEP state has a cutoff-independent
recovered value and hence a cutoff-independent absolute value.
-/
theorem observable_norm_recoveredAt
    (observable : S.State → ℝ)
    (x : S.State)
    (J : ℕ) :
    |observable (S.recoveredAt J x)| = |observable x| := by
  rw [S.observable_recoveredAt observable x J]

/-- The recovered observable is uniformly bounded by its global value. -/
theorem observable_uniformly_bounded
    (observable : S.State → ℝ)
    (x : S.State) :
    ∃ C : ℝ, ∀ J : ℕ,
      |observable (S.recoveredAt J x)| ≤ C := by
  refine ⟨|observable x|, ?_⟩
  intro J
  rw [S.observable_norm_recoveredAt observable x J]

end GlobalEEPSystem

end EEPRH
