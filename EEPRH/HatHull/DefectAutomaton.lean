import EEPRH.HatHull.SpatialRecovery
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Finite defect-automaton criterion for the open singular-pair step

Border forcing and deflation reduce a bounded Hat disagreement to one of
finitely many collared defect states.  A genuine bounded singular pair would
remain nonempty under every deflation.  In a finite deterministic automaton,
such an infinite orbit must eventually enter a nonempty cycle.

This file proves that reduction abstractly.  Therefore a complete finite
collared automaton plus a certificate that it has no nonempty cycle is enough
to close the singular-pair theorem.  Conversely, checking only finitely many
patch radii without a complete state automaton is not enough.
-/

namespace EEPRH
namespace HatHull

/-- A finite deterministic automaton of collared bounded defects. -/
structure DefectAutomaton where
  State : Type
  stateFintype : Fintype State
  stateDecidableEq : DecidableEq State
  empty : State
  deflate : State → State

namespace DefectAutomaton

attribute [instance] DefectAutomaton.stateFintype
attribute [instance] DefectAutomaton.stateDecidableEq

variable (A : DefectAutomaton)

/-- A defect remains nonempty through every number of deflations. -/
def Persistent (state : A.State) : Prop :=
  ∀ depth : ℕ, A.deflate^[depth] state ≠ A.empty

/-- There is no periodic deflation orbit containing a nonempty defect. -/
def NoNonemptyCycle : Prop :=
  ∀ (state : A.State) (period : ℕ),
    0 < period →
      A.deflate^[period] state = state →
        state = A.empty

/-- Every orbit of a self-map on a finite type contains a repeated state. -/
theorem finite_orbit_repeats (start : A.State) :
    ∃ first second : Fin (Fintype.card A.State + 1),
      first ≠ second ∧
        A.deflate^[first.1] start =
          A.deflate^[second.1] start := by
  exact
    Fintype.exists_ne_map_eq_of_card_lt
      (fun index : Fin (Fintype.card A.State + 1) =>
        A.deflate^[index.1] start)
      (by simp)

/--
A persistent defect in a finite automaton produces a nonempty periodic
defect state.
-/
theorem persistent_produces_nonempty_cycle
    {start : A.State}
    (hpersistent : A.Persistent start) :
    ∃ state : A.State, ∃ period : ℕ,
      state ≠ A.empty ∧
        0 < period ∧
          A.deflate^[period] state = state := by
  rcases A.finite_orbit_repeats start with
    ⟨first, second, hne, hrepeated⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · let state := A.deflate^[first.1] start
    let period := second.1 - first.1
    refine ⟨state, period, hpersistent first.1, Nat.sub_pos_of_lt hlt, ?_⟩
    change A.deflate^[second.1 - first.1]
        (A.deflate^[first.1] start) =
      A.deflate^[first.1] start
    rw [← Function.iterate_add_apply]
    have hadd : second.1 - first.1 + first.1 = second.1 :=
      Nat.sub_add_cancel (Nat.le_of_lt hlt)
    rw [hadd]
    exact hrepeated.symm
  · let state := A.deflate^[second.1] start
    let period := first.1 - second.1
    refine ⟨state, period, hpersistent second.1, Nat.sub_pos_of_lt hgt, ?_⟩
    change A.deflate^[first.1 - second.1]
        (A.deflate^[second.1] start) =
      A.deflate^[second.1] start
    rw [← Function.iterate_add_apply]
    have hadd : first.1 - second.1 + second.1 = first.1 :=
      Nat.sub_add_cancel (Nat.le_of_lt hgt)
    rw [hadd]
    exact hrepeated

/-- No-cycle certification excludes every persistent bounded defect. -/
theorem no_persistent_of_noNonemptyCycle
    (hcycle : A.NoNonemptyCycle) :
    ∀ state : A.State, ¬ A.Persistent state := by
  intro state hpersistent
  rcases A.persistent_produces_nonempty_cycle hpersistent with
    ⟨cycleState, period, hnonempty, hperiod, hcycleState⟩
  exact hnonempty (hcycle cycleState period hperiod hcycleState)

/--
An exact bridge from spatial singular pairs to the finite defect automaton.
The crucial completeness field says every genuine pair yields a persistent
automaton state; it cannot disappear during collar normalization.
-/
structure EncodesSingularPairs
    (S : SpatialComplementSystem) where
  encode :
    (left right : S.State) →
      S.IsBoundedSingularPair left right →
        A.State
  persistent :
    ∀ (left right : S.State)
      (hpair : S.IsBoundedSingularPair left right),
      A.Persistent (encode left right hpair)

/--
A complete finite defect automaton with no nonempty cycle proves full
spatial-complement recovery.
-/
theorem fullComplementRecovery_of_defectAutomaton
    {S : SpatialComplementSystem}
    (encoding : A.EncodesSingularPairs S)
    (hcycle : A.NoNonemptyCycle) :
    S.FullComplementRecovery := by
  rw [SpatialComplementSystem.fullComplementRecovery_iff_noBoundedSingularPair]
  intro left right hpair
  exact
    (A.no_persistent_of_noNonemptyCycle hcycle
      (encoding.encode left right hpair))
      (encoding.persistent left right hpair)

end DefectAutomaton

end HatHull
end EEPRH
