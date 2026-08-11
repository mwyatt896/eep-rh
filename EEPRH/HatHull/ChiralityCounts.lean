import EEPRH.HatHull.HierarchyNative

/-!
# Chirality carried by the exact Hat substitution

The level-zero `H` metatile contains three Hats of one handedness and one of
the opposite handedness.  All four published metatiles have a strictly
positive signed chirality imbalance.  Applying the exact substitution
inventory preserves strict positivity at every level.

Thus the source-visible Hat hierarchy carries a robust majority handedness
at every finite inflation level.  Reflecting the entire construction negates
the signed imbalance and gives the opposite sector.
-/

namespace EEPRH
namespace HatHull

open MetaTile

/-- Reflected physical-Hat counts after `level` hierarchy expansions. -/
def reflectedCount : ℕ → MetaTile → ℕ
  | 0 => baseReflectedCount
  | level + 1 => substituteCount (reflectedCount level)

@[simp]
theorem reflectedCount_zero (parent : MetaTile) :
    reflectedCount 0 parent = baseReflectedCount parent :=
  rfl

@[simp]
theorem reflectedCount_succ (level : ℕ) (parent : MetaTile) :
    reflectedCount (level + 1) parent =
      substituteCount (reflectedCount level) parent :=
  rfl

/--
Signed majority count: positive leaves minus reflected leaves.  Integers avoid
truncated subtraction and make reflection act by literal negation.
-/
def chiralityImbalance : ℕ → MetaTile → ℤ
  | 0 =>
      fun parent =>
        (baseHatCount parent : ℤ) -
          2 * (baseReflectedCount parent : ℤ)
  | level + 1 =>
      fun parent =>
        (substitutionWord parent).map
          (chiralityImbalance level) |>.sum

@[simp]
theorem chiralityImbalance_zero (parent : MetaTile) :
    chiralityImbalance 0 parent =
      (baseHatCount parent : ℤ) -
        2 * (baseReflectedCount parent : ℤ) :=
  rfl

@[simp]
theorem chiralityImbalance_succ (level : ℕ) (parent : MetaTile) :
    chiralityImbalance (level + 1) parent =
      ((substitutionWord parent).map
        (chiralityImbalance level)).sum :=
  rfl

/-- The exact level-zero signed imbalances in `H,T,P,F` order. -/
theorem chiralityImbalance_zero_values :
    (chiralityImbalance 0 H,
      chiralityImbalance 0 T,
      chiralityImbalance 0 P,
      chiralityImbalance 0 F) =
      (2, 1, 2, 2) := by
  decide

/-- Every published metatile retains a strict majority handedness forever. -/
theorem chiralityImbalance_pos :
    ∀ (level : ℕ) (parent : MetaTile),
      0 < chiralityImbalance level parent := by
  intro level
  induction level with
  | zero =>
      intro parent
      cases parent <;> decide
  | succ level ih =>
      intro parent
      have hH := ih H
      have hT := ih T
      have hP := ih P
      have hF := ih F
      cases parent <;>
        simp [chiralityImbalance, substitutionWord] <;>
        omega

/--
The signed count is exactly total Hats minus twice the reflected count.
-/
theorem chiralityImbalance_eq_count_difference :
    ∀ (level : ℕ) (parent : MetaTile),
      chiralityImbalance level parent =
        (hatCount level parent : ℤ) -
          2 * (reflectedCount level parent : ℤ) := by
  intro level
  induction level with
  | zero =>
      intro parent
      rfl
  | succ level ih =>
      intro parent
      have hH := ih H
      have hT := ih T
      have hP := ih P
      have hF := ih F
      cases parent <;>
        simp [chiralityImbalance, reflectedCount, hatCount,
          substituteCount, substitutionWord, hH, hT, hP, hF] <;>
        ring

/-- Reflected leaves are strictly fewer than unreflected leaves. -/
theorem twice_reflectedCount_lt_hatCount
    (level : ℕ)
    (parent : MetaTile) :
    2 * reflectedCount level parent < hatCount level parent := by
  have hpositive := chiralityImbalance_pos level parent
  rw [chiralityImbalance_eq_count_difference] at hpositive
  have hinteger :
      (2 * reflectedCount level parent : ℤ) <
        (hatCount level parent : ℤ) := by
    omega
  exact_mod_cast hinteger

/-- The globally reflected hierarchy has the opposite signed sector. -/
def reflectedImbalance (level : ℕ) (parent : MetaTile) : ℤ :=
  -chiralityImbalance level parent

theorem reflectedImbalance_neg
    (level : ℕ)
    (parent : MetaTile) :
    reflectedImbalance level parent < 0 := by
  simp [reflectedImbalance, chiralityImbalance_pos]

/-- Convert a choice of global mirror orientation to the typed sector. -/
def hierarchySector (mirrored : Bool) : Hat.Chirality :=
  if mirrored then .left else .right

@[simp]
theorem hierarchySector_false :
    hierarchySector false = .right :=
  rfl

@[simp]
theorem hierarchySector_true :
    hierarchySector true = .left :=
  rfl

theorem hierarchySector_surjective :
    Function.Surjective hierarchySector := by
  intro sector
  cases sector with
  | left => exact ⟨true, rfl⟩
  | right => exact ⟨false, rfl⟩

end HatHull
end EEPRH
