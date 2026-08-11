import EEPRH.HatChirality
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.List.Count
import Mathlib.Tactic

/-!
# Exact finite source data for the Hat hierarchy

This file is the first concrete layer below the abstract EEP interfaces.  It
contains no hull, recovery, or arithmetic assumptions.

The thirteen boundary vertices are the integral hexagonal-lattice
coordinates used by the official Smith--Myers--Kaplan--Goodman-Strauss Hat
visualizer.  The `H/T/P/F` substitution words are the child inventories
obtained from the published `constructPatch`/`constructMetatiles`
construction:

* `H ↦ H H H T P F P F P F`;
* `T ↦ H`;
* `P ↦ F H P H F`; and
* `F ↦ F H P H F F`.

The order is part of the source data: it names the child slot in a parent
supertile.  Later geometry files attach exact affine placements to these
slots.  Keeping the inventory and placement layers separate makes it
impossible to silently replace the published hierarchy by an unrelated
four-letter substitution.
-/

namespace EEPRH
namespace HatHull

/-- The single undecorated Hat prototile. -/
inductive Prototile where
  | hat
  deriving DecidableEq, Repr

instance : Fintype Prototile where
  elems := {.hat}
  complete x := by
    cases x
    simp

instance : Subsingleton Prototile := by
  constructor
  intro a b
  cases a
  cases b
  rfl

/-- Integral coordinates in the triangular/hexagonal lattice basis. -/
abbrev HexPoint := ℤ × ℤ

/--
The exact thirteen-vertex Hat boundary in the official hexagonal coordinate
frame.  Euclidean realization sends `(x,y)` to
`((2*x+y)/2, sqrt(3)*y/2)`.
-/
def hatHexVertex : Fin 13 → HexPoint :=
  ![(0, 0), (-1, -1), (0, -2), (2, -2), (2, -1), (4, -2),
    (5, -1), (4, 0), (3, 0), (2, 2), (0, 3), (0, 2), (-1, 2)]

/-- The official Hat boundary really has thirteen distinct vertices. -/
theorem hatHexVertex_injective :
    Function.Injective hatHexVertex := by
  decide

/-- The four metatiles used by the unique Hat hierarchy. -/
inductive MetaTile where
  | H
  | T
  | P
  | F
  deriving DecidableEq, Repr

instance : Fintype MetaTile where
  elems := {.H, .T, .P, .F}
  complete x := by
    cases x <;> simp

open MetaTile

/-- Ordered child inventory of one published substitution step. -/
def substitutionWord : MetaTile → List MetaTile
  | H => [H, H, H, T, P, F, P, F, P, F]
  | T => [H]
  | P => [F, H, P, H, F]
  | F => [F, H, P, H, F, F]

/-- Every metatile has at least one child. -/
theorem substitutionWord_ne_nil (parent : MetaTile) :
    substitutionWord parent ≠ [] := by
  cases parent <;> decide

/-- A typed child slot in a declared parent metatile. -/
abbrev ChildSlot (parent : MetaTile) :=
  Fin (substitutionWord parent).length

/-- The metatile type occupying a typed child slot. -/
def childType (parent : MetaTile) (slot : ChildSlot parent) : MetaTile :=
  (substitutionWord parent).get slot

/-- Number of children of `child` in one substituted `parent`. -/
def incidence (parent child : MetaTile) : ℕ :=
  (substitutionWord parent).count child

/-- The exact substitution rows in `H,T,P,F` order. -/
theorem incidence_H :
    (incidence H H, incidence H T, incidence H P, incidence H F) =
      (3, 1, 3, 3) := by
  decide

theorem incidence_T :
    (incidence T H, incidence T T, incidence T P, incidence T F) =
      (1, 0, 0, 0) := by
  decide

theorem incidence_P :
    (incidence P H, incidence P T, incidence P P, incidence P F) =
      (2, 0, 1, 2) := by
  decide

theorem incidence_F :
    (incidence F H, incidence F T, incidence F P, incidence F F) =
      (2, 0, 1, 3) := by
  decide

/--
Number of physical Hat leaves in the four level-zero metatiles.  The `H`
metatile contains three hats of one handedness and one reflected hat.
-/
def baseHatCount : MetaTile → ℕ
  | H => 4
  | T => 1
  | P => 2
  | F => 2

/-- Number of reflected physical Hat leaves at level zero. -/
def baseReflectedCount : MetaTile → ℕ
  | H => 1
  | T => 0
  | P => 0
  | F => 0

/-- The source-visible handedness of a physical Hat leaf. -/
def leafChirality (reflected : Bool) : Hat.Chirality :=
  if reflected then .left else .right

/--
Apply the substitution incidence operator to a metatile-valued count.
-/
def substituteCount (count : MetaTile → ℕ) (parent : MetaTile) : ℕ :=
  (substitutionWord parent).map count |>.sum

/-- Physical Hat counts after `level` hierarchy expansions. -/
def hatCount : ℕ → MetaTile → ℕ
  | 0 => baseHatCount
  | level + 1 => substituteCount (hatCount level)

@[simp]
theorem hatCount_zero (parent : MetaTile) :
    hatCount 0 parent = baseHatCount parent :=
  rfl

@[simp]
theorem hatCount_succ (level : ℕ) (parent : MetaTile) :
    hatCount (level + 1) parent =
      substituteCount (hatCount level) parent :=
  rfl

/-- The first expanded Hat supertile contains 25 physical Hats. -/
theorem hatCount_one_H :
    hatCount 1 H = 25 := by
  decide

/-- Every hierarchy supertile contains at least one physical Hat. -/
theorem hatCount_pos :
    ∀ (level : ℕ) (parent : MetaTile), 0 < hatCount level parent := by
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
        simp [hatCount, substituteCount, substitutionWord] <;>
        omega

end HatHull
end EEPRH
