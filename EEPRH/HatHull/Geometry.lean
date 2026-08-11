import EEPRH.HatHull.SourceData
import Mathlib.Tactic

/-!
# Exact elementary geometry of the Hat prototile

The Hat source uses triangular-lattice coordinates.  Before any substitution
or topology is invoked, this file verifies the elementary finite facts that
the source polygon has thirteen nonzero sides and nonzero oriented area.
These are exact integer theorems; no floating-point embedding or tolerance is
involved.
-/

namespace EEPRH
namespace HatHull

/-- Cyclic successor of a Hat boundary vertex. -/
def nextHatVertex (index : Fin 13) : Fin 13 :=
  index + 1

/-- Oriented axial-lattice determinant. -/
def hexDet (left right : HexPoint) : ℤ :=
  left.1 * right.2 - left.2 * right.1

/-- Twice the Hat area, before the common triangular-lattice scale factor. -/
def hatAxialDoubleArea : ℤ :=
  ∑ index : Fin 13,
    hexDet (hatHexVertex index)
      (hatHexVertex (nextHatVertex index))

/-- Exact shoelace calculation for the official Hat boundary. -/
theorem hatAxialDoubleArea_eq :
    hatAxialDoubleArea = 32 := by
  decide

/-- In particular, the Hat polygon is nondegenerate. -/
theorem hatAxialDoubleArea_ne_zero :
    hatAxialDoubleArea ≠ 0 := by
  rw [hatAxialDoubleArea_eq]
  decide

/-- Every one of the thirteen official boundary sides is nonzero. -/
theorem hat_side_ne_zero :
    ∀ index : Fin 13,
      hatHexVertex index ≠
        hatHexVertex (nextHatVertex index) := by
  decide

/-- The cyclic boundary has exactly thirteen distinct starting vertices. -/
theorem hat_has_thirteen_distinct_boundary_vertices :
    Set.ncard (Set.range hatHexVertex) = 13 := by
  rw [Set.ncard_range_of_injective hatHexVertex_injective]
  simp

end HatHull
end EEPRH
