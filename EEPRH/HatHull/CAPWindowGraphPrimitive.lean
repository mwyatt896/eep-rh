import EEPRH.HatHull.CAPWindowPrimitivity

/-!
# A common exact path length for the oriented CAP window graph

This file packages the constructive source-table calculation from
`CAPWindowPrimitivity` as the usual graph-theoretic primitivity statement.

The graph has the twenty-four oriented CAP window classes as vertices and one
directed edge for every authenticated parent-child occurrence in the published
source table.  The canonical route between two vertices has length at most
`12`.  Source slot one of `H` is an orientation-preserving `H` child, so it
gives a genuine self-loop at every oriented `H` class.  Repeating this actual
source-table edge pads every canonical route to the same exact length `12`.

Only the finite directed occurrence graph is discussed here.  No dynamical,
measure-theoretic, window-interior, or cryptographic conclusion is included.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowGraphPrimitive

open MetaTile
open CAPSourceDisplacementTable
open CAPInternalWindowIFS
open CAPWindowPrimitivity

noncomputable section

/--
Exact-length reachability in the directed oriented CAP occurrence graph.

The witness is a typed path made entirely from occurrences in the source
table; therefore composability is enforced by its indices.
-/
def ReachableInExactly
    (steps : ℕ)
    (source target : CAPWindowClass) : Prop :=
  ∃ path : CAPWindowPath source target,
    path.length = steps

/--
Graph-theoretic primitivity at a specified exponent: every ordered pair of
vertices is connected by a directed path of that exact common length.
-/
def PrimitiveAt (steps : ℕ) : Prop :=
  ∀ source target : CAPWindowClass,
    ReachableInExactly steps source target

/--
The padding edge is an authenticated parent-child occurrence: slot one of
`H(o)` has source and target both equal to `H(o)`.
-/
theorem authenticated_orientedH_selfLoop
    (orientation : Fin 6) :
    edgeSource (edgeHLoop orientation) =
        (H, orientation) ∧
      edgeTarget (edgeHLoop orientation) =
        (H, orientation) :=
  ⟨edgeSource_edgeHLoop orientation,
    edgeTarget_edgeHLoop orientation⟩

/--
Repeating the authenticated `H(o) → H(o)` occurrence gives a typed path of
every requested length.
-/
theorem reachable_orientedH_in_exactly
    (steps : ℕ)
    (orientation : Fin 6) :
    ReachableInExactly steps
      (H, orientation) (H, orientation) :=
  ⟨hLoopPath steps orientation,
    hLoopPath_length steps orientation⟩

/--
Every ordered pair of the twenty-four oriented window classes is connected by
a source-table path of exact length twelve.
-/
theorem every_pair_reachable_in_exactly_twelve :
    PrimitiveAt 12 := by
  intro source target
  exact
    capWindowGraph_primitiveAt_twelve
      source target

/--
The directed oriented CAP occurrence graph is primitive, with the explicit
common exponent `12`.
-/
theorem capWindowGraph_isPrimitive :
    ∃ exponent : ℕ, PrimitiveAt exponent :=
  ⟨12, every_pair_reachable_in_exactly_twelve⟩

/--
Expanded witness form of the primitive-at-twelve certificate, convenient for
downstream modules that do not unfold `PrimitiveAt`.
-/
theorem exists_twelve_edge_path
    (source target : CAPWindowClass) :
    ∃ path : CAPWindowPath source target,
      path.length = 12 :=
  every_pair_reachable_in_exactly_twelve
    source target

end
end CAPWindowGraphPrimitive
end HatHull
end EEPRH
