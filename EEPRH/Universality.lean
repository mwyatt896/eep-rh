import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Formal meaning of uniqueness by universality

Once Euler-compatible tiling extensions and their finite-radius,
structure-preserving morphisms form a category, saying that EEP is the
universal factor can be expressed by terminality.  This file records the
standard consequence: two universal factors are canonically isomorphic.

It does not prove that the concrete Einstein extension plane is terminal.
-/

namespace EEPRH

open CategoryTheory
open CategoryTheory.Limits

/--
Two universal Euler factors in the same declared category are isomorphic.
-/
def universalEulerFactorsUnique
    {C : Type*}
    [Category C]
    {E E' : C}
    (hE : IsTerminal E)
    (hE' : IsTerminal E') :
    E ≅ E' :=
  hE.uniqueUpToIso hE'

end EEPRH
