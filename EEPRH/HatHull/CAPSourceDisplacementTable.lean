import EEPRH.HatHull.CAPDisplacementDerivation

/-!
# The source-extracted CAP displacement substitution

Baake--Gähler--Sadun define the colored control-point displacement matrix
`D = (Dᵢⱼ)` but do not print its twenty-two reference-orientation
occurrences as a table.  Here an occurrence displacement is

`child control point - η * parent control point`

in the reference orientation of the parent, where `η = φ²` is the CAP
inflation.  The occurrences are nevertheless finite source data:

* `infp0.pdf` gives the exact CAP-shaped substitution patches;
* `tiles.pdf` fixes the black marked corners and the four control offsets;
* `tiles2.pdf` fixes the reference orientations; and
* the paper gives the exact edge vectors
  `(A,B,X,F,L)=(3φ,3φ,1,φ+ξ,2φ)`.

The table below is the exact transcription obtained by following the
vector-figure incidences and then expressing every control-point
displacement in the basis

`Q(a,b;c,d) = (√3/2)(a+bφ) + (i/2)(c+dφ)`.

The vector figure is used only to identify the finite incidence,
orientation, and marked-corner data.  The orientation phase is independently
authenticated by the printed `σ₂` substitution matrix: the gray `H` outline
alone has threefold symmetry and cannot distinguish phases `o`, `o+2`, and
`o+4`.  All values stored here are exact elements of `Q(√3,φ)`.

The integral `ℤ[ξ,φ]` table is the primary executable hierarchy data.  The
separate `Q(a,b;c,d)` rendering and the finite placement interpreter are
auditable finite certificates; the hierarchy recurrence itself reduces
definitionally through the integral table and does not depend on native
evaluation of nested quadratic-field equalities.
-/

namespace EEPRH
namespace HatHull
namespace CAPSourceDisplacementTable

open MetaTile
open CAPReturnFourierModule
open CAPControlPointSource
open CAPDisplacementDerivation

noncomputable section

/-! ## Exact `Q(a,b;c,d)` coordinates -/

/--
The exact physical point

`Q(a,b;c,d) = (√3/2)(a+bφ) + (i/2)(c+dφ)`.
-/
def capQPoint
    (a b c d : ℤ) : CAPPhysicalPoint :=
  ⟨root3Half * root3Sqrt3 *
      ((a : CAPRoot3Scalar) +
        (b : CAPRoot3Scalar) * root3Phi),
    root3Half *
      ((c : CAPRoot3Scalar) +
        (d : CAPRoot3Scalar) * root3Phi)⟩

@[simp] theorem capQPoint_zero :
    capQPoint 0 0 0 0 = 0 := by
  apply CAPPhysicalPoint.ext <;>
    simp [capQPoint]

theorem capQPoint_add
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ) :
    capQPoint (a₁ + a₂) (b₁ + b₂)
        (c₁ + c₂) (d₁ + d₂) =
      capQPoint a₁ b₁ c₁ d₁ +
        capQPoint a₂ b₂ c₂ d₂ := by
  apply CAPPhysicalPoint.ext <;>
    simp [capQPoint] <;>
    ring

/--
Integral CAP coefficient whose common physical quarter-turn is
`Q(a,b;c,d)`.  The source tuples used below satisfy the two required parity
conditions, so the integer halves are exact.
-/
def capQCoefficient
    (a b c d : ℤ) : CAPCoeff :=
  capMk
    ((a + c - b - d) / 2)
    ((b + d) / 2)
    (b - a)
    (-b)

/-- The common physical quarter-turn suppressed by CAP coefficients. -/
def quarterTurnCAPPoint
    (point : CAPPhysicalPoint) : CAPPhysicalPoint :=
  ⟨-point.y, point.x⟩

theorem quarterTurnCAPPoint_add
    (left right : CAPPhysicalPoint) :
    quarterTurnCAPPoint (left + right) =
      quarterTurnCAPPoint left +
        quarterTurnCAPPoint right := by
  apply CAPPhysicalPoint.ext <;>
    simp [quarterTurnCAPPoint] <;>
    ring

/-! ## Twenty-two reference-orientation occurrences -/

/--
The relative sixfold orientation of each child occurrence.

Duplicate children of the same type and orientation have no canonical order
in the displacement sets `Dᵢⱼ`; the order here is chosen to agree with the
repository's authenticated `substitutionWord`.

The phase is authenticated from the colored-edge order and the printed
`σ₂` substitution matrix.  The uncolored `H` face alone has threefold
rotational symmetry and cannot distinguish orientations `o`, `o+2`, and
`o+4`.
-/
def sourceChildOrientation :
    (parent : MetaTile) →
      ChildSlot parent → Fin 6
  | H, slot =>
      ![0, 0, 4, 5, 0, 0, 2, 2, 1, 4] slot
  | T, slot => ![0] slot
  | P, slot => ![5, 5, 1, 0, 2] slot
  | F, slot => ![5, 5, 1, 0, 0, 2] slot

/--
Human-readable `Q(a,b;c,d)` transcription of the parent-relative child
control-point displacement for every source occurrence.

The integral `ℤ[ξ,φ]` table below is the primary executable data.  Keeping
this display table separate lets the hierarchy arithmetic reduce through
the integral coordinates without depending on native evaluation of nested
quadratic fields.
-/
def sourceChildQDisplacement :
    (parent : MetaTile) →
      ChildSlot parent → CAPPhysicalPoint
  | H, slot =>
      ![capQPoint 1 3 (-3) (-3),
        capQPoint 0 0 0 0,
        capQPoint 1 1 (-3) (-9),
        capQPoint 1 (-1) (-3) (-3),
        capQPoint 0 (-1) (-6) (-9),
        capQPoint 2 2 (-6) (-6),
        capQPoint 3 4 (-3) (-6),
        capQPoint 2 1 0 (-3),
        capQPoint (-1) (-4) (-3) (-6),
        capQPoint (-1) 0 (-3) (-6)] slot
  | T, slot =>
      ![capQPoint 1 4 3 6] slot
  | P, slot =>
      ![capQPoint 1 3 (-3) (-3),
        capQPoint 2 5 0 (-3),
        capQPoint 3 4 (-3) (-6),
        capQPoint 4 8 0 0,
        capQPoint 6 9 0 (-3)] slot
  | F, slot =>
      ![capQPoint 1 3 (-3) (-3),
        capQPoint 2 5 0 (-3),
        capQPoint 3 4 (-3) (-6),
        capQPoint 4 8 0 0,
        capQPoint 5 7 (-3) (-3),
        capQPoint 6 9 0 (-3)] slot

/--
The same twenty-two source displacements as integral elements of
`ℤ[ξ,φ]`.  These are the hierarchy digits used by the algebraic and
Minkowski realizations.
-/
def sourceChildDisplacementCoefficient :
    (parent : MetaTile) →
      ChildSlot parent → CAPCoeff
  | H, slot =>
      ![capQCoefficient 1 3 (-3) (-3),
        capQCoefficient 0 0 0 0,
        capQCoefficient 1 1 (-3) (-9),
        capQCoefficient 1 (-1) (-3) (-3),
        capQCoefficient 0 (-1) (-6) (-9),
        capQCoefficient 2 2 (-6) (-6),
        capQCoefficient 3 4 (-3) (-6),
        capQCoefficient 2 1 0 (-3),
        capQCoefficient (-1) (-4) (-3) (-6),
        capQCoefficient (-1) 0 (-3) (-6)] slot
  | T, slot =>
      ![capQCoefficient 1 4 3 6] slot
  | P, slot =>
      ![capQCoefficient 1 3 (-3) (-3),
        capQCoefficient 2 5 0 (-3),
        capQCoefficient 3 4 (-3) (-6),
        capQCoefficient 4 8 0 0,
        capQCoefficient 6 9 0 (-3)] slot
  | F, slot =>
      ![capQCoefficient 1 3 (-3) (-3),
        capQCoefficient 2 5 0 (-3),
        capQCoefficient 3 4 (-3) (-6),
        capQCoefficient 4 8 0 0,
        capQCoefficient 5 7 (-3) (-3),
        capQCoefficient 6 9 0 (-3)] slot

/--
Executable physical displacement obtained directly from the exact integral
hierarchy digit.  The common quarter-turn is the source convention suppressed
by the CAP coefficient representation.
-/
def sourceChildDisplacement
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    CAPPhysicalPoint :=
  quarterTurnCAPPoint
    (capCoefficientPoint
      (sourceChildDisplacementCoefficient parent slot))

/--
Every integral hierarchy digit realizes the source physical displacement
after the single common quarter-turn.
-/
theorem sourceChildDisplacementCoefficient_realizes
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    quarterTurnCAPPoint
        (capCoefficientPoint
          (sourceChildDisplacementCoefficient parent slot)) =
      sourceChildDisplacement parent slot := by
  rfl

/--
The executable integral table agrees entry-for-entry with the displayed
`Q(a,b;c,d)` transcription.

This finite rendering check is intentionally isolated: none of the hierarchy
recurrences below depends on its native evaluator certificate.
-/
theorem sourceChildDisplacement_eq_q
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    sourceChildDisplacement parent slot =
      sourceChildQDisplacement parent slot := by
  cases parent <;> fin_cases slot <;> native_decide

/-- One typed occurrence in the source CAP substitution. -/
abbrev CAPSourceOccurrence :=
  Σ parent : MetaTile, ChildSlot parent

theorem card_capSourceOccurrence :
    Fintype.card CAPSourceOccurrence = 22 := by
  decide

/-- The source table has one exact entry for every typed child occurrence. -/
def allSourceDisplacements : List CAPPhysicalPoint :=
  (Fintype.elems : Finset CAPSourceOccurrence).toList.map
    (fun occurrence =>
      sourceChildDisplacement
        occurrence.1 occurrence.2)

theorem allSourceDisplacements_length :
    allSourceDisplacements.length = 22 := by
  rw [allSourceDisplacements, List.length_map,
    Finset.length_toList]
  exact card_capSourceOccurrence

/-! ## Rotating the reference table to all twenty-four colors -/

/-- Addition of sixfold orientations. -/
def addOrientation
    (left right : Fin 6) : Fin 6 :=
  ⟨(left.1 + right.1) % 6,
    Nat.mod_lt _ (by decide)⟩

/-- The oriented child color produced in one oriented parent occurrence. -/
def orientedChildClass
    (parentClass : CAPOrientedMetaTile)
    (slot : ChildSlot parentClass.1) :
    CAPOrientedMetaTile :=
  (childType parentClass.1 slot,
    addOrientation parentClass.2
      (sourceChildOrientation parentClass.1 slot))

/-- Repeated exact sixty-degree rotation. -/
def rotatePhysicalBy : ℕ → CAPPhysicalPoint → CAPPhysicalPoint
  | 0, point => point
  | n + 1, point =>
      capRotate60 (rotatePhysicalBy n point)

@[simp] theorem rotatePhysicalBy_zero
    (point : CAPPhysicalPoint) :
    rotatePhysicalBy 0 point = point :=
  rfl

theorem rotatePhysicalBy_succ
    (orientation : ℕ)
    (point : CAPPhysicalPoint) :
    rotatePhysicalBy (orientation + 1) point =
      capRotate60
        (rotatePhysicalBy orientation point) := by
  rfl

/-- Source displacement in an arbitrary oriented parent color. -/
def orientedChildDisplacement
    (parentClass : CAPOrientedMetaTile)
    (slot : ChildSlot parentClass.1) :
    CAPPhysicalPoint :=
  rotatePhysicalBy parentClass.2.1
    (sourceChildDisplacement parentClass.1 slot)

/--
The exact finite displacement set `Dᵢⱼ` for two oriented CAP colors.
-/
def sourceDisplacementSet
    (parentClass childClass : CAPOrientedMetaTile) :
    Finset CAPPhysicalPoint :=
  ((Finset.univ :
      Finset (ChildSlot parentClass.1)).filter
    (fun slot =>
      orientedChildClass parentClass slot =
        childClass)).image
    (orientedChildDisplacement parentClass)

/-- Membership in `Dᵢⱼ` is exactly membership of a typed child occurrence. -/
theorem mem_sourceDisplacementSet_iff
    (parentClass childClass : CAPOrientedMetaTile)
    (point : CAPPhysicalPoint) :
    point ∈
        sourceDisplacementSet parentClass childClass ↔
      ∃ slot : ChildSlot parentClass.1,
        orientedChildClass parentClass slot =
            childClass ∧
          orientedChildDisplacement parentClass slot =
            point := by
  simp [sourceDisplacementSet]

/-- Reference-orientation displacement is the literal source table. -/
@[simp] theorem orientedChildDisplacement_orientation_zero
    (parent : MetaTile)
    (slot : ChildSlot parent) :
    orientedChildDisplacement (parent, 0) slot =
      sourceChildDisplacement parent slot := by
  rfl

/-- Advancing the parent orientation rotates every displacement by `60°`. -/
theorem orientedChildDisplacement_succ
    (parent : MetaTile)
    (orientation : Fin 5)
    (slot : ChildSlot parent) :
    orientedChildDisplacement
        (parent, ⟨orientation.1 + 1, by omega⟩) slot =
      capRotate60
        (orientedChildDisplacement
          (parent, ⟨orientation.1, by omega⟩) slot) := by
  simp [orientedChildDisplacement,
    rotatePhysicalBy_succ]

/-! ## Exact source checks -/

/-- The `T` substitution has the single source occurrence `H⁰`. -/
theorem source_T_child :
    orientedChildClass (T, 0)
        (firstChildSlot T) = (H, 0) := by
  decide

/--
The fixed `H⁰` child at the source origin has zero displacement.

The two `H⁰` occurrences are ordered to agree with the official placement
recipe, so the fixed occurrence is slot one rather than slot zero.
-/
theorem source_H_fixed_child :
    sourceChildDisplacement H
        (⟨1, by decide⟩ : ChildSlot H) = 0 := by
  rw [sourceChildDisplacement_eq_q]
  exact capQPoint_zero

/-- The extracted orientation inventories reproduce the printed `σ₂` rows. -/
theorem source_orientation_inventory :
    (List.ofFn (sourceChildOrientation H),
      List.ofFn (sourceChildOrientation T),
      List.ofFn (sourceChildOrientation P),
      List.ofFn (sourceChildOrientation F)) =
      ([0, 0, 4, 5, 0, 0, 2, 2, 1, 4],
        [0],
        [5, 5, 1, 0, 2],
        [5, 5, 1, 0, 0, 2]) := by
  decide

end

end CAPSourceDisplacementTable
end HatHull
end EEPRH
