import EEPRH.HatHull.CAPPointedPatchTower

/-!
# The polygonal CAP support boundary

The authenticated CAP source contains enough exact data to construct the
finite *boundary walks* of all recursively placed polygonal metatiles.  It
does **not** define a stone inflation on those polygonal supports.  In fact,
Baake--Gähler--Sadun explicitly distinguish:

* the polygonal CAP tiling, whose substitution is geometric but not stone;
* an MLD tiling by fractiles, for which exact stone inflation does hold.

This file makes that boundary precise in the executable source core.

First, the shoelace ledger is computed directly from the authenticated
`A/B/X/F/L` edge paths.  It recovers the four polygonal CAP areas printed in
the paper.  Those areas are not a left Perron--Frobenius vector for area
inflation `η²`.  Consequently an inflated polygonal parent cannot equal an
interior-disjoint union of the declared polygonal children.

Second, every pointed occurrence in `CAPPointedPatchTower` is given its
complete exact polygonal boundary walk.  This is an honest finite
polygon-boundary tower.  Passing from these walks to closed planar regions
and proving their pairwise interior-disjointness requires an ordered real
embedding plus a simple-polygon/triangulation certificate.  Passing further
to exact stone inflation requires the source's fractalized boundary IFS.
The source archive contains the relevant ordered edge-inflation picture
(`edges0.pdf`) and fractile picture (`frac0.pdf`), but the current Lean
source contains only their abelianized AP matrices, not an authenticated
ordered directed-edge substitution with contraction maps.  Neither missing
certificate is manufactured here.
-/

namespace EEPRH
namespace HatHull
namespace CAPPolygonalSupportBoundary

open MetaTile
open CAPReturnFourierModule
open CAPControlPointSource
open CAPDisplacementDerivation
open CAPSourceDisplacementTable
open CAPPointedPatchTower

noncomputable section

/-! ## Exact shoelace ledger for the four CAP polygons -/

/-- Oriented cross product in the exact CAP physical plane. -/
def capCross
    (left right : CAPPhysicalPoint) :
    CAPRoot3Scalar :=
  left.x * right.y - left.y * right.x

/-- Physical vector of one authenticated directed CAP boundary edge. -/
def capBoundaryStepPoint
    (step : CAPFigureBoundaryStep) :
    CAPPhysicalPoint :=
  CAPSourceDisplacementTable.quarterTurnCAPPoint
    (capCoefficientPoint
      (capFigureBoundaryStepCoefficient step))

/--
Twice the oriented area swept by a boundary walk, starting at `current`.

For a closed walk beginning at zero this is exactly the shoelace sum.
-/
def capBoundaryDoubleAreaFrom :
    CAPPhysicalPoint →
      List CAPFigureBoundaryStep →
        CAPRoot3Scalar
  | _, [] => 0
  | current, step :: rest =>
      let next := current + capBoundaryStepPoint step
      capCross current next +
        capBoundaryDoubleAreaFrom next rest

/-- Twice the oriented area of one reference CAP polygon. -/
def capPolygonDoubleArea
    (tile : MetaTile) :
    CAPRoot3Scalar :=
  capBoundaryDoubleAreaFrom 0
    (capFigureBoundarySteps tile)

/--
The area coordinate after removing the common factor `√3/2` from twice
the polygon area.  In paper order `(T,H,P,F)` these are

`(9+9φ, 15+27φ, 14+22φ, 15+23φ)`.
-/
def capPolygonAreaCoordinate :
    MetaTile → Hat.Coeff ℤ
  | H => Hat.mk (-12) 27
  | T => Hat.mk 0 9
  | P => Hat.mk (-8) 22
  | F => Hat.mk (-8) 23

/-- Reinsert the common `√3/2` factor in the exact physical field. -/
def capAreaCoordinatePhysical
    (coordinate : Hat.Coeff ℤ) :
    CAPRoot3Scalar :=
  root3Half * root3Sqrt3 *
    integralHatToRoot3 coordinate

/--
The exact boundary walks recover the four published polygonal CAP areas.

This is a finite symbolic calculation in `Q(√3,φ)`, not a floating-point
polygon-area measurement.
-/
theorem capPolygonDoubleArea_eq_source
    (tile : MetaTile) :
    capPolygonDoubleArea tile =
      capAreaCoordinatePhysical
        (capPolygonAreaCoordinate tile) := by
  cases tile <;> native_decide

/-! ## Exact obstruction to polygonal stone inflation -/

/-- Sum of the polygon-area coordinates of all declared children. -/
def capChildPolygonAreaCoordinate
    (parent : MetaTile) :
    Hat.Coeff ℤ :=
  ((substitutionWord parent).map
    capPolygonAreaCoordinate).sum

/-- Area coordinate of an `η`-inflated polygonal parent. -/
def capInflatedParentAreaCoordinate
    (parent : MetaTile) :
    Hat.Coeff ℤ :=
  (Hat.eta : Hat.Coeff ℤ) ^ 2 *
    capPolygonAreaCoordinate parent

/--
No one of the four polygonal CAP parents has the stone-inflation area
identity.

Thus the union of its declared polygonal children cannot simultaneously
have pairwise disjoint interiors and equal the uniformly `η`-inflated
polygonal parent.
-/
theorem capPolygonalStoneArea_ne
    (parent : MetaTile) :
    capChildPolygonAreaCoordinate parent ≠
      capInflatedParentAreaCoordinate parent := by
  cases parent <;> native_decide

/-- The exact four-component area mismatch. -/
theorem capPolygonalStoneAreaMismatch :
    (capChildPolygonAreaCoordinate H -
        capInflatedParentAreaCoordinate H,
      capChildPolygonAreaCoordinate T -
        capInflatedParentAreaCoordinate T,
      capChildPolygonAreaCoordinate P -
        capInflatedParentAreaCoordinate P,
      capChildPolygonAreaCoordinate F -
        capInflatedParentAreaCoordinate F) =
      (Hat.mk (-15) 45,
        Hat.mk 15 (-45),
        Hat.mk 10 (-30),
        Hat.mk 5 (-15)) := by
  native_decide

/-! ## Exact polygonal boundary on every pointed occurrence -/

/-- All nonterminal vertices of one authenticated closed boundary walk. -/
def referenceCAPBoundary
    (tile : MetaTile) :
    List CAPPhysicalPoint :=
  List.ofFn
    (fun index :
        Fin (capFigureBoundarySteps tile).length =>
      CAPSourceDisplacementTable.quarterTurnCAPPoint
        (capCoefficientPoint
          (capFigureBoundaryVertex tile
            index.castSucc)))

/--
Marked corner of a pointed tile.

The pointed-tower coordinate is the tile control point.  Subtracting the
rotated reference control offset recovers the marked boundary origin.
-/
def CAPPointedTile.markedCorner
    (tile : CAPPointedTile) :
    CAPPhysicalPoint :=
  CAPSourceDisplacementTable.quarterTurnCAPPoint
      (capCoefficientPoint tile.controlPoint) -
    rotatePhysicalBy tile.orientation.1
      (referenceControlPoint tile.kind)

/-- Apply the pointed tile's exact rigid placement to a reference point. -/
def CAPPointedTile.placeReferencePoint
    (tile : CAPPointedTile)
    (point : CAPPhysicalPoint) :
    CAPPhysicalPoint :=
  CAPPointedTile.markedCorner tile +
    rotatePhysicalBy tile.orientation.1 point

/-- Complete exact polygonal boundary of one pointed occurrence. -/
def CAPPointedTile.polygonBoundary
    (tile : CAPPointedTile) :
    List CAPPhysicalPoint :=
  (referenceCAPBoundary tile.kind).map
    (CAPPointedTile.placeReferencePoint tile)

/-- The boundary ledger retains exactly the source number of vertices. -/
theorem polygonBoundary_length
    (tile : CAPPointedTile) :
    (CAPPointedTile.polygonBoundary tile).length =
      (capFigureBoundarySteps tile.kind).length := by
  simp [CAPPointedTile.polygonBoundary,
    referenceCAPBoundary]

/-- Polygon boundary carried by one dependent descendant occurrence. -/
def descendantPolygonBoundary
    (root : CAPPointedTile)
    (depth : ℕ)
    (path : CAPChildPath root.kind depth) :
    List CAPPhysicalPoint :=
  CAPPointedTile.polygonBoundary
    (descendantTile root depth path)

/--
Occurrence refinement carries the exact polygon belonging to the pointed
child produced by the source table.
-/
theorem descendantPolygonBoundary_appendTerminalChild
    (root : CAPPointedTile)
    (depth : ℕ)
    (path : CAPChildPath root.kind depth)
    (slot : ChildSlot (terminalChildType path)) :
    descendantPolygonBoundary root (depth + 1)
        (appendTerminalChild path slot) =
      CAPPointedTile.polygonBoundary
        ((descendantTile root depth path).refine
        (by
          rw [descendantTile_kind root depth path]
          exact slot)) := by
  rw [descendantPolygonBoundary,
    descendantTile_appendTerminalChild]

/-! ## Precise remaining finite certificate -/

/--
The finite exact certificate needed to promote the boundary tower to a
polygon-supported patch tower.

`Region` must be an actual closed planar support after choosing the positive
real embeddings of `√3` and `φ`.  The first field connects that region to the
authenticated boundary walk; the second supplies the nonoverlap theorem
which boundary coordinates alone do not state.  A concrete implementation
can discharge these fields with four exact simple-polygon triangulations and
the finite nonadjacent-pair separation ledger for the twenty-two source
occurrences.
-/
structure CAPPolygonRegionCertificate where
  Region : CAPPointedTile → Set CAPPhysicalPoint
  Interior : Set CAPPhysicalPoint → Set CAPPhysicalPoint
  boundaryTrace :
    Set CAPPhysicalPoint → List CAPPhysicalPoint
  boundary_eq :
    ∀ tile,
      boundaryTrace (Region tile) =
        CAPPointedTile.polygonBoundary tile
  childInteriorsDisjoint :
    ∀ (parent : CAPPointedTile)
      (left right : ChildSlot parent.kind),
      left ≠ right →
        Disjoint
          (Interior (Region (parent.refine left)))
          (Interior (Region (parent.refine right)))

/--
The distinct geometric object needed for an exact stone inflation theorem.

Its supports are the source's fractiles, not the polygonal CAP metatiles.
The one-step equality is deliberately a field of this separate interface:
`capPolygonalStoneArea_ne` proves it cannot be instantiated by the polygonal
areas above.
-/
structure CAPFractileStoneInflation where
  fractileSupport : MetaTile → Set CAPPhysicalPoint
  inflateSupport : Set CAPPhysicalPoint → Set CAPPhysicalPoint
  placeChildSupport :
    (parent : MetaTile) →
      ChildSlot parent →
        Set CAPPhysicalPoint
  stone :
    ∀ parent,
      inflateSupport (fractileSupport parent) =
        ⋃ slot, placeChildSupport parent slot
  interiorsDisjoint :
    ∀ parent
      (left right : ChildSlot parent),
      left ≠ right →
        Disjoint
          (placeChildSupport parent left)
          (placeChildSupport parent right)

end

end CAPPolygonalSupportBoundary
end HatHull
end EEPRH
