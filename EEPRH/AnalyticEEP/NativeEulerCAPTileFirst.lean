import EEPRH.HatHull.CAPAPFaceSubstitution

/-!
# Tile-first Euler CAP currents

This file begins the dependency inversion of the analytic EEP layer.  Its
primitive objects are finite currents on the four authenticated CAP/AP face
types, not scalar values serialized into an otherwise generic Hat hierarchy.

The five current channels record the prime, Archimedean, pole, collar, and
outer-boundary contributions.  Their local legality condition is cellular:
the boundary of their total face current vanishes.  Refinement is induced
directly by the published twenty-two-occurrence CAP substitution table.

Nothing in this file imports or assumes an Euler zero, forward admission,
weighted completion, a critical-line statement, or the Riemann hypothesis.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPTileFirst

open scoped BigOperators QuadraticAlgebra

noncomputable section

/-! ## Scalar extension of the authenticated occurrence table -/

/--
The displayed CAP face substitution over an arbitrary commutative
coefficient ring.  Over `ℤ` this is exactly the matrix computed from the
twenty-two typed child occurrences.
-/
def capFaceSubstitutionOver
    (R : Type*) [CommRing R] :
    Matrix AP.Face AP.Face (AP.XiCoeff R) :=
  !![
    0, AP.xi ^ 5, 0, 0;
    1, 2 + AP.xi ^ 4, 1 + AP.xi ^ 5, 1 + AP.xi ^ 5;
    0, 1 + AP.xi + AP.xi ^ 2, AP.xi, AP.xi;
    0, 1 + AP.xi ^ 2 + AP.xi ^ 4,
      AP.xi ^ 5 + AP.xi ^ 2,
      1 + AP.xi ^ 5 + AP.xi ^ 2
  ]

/-- The scalar-extended table specializes to the authenticated table. -/
theorem capFaceSubstitutionOver_int :
    capFaceSubstitutionOver ℤ =
      CAPAPFaceSubstitution.faceSubstitution := by
  rw [CAPAPFaceSubstitution.faceSubstitution_eq_displayed]
  rfl

set_option maxHeartbeats 1000000 in
/-- The cellular chain-map identity survives every scalar extension. -/
theorem boundary2_capFaceSubstitutionOver
    (R : Type*) [CommRing R] :
    (AP.boundary2 (R := R)) * capFaceSubstitutionOver R =
      (AP.substitution1 (R := R)) * (AP.boundary2 (R := R)) := by
  funext edge face
  fin_cases edge <;> fin_cases face <;>
    ext <;>
    simp [capFaceSubstitutionOver, AP.boundary2, AP.substitution1,
      AP.xi, pow_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;>
    ring

/-! ## The scalar-extended closed CAP sector -/

/-- First closed CAP face current over `R`. -/
def closedCycleOneOver
    (R : Type*) [CommRing R] :
    AP.Face → AP.XiCoeff R :=
  ![1, 1, 0, 0]

/-- Second closed CAP face current over `R`. -/
def closedCycleTwoOver
    (R : Type*) [CommRing R] :
    AP.Face → AP.XiCoeff R :=
  ![AP.xi - 1, 0, 1, 0]

@[simp]
theorem boundary_closedCycleOneOver
    (R : Type*) [CommRing R] :
    (AP.boundary2 (R := R)).mulVec (closedCycleOneOver R) = 0 := by
  funext edge
  fin_cases edge <;>
    ext <;>
    simp [closedCycleOneOver, AP.boundary2, AP.xi, pow_succ,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

@[simp]
theorem boundary_closedCycleTwoOver
    (R : Type*) [CommRing R] :
    (AP.boundary2 (R := R)).mulVec (closedCycleTwoOver R) = 0 := by
  funext edge
  fin_cases edge <;>
    ext <;>
    simp [closedCycleTwoOver, AP.boundary2, AP.xi, pow_succ,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

/-- A closed CAP current in the canonical two-current basis. -/
def closedFaceCurrent
    {R : Type*} [CommRing R]
    (first second : AP.XiCoeff R) :
    AP.Face → AP.XiCoeff R :=
  fun face =>
    first * closedCycleOneOver R face +
      second * closedCycleTwoOver R face

@[simp]
theorem boundary_closedFaceCurrent
    {R : Type*} [CommRing R]
    (first second : AP.XiCoeff R) :
    (AP.boundary2 (R := R)).mulVec
        (closedFaceCurrent first second) = 0 := by
  funext edge
  fin_cases edge <;>
    ext <;>
    simp [closedFaceCurrent, closedCycleOneOver, closedCycleTwoOver,
      AP.boundary2, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail,
      AP.xi, pow_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;>
    ring

/-- Coordinate refinement induced by the occurrence-derived face table. -/
def refineClosedCoordinates
    {R : Type*} [CommRing R]
    (coordinates : Fin 2 → AP.XiCoeff R) :
    Fin 2 → AP.XiCoeff R :=
  ![
    (3 - AP.xi) * coordinates 0 + coordinates 1,
    (2 * AP.xi) * coordinates 0 + AP.xi * coordinates 1
  ]

set_option maxHeartbeats 1000000 in
/-- Refinement of a closed current is exactly refinement of its coordinates. -/
theorem refine_closedFaceCurrent
    {R : Type*} [CommRing R]
    (coordinates : Fin 2 → AP.XiCoeff R) :
    (capFaceSubstitutionOver R).mulVec
        (closedFaceCurrent (coordinates 0) (coordinates 1)) =
      closedFaceCurrent
        (refineClosedCoordinates coordinates 0)
        (refineClosedCoordinates coordinates 1) := by
  funext face
  fin_cases face <;>
    ext <;>
    simp [capFaceSubstitutionOver, closedFaceCurrent,
      closedCycleOneOver, closedCycleTwoOver, refineClosedCoordinates,
      Matrix.mulVec, Matrix.vecHead, Matrix.vecTail,
      AP.xi, pow_succ,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
    ring

/-- The five native current roles in a finite Euler CAP patch. -/
abbrev EulerCAPCellKind := Fin 5

/-- Prime-power current channel. -/
def primeCell : EulerCAPCellKind := 0

/-- Archimedean current channel. -/
def archimedeanCell : EulerCAPCellKind := 1

/-- Pole current channel. -/
def poleCell : EulerCAPCellKind := 2

/-- Collar current channel. -/
def collarCell : EulerCAPCellKind := 3

/-- Outer-boundary current channel. -/
def boundaryCell : EulerCAPCellKind := 4

/-- A current on the four CAP/AP face types over coefficient ring `R`. -/
abbrev EulerCAPFaceCurrent
    (R : Type*) [CommRing R] :=
  AP.Face → AP.XiCoeff R

/-- Cellular boundary of an exact Euler CAP face current. -/
def eulerCAPFaceBoundary
    {R : Type*} [CommRing R]
    (current : EulerCAPFaceCurrent R) :
    AP.Edge → AP.XiCoeff R :=
  (AP.boundary2 (R := R)).mulVec current

/-- One finite tile-current layer before any scalar observation is taken. -/
structure EulerCAPLayer (R : Type*) [CommRing R] where
  /-- The five typed CAP currents. -/
  cell : EulerCAPCellKind → EulerCAPFaceCurrent R
  /-- Native local CAP legality: all typed boundary fluxes cancel. -/
  total_boundary_zero :
    eulerCAPFaceBoundary (∑ kind, cell kind) = 0

@[ext]
theorem EulerCAPLayer.ext
    {R : Type*} [CommRing R]
    {left right : EulerCAPLayer R}
    (hcell : left.cell = right.cell) :
    left = right := by
  cases left with
  | mk leftCell leftClosed =>
      cases right with
      | mk rightCell rightClosed =>
          cases hcell
          rfl

/-- The total exact face current carried by a finite layer. -/
def EulerCAPLayer.totalCurrent
    {R : Type*} [CommRing R]
    (layer : EulerCAPLayer R) : EulerCAPFaceCurrent R :=
  ∑ kind, layer.cell kind

@[simp]
theorem EulerCAPLayer.totalCurrent_boundary
    {R : Type*} [CommRing R]
    (layer : EulerCAPLayer R) :
    eulerCAPFaceBoundary layer.totalCurrent = 0 :=
  layer.total_boundary_zero

/-- Exact occurrence-derived refinement of one face current. -/
def refineEulerCAPFaceCurrent
    {R : Type*} [CommRing R]
    (current : EulerCAPFaceCurrent R) : EulerCAPFaceCurrent R :=
  (capFaceSubstitutionOver R).mulVec current

/-- Refinement commutes with the cellular boundary map. -/
theorem eulerCAPFaceBoundary_refine
    {R : Type*} [CommRing R]
    (current : EulerCAPFaceCurrent R) :
    eulerCAPFaceBoundary (refineEulerCAPFaceCurrent current) =
      (AP.substitution1 (R := R)).mulVec
        (eulerCAPFaceBoundary current) := by
  change
    (AP.boundary2 (R := R)).mulVec
        ((capFaceSubstitutionOver R).mulVec current) =
      (AP.substitution1 (R := R)).mulVec
        ((AP.boundary2 (R := R)).mulVec current)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    boundary2_capFaceSubstitutionOver]

/-- Refinement preserves exact closedness. -/
theorem eulerCAPFaceBoundary_refine_eq_zero
    {R : Type*} [CommRing R]
    {current : EulerCAPFaceCurrent R}
    (hcurrent : eulerCAPFaceBoundary current = 0) :
    eulerCAPFaceBoundary (refineEulerCAPFaceCurrent current) = 0 := by
  rw [eulerCAPFaceBoundary_refine, hcurrent]
  simp

/-- Refine every typed cell current using the same CAP occurrence table. -/
def refineEulerCAPLayer
    {R : Type*} [CommRing R]
    (layer : EulerCAPLayer R) : EulerCAPLayer R where
  cell kind := refineEulerCAPFaceCurrent (layer.cell kind)
  total_boundary_zero := by
    have hsum :
        (∑ kind, refineEulerCAPFaceCurrent (layer.cell kind)) =
          refineEulerCAPFaceCurrent layer.totalCurrent := by
      exact
        (Matrix.mulVec_sum
          (capFaceSubstitutionOver R)
          Finset.univ layer.cell).symm
    rw [hsum]
    exact eulerCAPFaceBoundary_refine_eq_zero layer.total_boundary_zero

/-- The total current of a refined layer is the refinement of its total. -/
theorem refineEulerCAPLayer_totalCurrent
    {R : Type*} [CommRing R]
    (layer : EulerCAPLayer R) :
    (refineEulerCAPLayer layer).totalCurrent =
      refineEulerCAPFaceCurrent layer.totalCurrent := by
  exact
    (Matrix.mulVec_sum
      (capFaceSubstitutionOver R)
      Finset.univ layer.cell).symm

/-! ## Coordinate presentation of native closed layers -/

/--
Five typed coordinate pairs in the canonical closed CAP sector.  These are
not scalar observations: each pair denotes an actual cellular face current.
-/
structure ClosedCoordinateEulerCAPLayer
    (R : Type*) [CommRing R] where
  coordinate :
    EulerCAPCellKind → Fin 2 → AP.XiCoeff R

@[ext]
theorem ClosedCoordinateEulerCAPLayer.ext
    {R : Type*} [CommRing R]
    {left right : ClosedCoordinateEulerCAPLayer R}
    (hcoordinate : left.coordinate = right.coordinate) :
    left = right := by
  cases left
  cases right
  cases hcoordinate
  rfl

/-- Realize closed coordinates as five concrete CAP face currents. -/
def ClosedCoordinateEulerCAPLayer.toLayer
    {R : Type*} [CommRing R]
    (coordinates : ClosedCoordinateEulerCAPLayer R) :
    EulerCAPLayer R where
  cell kind :=
    closedFaceCurrent
      (coordinates.coordinate kind 0)
      (coordinates.coordinate kind 1)
  total_boundary_zero := by
    rw [show
      (∑ kind,
          closedFaceCurrent
            (coordinates.coordinate kind 0)
            (coordinates.coordinate kind 1)) =
        closedFaceCurrent
          (∑ kind, coordinates.coordinate kind 0)
          (∑ kind, coordinates.coordinate kind 1) by
      funext face
      change
        (∑ kind,
            (closedFaceCurrent
              (coordinates.coordinate kind 0)
              (coordinates.coordinate kind 1)) face) = _
      simp only [closedFaceCurrent]
      rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]]
    exact boundary_closedFaceCurrent _ _

/-- Refine all five closed coordinate pairs. -/
def ClosedCoordinateEulerCAPLayer.refine
    {R : Type*} [CommRing R]
    (coordinates : ClosedCoordinateEulerCAPLayer R) :
    ClosedCoordinateEulerCAPLayer R where
  coordinate kind :=
    refineClosedCoordinates (coordinates.coordinate kind)

/-- Coordinate refinement and concrete CAP refinement commute exactly. -/
theorem ClosedCoordinateEulerCAPLayer.toLayer_refine
    {R : Type*} [CommRing R]
    (coordinates : ClosedCoordinateEulerCAPLayer R) :
    coordinates.refine.toLayer =
      refineEulerCAPLayer coordinates.toLayer := by
  apply EulerCAPLayer.ext
  funext kind face
  change
    (closedFaceCurrent
      (refineClosedCoordinates (coordinates.coordinate kind) 0)
      (refineClosedCoordinates (coordinates.coordinate kind) 1)) face =
    ((capFaceSubstitutionOver R).mulVec
      (closedFaceCurrent
        (coordinates.coordinate kind 0)
        (coordinates.coordinate kind 1))) face
  exact (congrFun
    (refine_closedFaceCurrent (coordinates.coordinate kind)) face).symm

/-! ## Observables derived from one tile current -/

/-- First reciprocal coordinate, read from the `H` CAP face. -/
def firstCAPCoordinate
    {R : Type*} [CommRing R]
    (current : EulerCAPFaceCurrent R) : AP.XiCoeff R :=
  current 1

/-- Second reciprocal coordinate, read from the `P` CAP face. -/
def secondCAPCoordinate
    {R : Type*} [CommRing R]
    (current : EulerCAPFaceCurrent R) : AP.XiCoeff R :=
  current 2

@[simp]
theorem firstCAPCoordinate_closedFaceCurrent
    {R : Type*} [CommRing R]
    (first second : AP.XiCoeff R) :
    firstCAPCoordinate (closedFaceCurrent first second) = first := by
  simp [firstCAPCoordinate, closedFaceCurrent,
    closedCycleOneOver, closedCycleTwoOver]

@[simp]
theorem secondCAPCoordinate_closedFaceCurrent
    {R : Type*} [CommRing R]
    (first second : AP.XiCoeff R) :
    secondCAPCoordinate (closedFaceCurrent first second) = second := by
  simp [secondCAPCoordinate, closedFaceCurrent,
    closedCycleOneOver, closedCycleTwoOver]

/-- Boundary/Xi coordinate obtained from the complete five-cell partition. -/
def EulerCAPLayer.outerBoundaryCoordinate
    {R : Type*} [CommRing R]
    (layer : EulerCAPLayer R) : AP.XiCoeff R :=
  ∑ kind, firstCAPCoordinate (layer.cell kind)

/-- Mellin coordinate obtained from that same five-cell partition. -/
def EulerCAPLayer.mellinCoordinate
    {R : Type*} [CommRing R]
    (layer : EulerCAPLayer R) : AP.XiCoeff R :=
  ∑ kind, secondCAPCoordinate (layer.cell kind)

/-- The two observables are projections of one layer, never supplied fields. -/
def EulerCAPLayer.reciprocalCoordinates
    {R : Type*} [CommRing R]
    (layer : EulerCAPLayer R) :
    Fin 2 → AP.XiCoeff R :=
  ![layer.outerBoundaryCoordinate, layer.mellinCoordinate]

@[simp]
theorem ClosedCoordinateEulerCAPLayer.outerBoundaryCoordinate_toLayer
    {R : Type*} [CommRing R]
    (coordinates : ClosedCoordinateEulerCAPLayer R) :
    coordinates.toLayer.outerBoundaryCoordinate =
      ∑ kind, coordinates.coordinate kind 0 := by
  simp [EulerCAPLayer.outerBoundaryCoordinate,
    ClosedCoordinateEulerCAPLayer.toLayer]

@[simp]
theorem ClosedCoordinateEulerCAPLayer.mellinCoordinate_toLayer
    {R : Type*} [CommRing R]
    (coordinates : ClosedCoordinateEulerCAPLayer R) :
    coordinates.toLayer.mellinCoordinate =
      ∑ kind, coordinates.coordinate kind 1 := by
  simp [EulerCAPLayer.mellinCoordinate,
    ClosedCoordinateEulerCAPLayer.toLayer]

/-- Native scale action on both derived coordinates. -/
theorem ClosedCoordinateEulerCAPLayer.reciprocalCoordinates_refine
    {R : Type*} [CommRing R]
    (coordinates : ClosedCoordinateEulerCAPLayer R) :
    coordinates.refine.toLayer.reciprocalCoordinates =
      refineClosedCoordinates
        coordinates.toLayer.reciprocalCoordinates := by
  funext channel
  fin_cases channel
  · simp [EulerCAPLayer.reciprocalCoordinates,
      refineClosedCoordinates,
      ClosedCoordinateEulerCAPLayer.refine,
      Finset.mul_sum, Finset.sum_add_distrib]
  · simp [EulerCAPLayer.reciprocalCoordinates,
      refineClosedCoordinates,
      ClosedCoordinateEulerCAPLayer.refine,
      Finset.mul_sum, Finset.sum_add_distrib]

/--
A finite depth-`depth` Euler CAP patch is a coherent prefix of exact tile
currents.  Coherence is substitution coherence, not scalar equality.
-/
structure EulerCAPPatch
    (R : Type*) [CommRing R] (depth : ℕ) where
  layer : Fin (depth + 1) → EulerCAPLayer R
  refine_coherent :
    ∀ index : Fin depth,
      layer index.succ =
        refineEulerCAPLayer (layer index.castSucc)

/-- Canonical finite patch generated by repeatedly refining a seed layer. -/
def EulerCAPPatch.ofSeed
    {R : Type*} [CommRing R]
    (seed : EulerCAPLayer R)
    (depth : ℕ) : EulerCAPPatch R depth where
  layer index := (refineEulerCAPLayer^[index.1]) seed
  refine_coherent index := by
    exact Function.iterate_succ_apply' _ _ _

@[simp]
theorem EulerCAPPatch.ofSeed_layer
    {R : Type*} [CommRing R]
    (seed : EulerCAPLayer R)
    (depth : ℕ)
    (index : Fin (depth + 1)) :
    (EulerCAPPatch.ofSeed seed depth).layer index =
      (refineEulerCAPLayer^[index.1]) seed :=
  rfl

/--
The completed tile-first EEP current is the inverse-limit datum: one legal
CAP layer at every scale, coherent under native occurrence refinement.
-/
structure CompletedEulerCAPCurrent
    (R : Type*) [CommRing R] where
  layer : ℕ → EulerCAPLayer R
  refine_coherent :
    ∀ depth,
      layer (depth + 1) = refineEulerCAPLayer (layer depth)

/-- Every seed produces a canonical completed CAP current. -/
def CompletedEulerCAPCurrent.ofSeed
    {R : Type*} [CommRing R]
    (seed : EulerCAPLayer R) : CompletedEulerCAPCurrent R where
  layer depth := (refineEulerCAPLayer^[depth]) seed
  refine_coherent depth := by
    exact Function.iterate_succ_apply' _ _ _

/-- Completed tile current generated directly from closed CAP coordinates. -/
def ClosedCoordinateEulerCAPLayer.complete
    {R : Type*} [CommRing R]
    (coordinates : ClosedCoordinateEulerCAPLayer R) :
    CompletedEulerCAPCurrent R :=
  CompletedEulerCAPCurrent.ofSeed coordinates.toLayer

/--
The closed-sector inverse limit.  This is the primary analytic carrier: every
scale consists of five genuine CAP currents and the next scale is forced by
the occurrence-derived coordinate substitution.
-/
structure CompletedClosedEulerCAPCurrent
    (R : Type*) [CommRing R] where
  coordinateLayer : ℕ → ClosedCoordinateEulerCAPLayer R
  refine_coherent :
    ∀ depth,
      coordinateLayer (depth + 1) =
        (coordinateLayer depth).refine

@[ext]
theorem CompletedClosedEulerCAPCurrent.ext
    {R : Type*} [CommRing R]
    {left right : CompletedClosedEulerCAPCurrent R}
    (hlayer : left.coordinateLayer = right.coordinateLayer) :
    left = right := by
  cases left with
  | mk leftLayer leftCoherent =>
      cases right with
      | mk rightLayer rightCoherent =>
          cases hlayer
          rfl

/-- Canonical closed inverse-limit current generated from a finite seed. -/
def CompletedClosedEulerCAPCurrent.ofSeed
    {R : Type*} [CommRing R]
    (seed : ClosedCoordinateEulerCAPLayer R) :
    CompletedClosedEulerCAPCurrent R where
  coordinateLayer depth :=
    (ClosedCoordinateEulerCAPLayer.refine^[depth]) seed
  refine_coherent depth := by
    exact Function.iterate_succ_apply' _ _ _

/-- Forget only the closed-coordinate chart, retaining every concrete layer. -/
def CompletedClosedEulerCAPCurrent.toCompletedCurrent
    {R : Type*} [CommRing R]
    (current : CompletedClosedEulerCAPCurrent R) :
    CompletedEulerCAPCurrent R where
  layer depth := (current.coordinateLayer depth).toLayer
  refine_coherent depth := by
    rw [current.refine_coherent]
    exact ClosedCoordinateEulerCAPLayer.toLayer_refine _

/-- Boundary coordinate at an arbitrary finite CAP depth. -/
def CompletedClosedEulerCAPCurrent.outerBoundaryAt
    {R : Type*} [CommRing R]
    (current : CompletedClosedEulerCAPCurrent R)
    (depth : ℕ) : AP.XiCoeff R :=
  (current.coordinateLayer depth).toLayer.outerBoundaryCoordinate

/-- Mellin coordinate at the same finite CAP depth. -/
def CompletedClosedEulerCAPCurrent.mellinAt
    {R : Type*} [CommRing R]
    (current : CompletedClosedEulerCAPCurrent R)
    (depth : ℕ) : AP.XiCoeff R :=
  (current.coordinateLayer depth).toLayer.mellinCoordinate

/-- Both observables arise from one tile-current layer. -/
def CompletedClosedEulerCAPCurrent.reciprocalCoordinatesAt
    {R : Type*} [CommRing R]
    (current : CompletedClosedEulerCAPCurrent R)
    (depth : ℕ) : Fin 2 → AP.XiCoeff R :=
  (current.coordinateLayer depth).toLayer.reciprocalCoordinates

/-- Exact native scale law for the two derived observables. -/
theorem CompletedClosedEulerCAPCurrent.reciprocalCoordinatesAt_succ
    {R : Type*} [CommRing R]
    (current : CompletedClosedEulerCAPCurrent R)
    (depth : ℕ) :
    current.reciprocalCoordinatesAt (depth + 1) =
      refineClosedCoordinates
        (current.reciprocalCoordinatesAt depth) := by
  rw [CompletedClosedEulerCAPCurrent.reciprocalCoordinatesAt,
    current.refine_coherent]
  exact ClosedCoordinateEulerCAPLayer.reciprocalCoordinates_refine _

/-- The closed inverse limit embeds into the concrete completed carrier. -/
theorem CompletedClosedEulerCAPCurrent.toCompletedCurrent_layer
    {R : Type*} [CommRing R]
    (current : CompletedClosedEulerCAPCurrent R)
    (depth : ℕ) :
    current.toCompletedCurrent.layer depth =
      (current.coordinateLayer depth).toLayer :=
  rfl

/-- Finite prefix of a completed tile-first current. -/
def CompletedEulerCAPCurrent.prefix
    {R : Type*} [CommRing R]
    (current : CompletedEulerCAPCurrent R)
    (depth : ℕ) : EulerCAPPatch R depth where
  layer index := current.layer index.1
  refine_coherent index := current.refine_coherent index.1

@[simp]
theorem CompletedEulerCAPCurrent.prefix_layer
    {R : Type*} [CommRing R]
    (current : CompletedEulerCAPCurrent R)
    (depth : ℕ)
    (index : Fin (depth + 1)) :
    (current.prefix depth).layer index = current.layer index.1 :=
  rfl

/-- Equality of completed currents is equality at every finite CAP depth. -/
theorem CompletedEulerCAPCurrent.ext
    {R : Type*} [CommRing R]
    {left right : CompletedEulerCAPCurrent R}
    (h : ∀ depth, left.layer depth = right.layer depth) :
    left = right := by
  cases left with
  | mk leftLayer leftCoherent =>
      cases right with
      | mk rightLayer rightCoherent =>
          have hlayer : leftLayer = rightLayer := funext h
          subst rightLayer
          rfl

end

end NativeEulerCAPTileFirst
end AnalyticEEP
end HatHull
end EEPRH
