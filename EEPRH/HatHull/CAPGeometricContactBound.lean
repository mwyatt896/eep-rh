import EEPRH.HatHull.CAPWindowContactScaffold
import EEPRH.HatHull.CAPPolygonalSupportBoundary

/-!
# Uniform physical bounds for geometric CAP contacts

`CAPWindowContactScaffold` proves that genuine internal-window contacts are
finite once their physical CAP translations are uniformly bounded.  That
premise is not true merely because the internal windows are compact: the
internal projection of the rank-four CAP module is dense.

This file discharges the physical bound for the geometrically relevant
subrelation.  It uses the authenticated finite polygonal boundary walks and
the exact integral control-point placement:

* every oriented reference boundary vertex has an exact CAP coefficient
  offset from its control point;
* the sum of the finitely many offset norms is an explicit uniform support
  radius;
* every exactly placed polygonal boundary vertex lies in the corresponding
  closed support envelope;
* two intersecting support envelopes have control-point displacement at most
  twice that radius; and
* imposing this geometric relation together with genuine internal overlap
  gives a finite typed contact set.

The support envelopes are deliberate convex metric over-approximations of
the authenticated polygonal boundary walks.  Thus the result does **not**
claim a physical bound for every abstract internal-window overlap.  A later
productive-contact theorem must prove that each productive boundary contact
is represented by intersecting physical polygonal supports (hence by these
envelopes).
-/

namespace EEPRH
namespace HatHull
namespace CAPGeometricContactBound

open scoped BigOperators
open Set
open MetaTile
open CAPReturnFourierModule
open CAPMinkowskiTorus
open CAPCutAndProjectDensity
open CAPControlPointSource
open CAPDisplacementDerivation
open CAPSourceDisplacementTable
open CAPPointedPatchTower
open CAPPolygonalSupportBoundary
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open CAPWindowContactScaffold

noncomputable section

/-! ## Exact oriented polygonal offsets -/

/-- Nonterminal boundary-vertex index of one oriented CAP class. -/
abbrev CAPOrientedBoundaryVertex :=
  Σ tileClass : CAPWindowClass,
    Fin (capFigureBoundarySteps tileClass.1).length

/--
The reference control point in the integral coefficient chart before the
single common physical quarter-turn.

Under that quarter-turn, `φ * normalizedControlIndex` is the printed
`iφ * normalizedControlIndex` control point.
-/
def referenceControlCoefficient
    (kind : MetaTile) : CAPCoeff :=
  capPhi * normalizedControlIndex kind

/--
Exact coefficient offset from the control point to one authenticated
oriented polygonal boundary vertex.
-/
def orientedBoundaryOffsetCoefficient
    (vertex : CAPOrientedBoundaryVertex) :
    CAPCoeff :=
  capXi ^ vertex.1.2.1 *
    (capFigureBoundaryVertex vertex.1.1
        vertex.2.castSucc -
      referenceControlCoefficient vertex.1.1)

/-- Direct real physical-plane realization of an oriented boundary offset. -/
def orientedBoundaryOffset
    (vertex : CAPOrientedBoundaryVertex) :
    CAPProjectionPlane :=
  capPhysicalProjection
    (orientedBoundaryOffsetCoefficient vertex)

/--
An explicit exact radius: the finite sum of the norms of all authenticated
boundary offsets in all twenty-four oriented classes.

No decimal approximation or maximum chosen by an external computation
enters this definition.
-/
def capPolygonalEnvelopeRadius : ℝ :=
  ∑ vertex : CAPOrientedBoundaryVertex,
    ‖orientedBoundaryOffset vertex‖

theorem capPolygonalEnvelopeRadius_nonnegative :
    0 ≤ capPolygonalEnvelopeRadius := by
  unfold capPolygonalEnvelopeRadius
  positivity

/-- Every exact oriented boundary offset is bounded by the explicit radius. -/
theorem norm_orientedBoundaryOffset_le_radius
    (vertex : CAPOrientedBoundaryVertex) :
    ‖orientedBoundaryOffset vertex‖ ≤
      capPolygonalEnvelopeRadius := by
  unfold capPolygonalEnvelopeRadius
  exact
    Finset.single_le_sum
      (fun index _ => norm_nonneg
        (orientedBoundaryOffset index))
      (Finset.mem_univ vertex)

/-! ## Exact pointed support envelopes -/

/--
Coefficient of one exactly placed polygonal boundary vertex.

The common quarter-turn used by the published physical drawing is suppressed
on both the control point and the offset, so it does not change distances.
-/
def placedBoundaryVertexCoefficient
    (tile : CAPPointedTile)
    (index :
      Fin (capFigureBoundarySteps tile.kind).length) :
    CAPCoeff :=
  tile.controlPoint +
    capXi ^ tile.orientation.1 *
      (capFigureBoundaryVertex tile.kind index.castSucc -
        referenceControlCoefficient tile.kind)

/-- Real physical location of an exactly placed polygonal boundary vertex. -/
def placedBoundaryVertex
    (tile : CAPPointedTile)
    (index :
      Fin (capFigureBoundarySteps tile.kind).length) :
    CAPProjectionPlane :=
  capPhysicalProjection
    (placedBoundaryVertexCoefficient tile index)

/--
Uniform closed support envelope around one exact CAP control point.

It contains the entire authenticated finite boundary ledger.  It is an
over-approximation, not an assertion that the polygon itself is a disk.
-/
def pointedSupportEnvelope
    (tile : CAPPointedTile) :
    Set CAPProjectionPlane :=
  Metric.closedBall
    (capPhysicalProjection tile.controlPoint)
    capPolygonalEnvelopeRadius

/-- Exact placement separates into control-point centre plus oriented offset. -/
theorem placedBoundaryVertex_eq_center_add_offset
    (tile : CAPPointedTile)
    (index :
      Fin (capFigureBoundarySteps tile.kind).length) :
    placedBoundaryVertex tile index =
      capPhysicalProjection tile.controlPoint +
        orientedBoundaryOffset
          ⟨(tile.kind, tile.orientation), index⟩ := by
  simp [placedBoundaryVertex,
    placedBoundaryVertexCoefficient,
    orientedBoundaryOffset,
    orientedBoundaryOffsetCoefficient,
    map_add]

/--
Every authenticated polygonal boundary vertex lies in its exact uniform
support envelope.
-/
theorem placedBoundaryVertex_mem_supportEnvelope
    (tile : CAPPointedTile)
    (index :
      Fin (capFigureBoundarySteps tile.kind).length) :
    placedBoundaryVertex tile index ∈
      pointedSupportEnvelope tile := by
  rw [pointedSupportEnvelope,
    Metric.mem_closedBall,
    placedBoundaryVertex_eq_center_add_offset]
  simpa only [dist_eq_norm, add_sub_cancel_left] using
    norm_orientedBoundaryOffset_le_radius
      (⟨(tile.kind, tile.orientation), index⟩ :
        CAPOrientedBoundaryVertex)

/-! ## Geometric base-tile contact -/

/--
The uniform reference support envelope for a typed oriented class, placed at
the declared CAP coefficient centre.

The class argument records the typed tile even though the present safe
uniform envelope uses one radius for all classes.
-/
def placedClassSupportEnvelope
    (_tileClass : CAPWindowClass)
    (center : CAPCoeff) :
    Set CAPProjectionPlane :=
  Metric.closedBall
    (capPhysicalProjection center)
    capPolygonalEnvelopeRadius

/--
Two typed base-tile support envelopes geometrically contact when their
closed envelopes intersect.

The left control point is placed at `shift`, the right control point at zero,
matching the contact convention
`left - right = shift`.
-/
def BaseTileGeometricContact
    (left right : CAPWindowClass)
    (shift : CAPCoeff) : Prop :=
  (placedClassSupportEnvelope left shift ∩
    placedClassSupportEnvelope right 0).Nonempty

/-- State-level form of the base-tile geometric contact relation. -/
def GeometricContact
    (state : CAPWindowContactState) : Prop :=
  BaseTileGeometricContact
    state.left state.right state.shift

/--
Intersecting physical support envelopes give the explicit uniform control
point bound `‖shift‖ ≤ 2R`.
-/
theorem physical_shift_norm_le_two_radius_of_geometricContact
    (state : CAPWindowContactState)
    (hcontact : GeometricContact state) :
    ‖capPhysicalProjection state.shift‖ ≤
      2 * capPolygonalEnvelopeRadius := by
  rcases hcontact with ⟨point, hleft, hright⟩
  change
    point ∈
        Metric.closedBall
          (capPhysicalProjection state.shift)
          capPolygonalEnvelopeRadius at hleft
  change
    point ∈
        Metric.closedBall
          (capPhysicalProjection (0 : CAPCoeff))
          capPolygonalEnvelopeRadius at hright
  rw [map_zero] at hright
  rw [Metric.mem_closedBall] at hleft hright
  calc
    ‖capPhysicalProjection state.shift‖ =
        dist (capPhysicalProjection state.shift) 0 := by
          rw [dist_zero_right]
    _ ≤
        dist (capPhysicalProjection state.shift) point +
          dist point 0 :=
      dist_triangle _ point 0
    _ ≤
        capPolygonalEnvelopeRadius +
          capPolygonalEnvelopeRadius :=
      add_le_add
        (by simpa [dist_comm] using hleft)
        hright
    _ = 2 * capPolygonalEnvelopeRadius := by ring

/-! ## Finite enriched geometric contacts -/

/--
The geometrically relevant contact set: a state must be both a genuine
internal-window overlap and a physical base-support-envelope contact.
-/
def ProductiveGeometricContact
    (state : CAPWindowContactState) : Prop :=
  GenuineWindowOverlap state ∧
    GeometricContact state

/--
The enriched geometric contact set is finite.

Physical boundedness comes from support intersection; internal boundedness
comes from compactness of the graph-directed internal windows.  The two
bounds are then combined in the full rank-four Minkowski lattice.
-/
theorem finite_productiveGeometricContacts :
    Set.Finite
      {state : CAPWindowContactState |
        ProductiveGeometricContact state} := by
  obtain
    ⟨windowBound, _windowBoundPositive,
      hwindowBound⟩ :=
    exists_uniform_capInternalWindows_norm_bound
  have hfinite :
      Set.Finite
        (JointlyBoundedContactStates
          (2 * capPolygonalEnvelopeRadius)
          (2 * windowBound)) :=
    finite_jointlyBoundedContactStates
      (2 * capPolygonalEnvelopeRadius)
      (2 * windowBound)
  apply hfinite.subset
  intro state hstate
  exact
    ⟨physical_shift_norm_le_two_radius_of_geometricContact
        state hstate.2,
      internal_shift_norm_le_two_mul_of_overlap
        windowBound hwindowBound state hstate.1⟩

/-! ## The exact remaining productive-contact bridge -/

/--
An interface for a later boundary/contact analysis.

`Productive` is the semantic or combinatorial notion selected by a boundary
automaton.  The required bridge says that every such productive contact is a
genuine internal overlap and that its corresponding physical polygonal
supports intersect inside the safe envelopes defined above.
-/
structure ProductiveContactBridge where
  Productive : CAPWindowContactState → Prop
  productive_implies_geometric :
    ∀ state,
      Productive state →
        ProductiveGeometricContact state

/--
Any productive relation equipped with the exact geometric bridge has a
finite state set.
-/
theorem ProductiveContactBridge.finite
    (bridge : ProductiveContactBridge) :
    Set.Finite
      {state : CAPWindowContactState |
        bridge.Productive state} := by
  exact
    finite_productiveGeometricContacts.subset
      bridge.productive_implies_geometric

end
end CAPGeometricContactBound
end HatHull
end EEPRH
