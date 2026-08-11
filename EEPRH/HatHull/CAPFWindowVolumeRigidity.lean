import EEPRH.HatHull.CAPFWindowTriangleReturnCover
import EEPRH.HatHull.CAPWindowInteriorDisjointness
import EEPRH.HatHull.CAPTotalInternalWindow

/-!
# The exact scalar missing from the F0 source-triangle identification

The unconditional CAP theory already proves that the compact F0 internal
window is contained in the sharp closed source triangle.  It also proves the
measure-rigidity statement needed to turn equality of planar volumes into
equality of sets.  Consequently no additional boundary-regularity theorem is
needed for that last implication.

What is not supplied by the current graph-directed equations is the scalar
identity saying that the F0 window has the full area of its source triangle.
Those equations determine the component volumes only up to a common scalar.

This file records that boundary exactly.  It also records the unconditional
finite-union inequality for the total window.  Therefore knowing the area of
the *union* of all twenty-four components does not by itself identify the
multiplicity-counted component mass: a separate cross-component additivity
theorem would still be required.
-/

namespace EEPRH.HatHull.CAPFWindowVolumeRigidity

open Set MeasureTheory
open CAPCutAndProjectDensity CAPInternalWindowIFS
open CAPWindowVolumeEquations CAPWindowInteriorDisjointness
open CAPFWindowTriangleVertices CAPFWindowTriangleUpperBound
open CAPFWindowTriangleReturnCover
open CAPTotalInternalWindow

noncomputable section

/--
The exact scalar normalization required to identify the compact F0 window
with the sharp source triangle.
-/
def F0SourceTriangleVolumeIdentity : Prop :=
  volume f0K = volume sourceT

/-- Containment gives the unconditional one-sided planar-volume bound. -/
theorem volume_f0K_le_sourceT :
    volume f0K ≤ volume sourceT :=
  measure_mono f0K_subset_sourceT

/--
For the actual compact F0 window, full source-triangle area is equivalent to
literal equality with the source triangle.

The reverse implication uses the already-proved closed-subset rigidity
theorem; its proof ultimately uses the nonempty interior of the source
triangle and positivity of planar volume on nonempty open sets.
-/
theorem f0K_eq_sourceT_iff_volume_eq :
    f0K = sourceT ↔ volume f0K = volume sourceT := by
  constructor
  · intro hset
    rw [hset]
  · intro hvolume
    exact
      closed_subset_sourceT_eq_of_volume_eq
        f0K f0K_closed f0K_subset_sourceT hvolume

/-- The exact scalar identity is sufficient for the F0 fill theorem. -/
theorem f0K_eq_sourceT_of_volume_identity
    (hvolume : F0SourceTriangleVolumeIdentity) :
    f0K = sourceT :=
  f0K_eq_sourceT_iff_volume_eq.mpr hvolume

/-- Conversely, F0 source-triangle fill supplies precisely the scalar. -/
theorem volume_identity_of_f0K_eq_sourceT
    (hfill : f0K = sourceT) :
    F0SourceTriangleVolumeIdentity :=
  f0K_eq_sourceT_iff_volume_eq.mp hfill

/--
The multiplicity-counted real area of all twenty-four oriented CAP window
components.  This is generally different from the area of their union unless
cross-component overlaps are proved null.
-/
def componentMultiplicityVolumeReal : ℝ :=
  ∑ target : CAPWindowClass,
    componentWindowVolumeReal target

/--
Unconditionally, total-window area is only bounded above by the
multiplicity-counted component mass.  Equality would require a separate
cross-component almost-everywhere-disjointness/additivity theorem.
-/
theorem volumeReal_capTotalInternalWindow_le_componentMultiplicity :
    volume.real
        (capTotalInternalWindow : Set CAPProjectionPlane) ≤
      componentMultiplicityVolumeReal := by
  change
    volume.real
        (⋃ target : CAPWindowClass,
          (capInternalWindows target : Set CAPProjectionPlane)) ≤
      ∑ target : CAPWindowClass,
        volume.real
          (capInternalWindows target : Set CAPProjectionPlane)
  exact MeasureTheory.measureReal_iUnion_fintype_le _

/--
The additional statement that would turn a total-union area computation into
an exact normalization of the component-volume vector.
-/
def CrossComponentAreaAdditivity : Prop :=
  volume.real
      (capTotalInternalWindow : Set CAPProjectionPlane) =
    componentMultiplicityVolumeReal

end

end EEPRH.HatHull.CAPFWindowVolumeRigidity
