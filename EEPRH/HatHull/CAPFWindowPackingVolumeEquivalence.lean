import EEPRH.HatHull.CAPFWindowFirstReturnPackingSharp
import EEPRH.HatHull.CAPFWindowFirstReturnWindowSeparation
import EEPRH.HatHull.CAPFWindowVolumeRigidity

/-!
# No volume shortcut for CAP F0 first-return packing

Actual F0 first-return window cylinders are unconditionally separated.  One
might therefore hope to transfer that separation to the larger source-
triangle cylinders by combining it with measure rigidity.

This file shows exactly what that route requires.  If the F0 window has the
full volume of its source triangle, closed-subset rigidity identifies the two
source carriers, so actual-cylinder separation becomes triangle separation
and hence sharp barycentric packing.  Conversely, barycentric packing already
identifies the F0 window with the source triangle and therefore supplies the
same volume identity.

Thus the missing scalar volume identity and the all-depth packing theorem are
equivalent in the present unconditional CAP theory.  Volume rigidity is a
valid transfer mechanism, but it is not an independent shortcut to packing.
-/

namespace EEPRH.HatHull.CAPFWindowPackingVolumeEquivalence

open Set MeasureTheory
open CAPCutAndProjectDensity CAPInternalWindowIFS
open CAPWindowFiniteCoding
open CAPFWindowTriangleVertices CAPFWindowFirstReturn
open CAPFWindowTriangleReturnCover
open CAPFWindowFirstReturnTriangleFixedPoint
open CAPFWindowFirstReturnPackingSharp
open CAPFWindowFirstReturnWindowSeparation
open CAPFWindowVolumeRigidity

noncomputable section

/--
Once the actual F0 source carrier equals the sharp source triangle, every
actual first-return cylinder is literally its corresponding triangle
cylinder.
-/
theorem firstReturnWindowCylinder_eq_firstReturnTriangle_of_f0_eq_sourceT
    (hsource : f0K = sourceT)
    (word : CAPF0FirstReturnWord) :
    firstReturnWindowCylinder word = firstReturnTriangle word := by
  simp only [firstReturnWindowCylinder, windowWordCylinder,
    firstReturnTriangle, firstReturnAffine]
  change
    (capInternalWindows f0WindowClass : Set CAPProjectionPlane) =
      convexHull ℝ f0SourceTriangle at hsource
  rw [hsource]

/--
The exact F0/source-triangle volume identity transfers unconditional actual-
window separation to the genuine first-return triangle family.
-/
theorem firstReturnInteriorSeparation_of_volume_identity
    (hvolume : F0SourceTriangleVolumeIdentity) :
    FirstReturnInteriorSeparation := by
  have hsource : f0K = sourceT :=
    f0K_eq_sourceT_of_volume_identity hvolume
  intro left right hne
  rw [←
    firstReturnWindowCylinder_eq_firstReturnTriangle_of_f0_eq_sourceT
      hsource left,
    ←
    firstReturnWindowCylinder_eq_firstReturnTriangle_of_f0_eq_sourceT
      hsource right]
  exact firstReturnWindowInteriorSeparation left right hne

/--
The missing scalar normalization implies the sharp all-depth barycentric
packing theorem, but only because it already identifies the two source
carriers.
-/
theorem firstReturnBarycentricPacking_of_volume_identity
    (hvolume : F0SourceTriangleVolumeIdentity) :
    FirstReturnBarycentricPacking :=
  firstReturnBarycentricPacking_iff_interiorSeparation.mpr
    (firstReturnInteriorSeparation_of_volume_identity hvolume)

/-- Barycentric packing already supplies the same scalar normalization. -/
theorem volume_identity_of_firstReturnBarycentricPacking
    (hpacking : FirstReturnBarycentricPacking) :
    F0SourceTriangleVolumeIdentity := by
  apply volume_identity_of_f0K_eq_sourceT
  exact
    (sourceT_eq_f0_of_barycentricPacking hpacking).symm

/--
Precise no-shortcut theorem: in the current CAP development, the source-
triangle volume identity is equivalent to the unresolved all-depth packing
statement.
-/
theorem firstReturnBarycentricPacking_iff_volume_identity :
    FirstReturnBarycentricPacking ↔
      F0SourceTriangleVolumeIdentity := by
  constructor
  · exact volume_identity_of_firstReturnBarycentricPacking
  · exact firstReturnBarycentricPacking_of_volume_identity

/-- The geometric separation formulation is equivalent to the same scalar. -/
theorem firstReturnInteriorSeparation_iff_volume_identity :
    FirstReturnInteriorSeparation ↔
      F0SourceTriangleVolumeIdentity := by
  rw [← firstReturnBarycentricPacking_iff_interiorSeparation]
  exact firstReturnBarycentricPacking_iff_volume_identity

end

end EEPRH.HatHull.CAPFWindowPackingVolumeEquivalence
