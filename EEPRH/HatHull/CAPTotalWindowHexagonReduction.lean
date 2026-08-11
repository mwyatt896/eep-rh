import EEPRH.HatHull.CAPRegularHexagonUpperBound
import EEPRH.HatHull.CAPRegularHexagonArea

/-!
# The remaining scalar obstruction to the CAP total-window theorem

The abstract graph-directed CAP window is now known to lie in the exact
centered regular hexagon, and the actual planar measure of that hexagon has
been evaluated.  This file composes those two independent results with the
closed-subset rigidity theorem.

The outcome is an exact reduction: literal equality of the total attractor
with the published hexagon is equivalent to one scalar area equality.  No
window equality, density theorem, boundary-null theorem, or physical-hull
statement is assumed.
-/

namespace EEPRH
namespace HatHull
namespace CAPTotalWindowHexagonReduction

open Set
open MeasureTheory
open CAPCutAndProjectDensity
open CAPTotalInternalWindow
open CAPRegularHexagonCandidate
open CAPRegularHexagonUpperBound
open CAPRegularHexagonArea

noncomputable section

/--
The abstract total CAP attractor cannot have more planar measure than the
source-derived regular-hexagon value.
-/
theorem volume_capTotalInternalWindow_le_source_area :
    volume
        (capTotalInternalWindow :
          Set CAPProjectionPlane) ≤
      ENNReal.ofReal
        capRegularHexagonCandidateAreaExpression := by
  calc
    volume
        (capTotalInternalWindow :
          Set CAPProjectionPlane) ≤
        volume capRegularHexagonCandidate :=
      measure_mono
        capTotalInternalWindow_subset_regularHexagon
    _ =
        ENNReal.ofReal
          capRegularHexagonCandidateAreaExpression :=
      volume_capRegularHexagonCandidate

/--
After the independently proved upper inclusion, the published total-window
identity is exactly equivalent to equality in the scalar area bound.
-/
theorem capTotalInternalWindow_eq_regularHexagon_iff_volume_eq_source_area :
    (capTotalInternalWindow :
        Set CAPProjectionPlane) =
        capRegularHexagonCandidate ↔
      volume
          (capTotalInternalWindow :
            Set CAPProjectionPlane) =
        ENNReal.ofReal
          capRegularHexagonCandidateAreaExpression := by
  constructor
  · intro heq
    rw [heq]
    exact volume_capRegularHexagonCandidate
  · intro hvolume
    exact
      capTotalInternalWindow_eq_regularHexagon_of_subset_of_source_area
        capTotalInternalWindow_subset_regularHexagon
        hvolume

end
end CAPTotalWindowHexagonReduction
end HatHull
end EEPRH
