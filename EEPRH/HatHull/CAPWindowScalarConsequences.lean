import EEPRH.HatHull.CAPTotalWindowHexagonReduction
import EEPRH.HatHull.CAPWindowSeedInteriorCertificate
import EEPRH.HatHull.CAPWindowTopologicalRegularity

/-!
# Consequences of the single remaining CAP area equality

The exact total-window upper inclusion reduces the regular-hexagon theorem to
one scalar measure equality.  This file records that the same scalar theorem
would simultaneously supply the previously separate seed-interior and
topological-regularity obligations.

The scalar equality is not assumed globally or proved here: every result
takes it as an explicit argument.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowScalarConsequences

open Set
open MeasureTheory
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPTotalInternalWindow
open CAPRegularHexagonCandidate
open CAPTotalWindowHexagonReduction
open CAPWindowSeedInteriorCertificate
open CAPWindowTopologicalRegularity

noncomputable section

/-- The scalar area equality forces literal total-window identification. -/
theorem total_eq_regularHexagon_of_volume_eq_source_area
    (hvolume :
      volume
          (capTotalInternalWindow :
            Set CAPProjectionPlane) =
        ENNReal.ofReal
          capRegularHexagonCandidateAreaExpression) :
    (capTotalInternalWindow :
        Set CAPProjectionPlane) =
      capRegularHexagonCandidate :=
  capTotalInternalWindow_eq_regularHexagon_iff_volume_eq_source_area.mpr
    hvolume

/-- The same scalar equality gives nonempty interior in every component. -/
theorem all_components_interior_nonempty_of_volume_eq_source_area
    (hvolume :
      volume
          (capTotalInternalWindow :
            Set CAPProjectionPlane) =
        ENNReal.ofReal
          capRegularHexagonCandidateAreaExpression) :
    ∀ component : CAPWindowClass,
      (interior
        (capInternalWindows component :
          Set CAPProjectionPlane)).Nonempty := by
  have heq :=
    total_eq_regularHexagon_of_volume_eq_source_area
      hvolume
  have htotal :
      (interior
        (capTotalInternalWindow :
          Set CAPProjectionPlane)).Nonempty := by
    rw [heq]
    exact interior_capRegularHexagonCandidate_nonempty
  exact
    all_components_interior_nonempty_of_total htotal

/--
The scalar equality also forces topological regularity of every one of the
twenty-four compact component windows.
-/
theorem closure_interior_capInternalWindows_of_volume_eq_source_area
    (hvolume :
      volume
          (capTotalInternalWindow :
            Set CAPProjectionPlane) =
        ENNReal.ofReal
          capRegularHexagonCandidateAreaExpression)
    (component : CAPWindowClass) :
    closure
        (interior
          (capInternalWindows component :
            Set CAPProjectionPlane)) =
      (capInternalWindows component :
        Set CAPProjectionPlane) := by
  have hall :=
    all_components_interior_nonempty_of_volume_eq_source_area
      hvolume
  exact
    closure_interior_capInternalWindows_of_seed
      ⟨baseWindowClass, hall baseWindowClass⟩
      component

end
end CAPWindowScalarConsequences
end HatHull
end EEPRH
