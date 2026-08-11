import EEPRH.HatHull.CAPRegularHexagonCandidate
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Measure rigidity for the CAP regular-hexagon window

The model-set route naturally produces two statements:

* the abstract compact CAP window is contained in the published regular
  hexagon; and
* the two sets have the same planar Lebesgue measure.

For arbitrary closed sets, those statements identify the sets only up to a
null difference.  The regular hexagon is stronger: it is the closure of its
nonempty interior.  Consequently a proper closed subset necessarily misses a
nonempty open piece and therefore has strictly smaller Lebesgue measure.

This file packages that last topological-measure step.  It makes no claim that
the CAP attractor already has the required inclusion or measure equality.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowMeasureRigidity

open Set
open MeasureTheory
open CAPCutAndProjectDensity
open CAPRegularHexagonCandidate
open CAPTotalInternalWindow

noncomputable section

/--
The exact regular-hexagon candidate is the closure of its own interior.
-/
theorem closure_interior_capRegularHexagonCandidate :
    closure (interior capRegularHexagonCandidate) =
      capRegularHexagonCandidate := by
  calc
    closure (interior capRegularHexagonCandidate) =
        closure capRegularHexagonCandidate :=
      convex_capRegularHexagonCandidate
        |>.closure_interior_eq_closure_of_nonempty_interior
          interior_capRegularHexagonCandidate_nonempty
    _ = capRegularHexagonCandidate :=
      isClosed_capRegularHexagonCandidate.closure_eq

/-- The exact outer hexagon has planar boundary measure zero. -/
theorem volume_frontier_capRegularHexagonCandidate :
    volume (frontier capRegularHexagonCandidate) = 0 :=
  convex_capRegularHexagonCandidate.addHaar_frontier volume

/--
A closed subset of the regular hexagon with the same planar volume is the
entire hexagon.

This is the precise rigidity step needed after a future CAP model-set density
comparison.  The proof uses positivity of Lebesgue measure on every nonempty
open set; no polygon raster or finite sampling enters.
-/
theorem eq_capRegularHexagonCandidate_of_closed_subset_of_volume_eq
    (window : Set CAPProjectionPlane)
    (hclosed : IsClosed window)
    (hsubset :
      window ⊆ capRegularHexagonCandidate)
    (hvolume :
      volume window =
        volume capRegularHexagonCandidate) :
    window = capRegularHexagonCandidate := by
  apply Set.Subset.antisymm hsubset
  intro point hpoint
  by_contra hnotMem
  have hcompactWindow : IsCompact window :=
    isCompact_capRegularHexagonCandidate.of_isClosed_subset
      hclosed hsubset
  have hnullDifference :
      volume
          (capRegularHexagonCandidate \ window) =
        0 := by
    rw [measure_sdiff hsubset hclosed.nullMeasurableSet
      hcompactWindow.measure_ne_top]
    rw [hvolume, tsub_self]
  have hpointClosure :
      point ∈
        closure (interior capRegularHexagonCandidate) := by
    rw [closure_interior_capRegularHexagonCandidate]
    exact hpoint
  have hopen :
      IsOpen
        (windowᶜ ∩
          interior capRegularHexagonCandidate) :=
    hclosed.isOpen_compl.inter isOpen_interior
  have hpointComplement : point ∈ windowᶜ := by
    simpa using hnotMem
  have hnonempty :
      (windowᶜ ∩
        interior capRegularHexagonCandidate).Nonempty := by
    simpa [inter_comm] using
      (_root_.mem_closure_iff.1 hpointClosure
        windowᶜ hclosed.isOpen_compl hpointComplement)
  have hpositive :
      0 <
        volume
          (windowᶜ ∩
            interior capRegularHexagonCandidate) :=
    hopen.measure_pos volume hnonempty
  have hsub :
      windowᶜ ∩ interior capRegularHexagonCandidate ⊆
        capRegularHexagonCandidate \ window := by
    intro candidate hcandidate
    exact
      ⟨interior_subset hcandidate.2,
        hcandidate.1⟩
  have hzero :
      volume
          (windowᶜ ∩
            interior capRegularHexagonCandidate) =
        0 :=
    measure_mono_null hsub hnullDifference
  exact (ne_of_gt hpositive) hzero

/--
Specialization to the canonical compact CAP total-window attractor.
-/
theorem capTotalInternalWindow_eq_regularHexagon_of_subset_of_volume_eq
    (hsubset :
      (capTotalInternalWindow :
          Set CAPProjectionPlane) ⊆
        capRegularHexagonCandidate)
    (hvolume :
      volume
          (capTotalInternalWindow :
            Set CAPProjectionPlane) =
        volume capRegularHexagonCandidate) :
    (capTotalInternalWindow :
        Set CAPProjectionPlane) =
      capRegularHexagonCandidate :=
  eq_capRegularHexagonCandidate_of_closed_subset_of_volume_eq
    (capTotalInternalWindow :
      Set CAPProjectionPlane)
    isClosed_capTotalInternalWindow
    hsubset hvolume

end

end CAPWindowMeasureRigidity
end HatHull
end EEPRH
