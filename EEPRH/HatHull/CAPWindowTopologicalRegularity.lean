import EEPRH.HatHull.CAPWindowFiniteCoding
import EEPRH.HatHull.CAPWindowPrimitivity
import EEPRH.HatHull.CAPTotalInternalWindow

/-!
# Topological regularity from one CAP seed interior

Finite CAP cylinders shrink uniformly to points.  If the terminal window of
each cylinder contains one interior point, its affine image supplies an
interior point in the initial window inside that same shrinking cylinder.
Consequently every point of every compact CAP window is approximated by
interior points.

This file proves that argument exactly.  It does not assert the seed-interior
premise; the separate source-side triangle/return-word certificate remains
responsible for supplying it.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowTopologicalRegularity

open scoped Topology
open Set
open Filter
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open CAPWindowFiniteCoding
open CAPWindowPrimitivity
open CAPTotalInternalWindow

noncomputable section

/-- Every finite CAP word is an open affine map. -/
theorem isOpenMap_windowWordAffine
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal) :
    IsOpenMap (windowWordAffine word) := by
  induction word with
  | nil component =>
      simpa [windowWordAffine] using
        (Homeomorph.refl CAPProjectionPlane).isOpenMap
  | cons edge target_eq source_eq tail
      inductionHypothesis =>
      simpa [windowWordAffine, Function.comp_def] using
        (isOpenMap_edgeAffine edge).comp
          inductionHypothesis

/--
An interior point in the terminal component maps to an interior point of the
initial component.
-/
theorem windowWordAffine_mem_interior
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word :
      CAPWindowFiniteWord depth initial terminal)
    {point : CAPProjectionPlane}
    (membership :
      point ∈
        interior
          (capInternalWindows terminal :
            Set CAPProjectionPlane)) :
    windowWordAffine word point ∈
      interior
        (capInternalWindows initial :
          Set CAPProjectionPlane) := by
  have himageInterior :
      windowWordAffine word ''
          interior
            (capInternalWindows terminal :
              Set CAPProjectionPlane) ⊆
        interior
          (windowWordAffine word ''
            (capInternalWindows terminal :
              Set CAPProjectionPlane)) :=
    (isOpenMap_windowWordAffine word).image_interior_subset _
  have htargetInterior :
      interior
          (windowWordAffine word ''
            (capInternalWindows terminal :
              Set CAPProjectionPlane)) ⊆
        interior
          (capInternalWindows initial :
            Set CAPProjectionPlane) :=
    interior_mono
      (windowWordCylinder_subset_initial word)
  exact htargetInterior
    (himageInterior ⟨point, membership, rfl⟩)

/--
If every component has an interior point, every point of every component is
a limit of interior points.
-/
theorem capInternalWindows_subset_closure_interior
    (hinterior :
      ∀ component : CAPWindowClass,
        (interior
          (capInternalWindows component :
            Set CAPProjectionPlane)).Nonempty)
    (target : CAPWindowClass) :
    (capInternalWindows target :
        Set CAPProjectionPlane) ⊆
      closure
        (interior
          (capInternalWindows target :
            Set CAPProjectionPlane)) := by
  intro point membership
  rw [Metric.mem_closure_iff]
  intro epsilon hepsilon
  obtain ⟨address, htarget, hphase⟩ :=
    exists_windowAddressPhase_eq_of_mem
      target point membership
  have hsmall :
      ∀ᶠ depth : ℕ in atTop,
        Metric.diam
            (windowWordCylinder
              (windowWordPrefix depth address)) <
          epsilon :=
    (tendsto_order.1
      (tendsto_diam_windowWordPrefixCylinder_zero
        address)).2 epsilon hepsilon
  obtain ⟨depth, hdiameter⟩ := hsmall.exists
  let terminal : CAPWindowClass :=
    edgeTarget (address.1 depth)
  obtain ⟨interiorPoint, hinteriorPoint⟩ :=
    hinterior terminal
  let word :
      CAPWindowFiniteWord depth
        (edgeTarget (address.1 0)) terminal :=
    windowWordPrefix depth address
  let nearbyPoint : CAPProjectionPlane :=
    windowWordAffine word interiorPoint
  have hnearbyInterior :
      nearbyPoint ∈
        interior
          (capInternalWindows target :
            Set CAPProjectionPlane) := by
    have hraw :
        nearbyPoint ∈
          interior
            (capInternalWindows
                (edgeTarget (address.1 0)) :
              Set CAPProjectionPlane) :=
      windowWordAffine_mem_interior
        word hinteriorPoint
    simpa [htarget] using hraw
  refine ⟨nearbyPoint, hnearbyInterior, ?_⟩
  have hpointCylinder :
      point ∈ windowWordCylinder word := by
    change
      point ∈
        windowWordCylinder
          (windowWordPrefix depth address)
    rw [← hphase]
    exact
      windowAddressPhase_mem_prefixCylinder
        depth address
  have hnearbyCylinder :
      nearbyPoint ∈ windowWordCylinder word :=
    ⟨interiorPoint, interior_subset hinteriorPoint, rfl⟩
  exact
    (Metric.dist_le_diam_of_mem
      (isCompact_windowWordCylinder word).isBounded
      hpointCylinder hnearbyCylinder).trans_lt
        hdiameter

/--
All component windows are topologically regular once one seed interior has
been supplied.
-/
theorem closure_interior_capInternalWindows_of_seed
    (hseed :
      ∃ seed : CAPWindowClass,
        (interior
          (capInternalWindows seed :
            Set CAPProjectionPlane)).Nonempty)
    (target : CAPWindowClass) :
    closure
        (interior
          (capInternalWindows target :
            Set CAPProjectionPlane)) =
      (capInternalWindows target :
        Set CAPProjectionPlane) := by
  have hinterior :
      ∀ component : CAPWindowClass,
        (interior
          (capInternalWindows component :
            Set CAPProjectionPlane)).Nonempty :=
    all_capInternalWindows_interior_nonempty_of_exists
      hseed
  apply Set.Subset.antisymm
  · exact
      (capInternalWindows target).isCompact.isClosed
        |>.closure_subset_iff.2 interior_subset
  · exact
      capInternalWindows_subset_closure_interior
        hinterior target

/--
The total CAP window is also topologically regular once one seed interior is
known.
-/
theorem closure_interior_capTotalInternalWindow_of_seed
    (hseed :
      ∃ seed : CAPWindowClass,
        (interior
          (capInternalWindows seed :
            Set CAPProjectionPlane)).Nonempty) :
    closure
        (interior
          (capTotalInternalWindow :
            Set CAPProjectionPlane)) =
      (capTotalInternalWindow :
        Set CAPProjectionPlane) := by
  apply Set.Subset.antisymm
  · exact
      capTotalInternalWindow.isCompact.isClosed
        |>.closure_subset_iff.2 interior_subset
  · intro point membership
    rw [mem_capTotalInternalWindow_iff] at membership
    obtain ⟨component, componentMembership⟩ :=
      membership
    have hregular :=
      closure_interior_capInternalWindows_of_seed
        hseed component
    change
      point ∈
        (capInternalWindows component :
          Set CAPProjectionPlane)
      at componentMembership
    rw [← hregular] at componentMembership
    exact
      closure_mono
        (interior_mono
          (capInternalWindows_subset_total component))
        componentMembership

end
end CAPWindowTopologicalRegularity
end HatHull
end EEPRH
