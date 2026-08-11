import EEPRH.HatHull.CAPWindowTopologicalRegularity

/-!
# A full CAP cylinder strictly inside every component with interior

This file isolates the symbolic ``hole'' needed by a boundary-entropy
argument.  If one canonical component window has nonempty interior, choose
an interior point and one of its legal infinite CAP addresses.  Prefix
cylinders around that address shrink uniformly to the point, so a sufficiently
deep *complete* cylinder is contained in the component interior.

The statement is existential but exact.  It uses neither a semantic contact
enumeration nor a numerical depth cutoff.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowInteriorCylinder

open scoped Topology
open Set
open Filter
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open CAPWindowFiniteCoding

noncomputable section

/-! ## Boundary recursion without a semantic contact carrier -/

/--
The frontier of a component is carried by the frontiers of its incoming
source components.  If a preimage were interior, openness of the affine CAP
edge would put its image in the target interior.  This gives the boundary
recursion directly from the window IFS, without enumerating translated
contact states.
-/
theorem frontier_capInternalWindows_subset_incoming_frontiers
    (target : CAPWindowClass) :
    frontier
        (capInternalWindows target :
          Set CAPProjectionPlane) ⊆
      ⋃ edge : IncomingEdge target,
        edgeAffine edge.1 ''
          frontier
            (capInternalWindows (edgeSource edge.1) :
              Set CAPProjectionPlane) := by
  intro point hpointFrontier
  have hpointWindow :
      point ∈
        (capInternalWindows target :
          Set CAPProjectionPlane) :=
    by
      rw [←
        (capInternalWindows target).isCompact.isClosed.closure_eq]
      exact hpointFrontier.1
  change point ∈ capInternalWindows target at hpointWindow
  rw [mem_capInternalWindows_iff] at hpointWindow
  rcases hpointWindow with
    ⟨edge, sourcePoint, hsourcePoint, hpointEq⟩
  have hsourceNotInterior :
      sourcePoint ∉
        interior
          (capInternalWindows (edgeSource edge.1) :
            Set CAPProjectionPlane) := by
    intro hsourceInterior
    have himageInterior :
        edgeAffine edge.1 sourcePoint ∈
          interior
            (capInternalWindows target :
              Set CAPProjectionPlane) := by
      have himageInteriorSet :
          edgeAffine edge.1 ''
              interior
                (capInternalWindows (edgeSource edge.1) :
                  Set CAPProjectionPlane) ⊆
            interior
              (edgeAffine edge.1 ''
                (capInternalWindows (edgeSource edge.1) :
                  Set CAPProjectionPlane)) :=
        (CAPWindowPrimitivity.isOpenMap_edgeAffine edge.1)
          |>.image_interior_subset _
      have htargetInterior :
          interior
              (edgeAffine edge.1 ''
                (capInternalWindows (edgeSource edge.1) :
                  Set CAPProjectionPlane)) ⊆
            interior
              (capInternalWindows target :
                Set CAPProjectionPlane) :=
        interior_mono (by
          simpa [edge.2] using
            CAPWindowPrimitivity.edgeAffine_image_subset edge.1)
      exact htargetInterior
        (himageInteriorSet
          ⟨sourcePoint, hsourceInterior, rfl⟩)
    exact hpointFrontier.2 (hpointEq ▸ himageInterior)
  have hsourceFrontier :
      sourcePoint ∈
        frontier
          (capInternalWindows (edgeSource edge.1) :
            Set CAPProjectionPlane) :=
    (mem_frontier_iff_notMem_interior hsourcePoint).2
      hsourceNotInterior
  rw [mem_iUnion]
  exact ⟨edge, sourcePoint, hsourceFrontier, hpointEq.symm⟩

/--
Every CAP component with nonempty interior contains one complete finite-word
cylinder in its interior.  In particular, the cylinder includes the whole
terminal component window, not merely one selected interior point.
-/
theorem exists_windowWordCylinder_subset_interior
    (target : CAPWindowClass)
    (hinterior :
      (interior
        (capInternalWindows target :
          Set CAPProjectionPlane)).Nonempty) :
    ∃ (depth : ℕ) (terminal : CAPWindowClass)
      (word : CAPWindowFiniteWord depth target terminal),
      windowWordCylinder word ⊆
        interior
          (capInternalWindows target :
            Set CAPProjectionPlane) := by
  obtain ⟨point, hpointInterior⟩ := hinterior
  obtain ⟨radius, hradiusPos, hball⟩ :=
    Metric.isOpen_iff.mp isOpen_interior
      point hpointInterior
  obtain ⟨address, htarget, hphase⟩ :=
    exists_windowAddressPhase_eq_of_mem
      target point (interior_subset hpointInterior)
  have hsmall :
      ∀ᶠ depth : ℕ in atTop,
        Metric.diam
            (windowWordCylinder
              (windowWordPrefix depth address)) <
          radius :=
    (tendsto_order.1
      (tendsto_diam_windowWordPrefixCylinder_zero
        address)).2 radius hradiusPos
  obtain ⟨depth, hdiameter⟩ := hsmall.exists
  let word := windowWordPrefix depth address
  have hpointCylinder :
      point ∈ windowWordCylinder word := by
    rw [← hphase]
    exact
      windowAddressPhase_mem_prefixCylinder
        depth address
  have hcylinderSubset :
      windowWordCylinder word ⊆
        interior
          (capInternalWindows
              (edgeTarget (address.1 0)) :
            Set CAPProjectionPlane) := by
    intro candidate hcandidate
    have hcandidateBall :
        candidate ∈ Metric.ball point radius := by
      rw [Metric.mem_ball]
      exact
        (Metric.dist_le_diam_of_mem
          (isCompact_windowWordCylinder word).isBounded
          hcandidate hpointCylinder).trans_lt
          hdiameter
    simpa [htarget] using hball hcandidateBall
  rw [← htarget]
  exact
    ⟨depth, edgeTarget (address.1 depth), word,
      hcylinderSubset⟩

/--
One seed interior therefore supplies an interior cylinder in every one of
the twenty-four oriented components.
-/
theorem all_components_have_interior_cylinder
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed :
          Set CAPProjectionPlane)).Nonempty) :
    ∀ target : CAPWindowClass,
      ∃ (depth : ℕ) (terminal : CAPWindowClass)
        (word : CAPWindowFiniteWord depth target terminal),
        windowWordCylinder word ⊆
          interior
            (capInternalWindows target :
              Set CAPProjectionPlane) := by
  intro target
  exact
    exists_windowWordCylinder_subset_interior
      target
      (CAPWindowPrimitivity.all_capInternalWindows_interior_nonempty_of_seed
        seed hseed target)

end
end CAPWindowInteriorCylinder
end HatHull
end EEPRH
