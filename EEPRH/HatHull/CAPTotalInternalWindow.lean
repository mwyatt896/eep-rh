import EEPRH.HatHull.CAPInternalWindowCoding

/-!
# The total compact CAP internal window

The graph-directed CAP attractor has one nonempty compact component for each
of the twenty-four oriented metatile classes.  This file packages their
finite union as one nonempty compact set and proves its exact all-edge fixed
equation.

This is the abstract total attractor.  It is the correct formal target for a
later theorem identifying the published total window with a regular
hexagon.  No hexagon equality, interior, boundary, measure, or model-set
claim is made here.
-/

namespace EEPRH
namespace HatHull
namespace CAPTotalInternalWindow

open Set
open MetaTile
open CAPReturnFourierModule
open CAPAncestryTransversal
open CAPAncestryInternalPhase
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPInternalWindowCoding

noncomputable section

/-- One fixed oriented CAP class used only to witness nonemptiness. -/
def baseWindowClass : CAPWindowClass :=
  (H, 0)

/-- Finite union of all twenty-four compact internal-window components. -/
def capTotalInternalWindow :
    CAPInternalCompact where
  carrier :=
    ⋃ target : CAPWindowClass,
      (capInternalWindows target :
        Set CAPProjectionPlane)
  isCompact' := by
    apply isCompact_iUnion
    intro target
    exact (capInternalWindows target).isCompact
  nonempty' := by
    obtain ⟨point, hpoint⟩ :=
      (capInternalWindows baseWindowClass).nonempty
    refine ⟨point, ?_⟩
    rw [Set.mem_iUnion]
    exact ⟨baseWindowClass, hpoint⟩

@[simp] theorem mem_capTotalInternalWindow_iff
    (point : CAPProjectionPlane) :
    point ∈
        (capTotalInternalWindow :
          Set CAPProjectionPlane) ↔
      ∃ target : CAPWindowClass,
        point ∈ capInternalWindows target := by
  change
    point ∈
        (⋃ target : CAPWindowClass,
          (capInternalWindows target :
            Set CAPProjectionPlane)) ↔ _
  exact Set.mem_iUnion

/--
All-edge image of the compact component family, with edge multiplicities
forgotten at set level.
-/
def capAllEdgeInternalImage :
    Set CAPProjectionPlane :=
  ⋃ edge : CAPWindowEdge,
    edgeAffine edge ''
      (capInternalWindows
        (edgeSource edge) :
          Set CAPProjectionPlane)

/--
The total compact window is exactly the union of every authenticated affine
edge image.
-/
theorem capTotalInternalWindow_fixed :
    (capTotalInternalWindow :
        Set CAPProjectionPlane) =
      capAllEdgeInternalImage := by
  ext point
  constructor
  · intro hpoint
    rw [mem_capTotalInternalWindow_iff] at hpoint
    obtain ⟨target, htarget⟩ := hpoint
    obtain
      ⟨edge, sourcePoint, hsource, heq⟩ :=
        (mem_capInternalWindows_iff
          target point).1 htarget
    rw [capAllEdgeInternalImage,
      Set.mem_iUnion]
    exact
      ⟨edge.1,
        ⟨sourcePoint, hsource, heq.symm⟩⟩
  · intro hpoint
    rw [capAllEdgeInternalImage,
      Set.mem_iUnion] at hpoint
    obtain ⟨edge, sourcePoint, hsource, heq⟩ :=
      hpoint
    rw [mem_capTotalInternalWindow_iff]
    refine ⟨edgeTarget edge, ?_⟩
    exact
      (mem_capInternalWindows_iff
        (edgeTarget edge) point).2
        ⟨⟨edge, rfl⟩,
          sourcePoint, hsource, heq.symm⟩

/-- Every oriented component is contained in the total compact window. -/
theorem capInternalWindows_subset_total
    (target : CAPWindowClass) :
    (capInternalWindows target :
        Set CAPProjectionPlane) ⊆
      capTotalInternalWindow := by
  intro point hpoint
  rw [mem_capTotalInternalWindow_iff]
  exact ⟨target, hpoint⟩

/-- Every canonical outward ancestry phase lies in the total compact window. -/
theorem ancestryInternalPhase_mem_total
    (address : CAPAncestryAddress) :
    ancestryInternalPhase address ∈
      capTotalInternalWindow := by
  apply
    capInternalWindows_subset_total
      ((ancestryLetter address 0).step.child, 0)
  exact
    ancestryInternalPhase_mem_capInternalWindows
      address

/-- The total compact window is closed. -/
theorem isClosed_capTotalInternalWindow :
    IsClosed
      (capTotalInternalWindow :
        Set CAPProjectionPlane) :=
  capTotalInternalWindow.isCompact.isClosed

/-- The total compact window is bounded. -/
theorem isBounded_capTotalInternalWindow :
    Bornology.IsBounded
      (capTotalInternalWindow :
        Set CAPProjectionPlane) :=
  capTotalInternalWindow.isCompact.isBounded

end

end CAPTotalInternalWindow
end HatHull
end EEPRH
