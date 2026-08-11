import EEPRH.HatHull.CAPFrontierProductiveBranchClosureExact

/-!
# Exact cross-component geometric-contact classification

The set-theoretic total CAP window is the union of twenty-four oriented
component windows.  The measure argument in `CAPWindowVolumeEquations`
isolates one cross-component premise: whenever two distinct component
windows meet, their zero-shift contact state must lie in the conservative
physical support envelope.

For the current envelope semantics this premise is automatic.  Every typed
support is the same authenticated closed ball, and a zero-shift state places
both balls at the origin.  This file proves the stronger statement that the
zero-shift state of *any* two components is a geometric contact, independently
of whether their internal windows meet.

Combining this classification with productive-branch closure leaves only the
boundary-null input in the older total-volume route.  The zero-shift
classification itself is symbolic and uses no native computation,
contact-table enumeration, internal-window approximation, or triangle
certificate.  The separately imported productive-branch closure does inherit
the authenticated 132-edge native digit facts; it does not inherit the
pending million-state source-triangle audit.
-/

namespace EEPRH
namespace HatHull
namespace CAPComponentGeometricContactClassification

open Set
open MeasureTheory
open CAPReturnFourierModule
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPGeometricContactBound
open CAPFiniteContactAutomaton
open CAPBoundaryDimensionCertificate
open CAPWindowVolumeEquations
open CAPDensityAlgebra
open CAPSiblingGeometricContactClassification
open CAPFrontierProductiveBranchClosureExact

noncomputable section

/-! ## Zero-shift component contacts -/

/--
Every zero-shift component contact lies in the conservative physical
support envelope.  The component colours do not enter the metric statement:
both support balls are centred at the origin.
-/
theorem componentContactState_geometricContact
    (left right : CAPWindowClass) :
    GeometricContact (componentContactState left right) := by
  rw [geometricContact_iff_physical_shift_norm_le]
  simp [componentContactState,
    capPolygonalEnvelopeRadius_nonnegative]

/--
Exact discharge of the cross-component classification premise used by the
set-theoretic total-window volume theorem.
-/
theorem exactNonemptyDistinctComponentClassification :
    NonemptyDistinctComponentClassification := by
  intro left right _hne _hnonempty
  exact componentContactState_geometricContact left right

/-!
## Exact productive carrier entry

The classification also gives a non-vacuous entry point into the productive
contact recursion.  This is the useful interface for the replacement
deleted-cylinder/boundary-null route: it does not mention the obstructed
legacy dimension-certificate type.
-/

/--
A nonempty cross-component intersection determines a productive contact
state canonically.
-/
def productiveComponentContactState
    {left right : CAPWindowClass}
    (hnonempty :
      ((capInternalWindows left : Set CAPProjectionPlane) ∩
        (capInternalWindows right : Set CAPProjectionPlane)).Nonempty) :
    ProductiveContactState :=
  ⟨componentContactState left right,
    (componentWindowOverlapLocus_nonempty_iff
      (componentContactState left right)).1 (by
        rwa [← componentWindow_inter_eq_overlapLocus]),
    componentContactState_geometricContact left right⟩

@[simp] theorem productiveComponentContactState_contact
    {left right : CAPWindowClass}
    (hnonempty :
      ((capInternalWindows left : Set CAPProjectionPlane) ∩
        (capInternalWindows right : Set CAPProjectionPlane)).Nonempty) :
    (productiveComponentContactState hnonempty).1 =
      componentContactState left right :=
  rfl

/--
Every nonempty cross-component overlap has the exact finite productive
graph-directed recursion, with productive closure supplied by the symbolic
physical-envelope theorem.
-/
theorem componentWindow_inter_eq_productiveBranches
    {left right : CAPWindowClass}
    (hnonempty :
      ((capInternalWindows left : Set CAPProjectionPlane) ∩
        (capInternalWindows right : Set CAPProjectionPlane)).Nonempty) :
    (capInternalWindows left : Set CAPProjectionPlane) ∩
        (capInternalWindows right : Set CAPProjectionPlane) =
      ⋃ target : ProductiveContactState,
        ⋃ edge : ProductiveContactEdge
            (productiveComponentContactState hnonempty) target,
          edge.branchLocus := by
  rw [componentWindow_inter_eq_overlapLocus]
  exact
    productiveContact_graphDirected
      exactProductiveBranchClosure
      (productiveComponentContactState hnonempty)

/-! ## Exact downstream interfaces -/

/--
With any boundary-dimension certificate for the productive contact carrier,
distinct component windows have planar-null intersection.  Productive
closure and component classification are now exact theorems rather than
premises of this interface.
-/
theorem volume_distinct_componentWindow_inter_eq_zero
    (certificate : BoundaryDimensionCertificate)
    (left right : CAPWindowClass)
    (hne : left ≠ right) :
    volume
        ((capInternalWindows left : Set CAPProjectionPlane) ∩
          (capInternalWindows right : Set CAPProjectionPlane)) = 0 :=
  volume_componentWindow_inter_eq_zero
    exactProductiveBranchClosure certificate
    exactNonemptyDistinctComponentClassification
    left right hne

/--
The older boundary-certificate route therefore gives exact pairwise
almost-everywhere disjointness of all twenty-four component windows with no
remaining contact or branch-closure hypothesis.
-/
theorem componentWindow_pairwise_aedisjoint_exact
    (certificate : BoundaryDimensionCertificate) :
    Pairwise (fun left right : CAPWindowClass =>
      AEDisjoint volume
        (capInternalWindows left : Set CAPProjectionPlane)
        (capInternalWindows right : Set CAPProjectionPlane)) :=
  componentWindow_pairwise_aedisjoint
    exactProductiveBranchClosure certificate
    exactNonemptyDistinctComponentClassification

/--
Consequently the total-window volume is the finite sum of its twenty-four
component volumes, conditional only on the boundary-dimension certificate
required by the older contact-automaton route.
-/
theorem volume_capTotalInternalWindow_eq_sum_components_exact
    (certificate : BoundaryDimensionCertificate) :
    volume
        (CAPTotalInternalWindow.capTotalInternalWindow :
          Set CAPProjectionPlane) =
      ∑ target : CAPWindowClass,
        volume
          (capInternalWindows target : Set CAPProjectionPlane) :=
  volume_capTotalInternalWindow_eq_sum_components
    exactProductiveBranchClosure certificate
    exactNonemptyDistinctComponentClassification

/--
The exact sibling classification and productive closure similarly reduce
the component-area Perron--Frobenius ray theorem to the same single boundary
input.  This wrapper records the fully discharged geometric side of that
older interface.
-/
theorem kindWindowVolumeReal_eq_smul_frequency_exact
    (certificate : BoundaryDimensionCertificate) :
    ∃ scale : ℝ,
      ∀ kind : MetaTile,
        kindWindowVolumeReal kind =
          scale * capMetatileFrequencyReal kind :=
  kindWindowVolumeReal_eq_smul_frequency
    exactProductiveBranchClosure certificate
    exactNonemptyDistinctSiblingClassification

end
end CAPComponentGeometricContactClassification
end HatHull
end EEPRH
