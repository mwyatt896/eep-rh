import EEPRH.HatHull.CAPComponentGeometricContactClassification
import EEPRH.HatHull.CAPInternalWindowCoding
import EEPRH.HatHull.CAPWindowBoundaryStrictDimension
import EEPRH.HatHull.CAPWindowInteriorDisjointness
import EEPRH.HatHull.CAPFWindowVolumeRigidity

/-!
# Volume consequences of the deleted-cylinder frontier theorem

The deleted-cylinder argument proves that one component with nonempty
interior forces every oriented CAP component frontier to have planar measure
zero.  This file records exactly what that new theorem does--and does not--
add to the volume ledger.

Three important local conclusions were already unconditional:

* distinct incoming sibling images are almost-everywhere disjoint;
* every one of the twenty-four component volume equations is exact; and
* the four kind-volume totals lie on the authenticated PF frequency ray.

For the *set-theoretic union* of the twenty-four differently coloured
components, one further statement is genuinely necessary: a point shared by
two distinct components must lie on the frontier of one of them.  The
conservative physical-envelope classification proves that every zero-shift
component pair is a `GeometricContact`; it does not prove this topological
frontier statement.  We therefore name the latter premise explicitly and
show that, together with one seed interior, it gives cross-component
almost-everywhere disjointness and exact total-volume additivity.

No native computation, triangle certificate, boundary-dimension certificate,
or internal-window approximation occurs here.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowDeletedCylinderVolumeConsequences

open scoped BigOperators
open Set
open MeasureTheory
open MetaTile
open CAPCutAndProjectDensity
open CAPDensityAlgebra
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open CAPWindowVolumeEquations
open CAPWindowInteriorDisjointness
open CAPWindowBoundaryStrictDimension
open CAPComponentGeometricContactClassification
open CAPFWindowVolumeRigidity
open AnalyticEEP
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-! ## Unconditional local volume ledger -/

/-- Distinct siblings are pairwise almost-everywhere disjoint unconditionally. -/
theorem exactSiblingImagePairwiseAEDisjoint
    (target : CAPWindowClass) :
    Pairwise (fun leftEdge rightEdge : IncomingEdge target =>
      AEDisjoint volume
        (SiblingImage leftEdge)
        (SiblingImage rightEdge)) :=
  siblingImage_pairwise_aedisjoint_unconditional target

/-- Exact graph-directed ENNReal volume equation for every component. -/
theorem exactComponentWindowVolumeEquation
    (target : CAPWindowClass) :
    volume
        (capInternalWindows target : Set CAPProjectionPlane) =
      ‖etaConjReal‖₊ ^ (2 : ℕ) *
        ∑ edge : IncomingEdge target,
          volume
            (capInternalWindows (edgeSource edge.1) :
              Set CAPProjectionPlane) :=
  volume_capInternalWindows_equation_unconditional target

/-- Exact graph-directed real volume equation for every component. -/
theorem exactComponentWindowVolumeRealEquation
    (target : CAPWindowClass) :
    componentWindowVolumeReal target =
      etaConjReal ^ 2 *
        ∑ edge : IncomingEdge target,
          componentWindowVolumeReal (edgeSource edge.1) :=
  componentWindowVolumeReal_equation_unconditional target

/-- The aggregate kind-volume vector is an exact PF eigenvector. -/
theorem exactKindWindowVolumeRealEigen
    (kind : MetaTile) :
    incidenceMassAction kindWindowVolumeReal kind =
      etaReal ^ 2 * kindWindowVolumeReal kind :=
  kindWindowVolumeReal_eigen_unconditional kind

/-- The aggregate kind-volume vector lies on the unique frequency ray. -/
theorem exactKindWindowVolumeRealFrequencyRay :
    ∃ scale : ℝ,
      ∀ kind : MetaTile,
        kindWindowVolumeReal kind =
          scale * capMetatileFrequencyReal kind :=
  kindWindowVolumeReal_eq_smul_frequency_unconditional

/-! ## The exact cross-component topological boundary -/

/--
Distinct component intersections are carried by the left component
frontier.  This is the minimal topological statement needed to convert
component-frontier nullity into cross-component area additivity.
-/
def DistinctComponentFrontierClassification : Prop :=
  ∀ (left right : CAPWindowClass),
    left ≠ right →
    (capInternalWindows left : Set CAPProjectionPlane) ∩
        (capInternalWindows right : Set CAPProjectionPlane) ⊆
      frontier
        (capInternalWindows left : Set CAPProjectionPlane)

/-- Equivalent interior-separation form of the cross-component boundary. -/
def DistinctComponentInteriorSeparation : Prop :=
  ∀ (left right : CAPWindowClass),
    left ≠ right →
    Disjoint
      (interior
        (capInternalWindows left : Set CAPProjectionPlane))
      (capInternalWindows right : Set CAPProjectionPlane)

/--
For the closed compact CAP components, frontier classification is exactly
one-sided interior separation.
-/
theorem distinctComponentFrontierClassification_iff_interiorSeparation :
    DistinctComponentFrontierClassification ↔
      DistinctComponentInteriorSeparation := by
  constructor
  · intro hfrontier left right hne
    rw [Set.disjoint_left]
    intro point hleft hright
    have hpointWindow :
        point ∈
          (capInternalWindows left : Set CAPProjectionPlane) :=
      interior_subset hleft
    have hpointFrontier :
        point ∈
          frontier
            (capInternalWindows left : Set CAPProjectionPlane) :=
      hfrontier left right hne ⟨hpointWindow, hright⟩
    exact
      ((mem_frontier_iff_notMem_interior hpointWindow).1
        hpointFrontier) hleft
  · intro hseparation left right hne point hpoint
    apply
      (mem_frontier_iff_notMem_interior hpoint.1).2
    intro hpointInterior
    exact
      Set.disjoint_left.mp
        (hseparation left right hne)
        hpointInterior hpoint.2

/-!
## Exact symbolic form of the remaining separation obligation

The coding theorem is surjective but intentionally noncanonical: boundary
points may have more than one backward address.  The condition actually
needed here is therefore not global address injectivity.  It is only that a
point lying in the *interior* of the component named by one address cannot
also be coded by an address with a different initial target.
-/

/--
Interior target uniqueness for the exact backward-address coding.  This is
strictly weaker than uniqueness of the whole address: two addresses may code
the same boundary point, or even the same interior point, provided that they
name the same initial component.
-/
def InteriorAddressTargetUniqueness : Prop :=
  ∀ (leftAddress rightAddress : CAPWindowBackwardAddress),
    windowAddressPhase leftAddress =
        windowAddressPhase rightAddress →
      windowAddressPhase leftAddress ∈
        interior
          (capInternalWindows
              (edgeTarget (leftAddress.1 0)) :
            Set CAPProjectionPlane) →
      edgeTarget (leftAddress.1 0) =
        edgeTarget (rightAddress.1 0)

/--
The one-sided component-interior separation problem is exactly interior
target uniqueness for the already proved surjective symbolic coding.  Thus
no stronger global recognizability or unique-address theorem is required,
but the existing noncanonical coding theorem alone does not close the gap.
-/
theorem distinctComponentInteriorSeparation_iff_interiorAddressTargetUniqueness :
    DistinctComponentInteriorSeparation ↔
      InteriorAddressTargetUniqueness := by
  constructor
  · intro hseparation leftAddress rightAddress hphase hleftInterior
    by_contra htargets
    have hrightWindow :
        windowAddressPhase leftAddress ∈
          (capInternalWindows
              (edgeTarget (rightAddress.1 0)) :
            Set CAPProjectionPlane) := by
      rw [hphase]
      exact
        windowAddressPhase_mem_capInternalWindows
          rightAddress
    exact
      Set.disjoint_left.mp
        (hseparation
          (edgeTarget (leftAddress.1 0))
          (edgeTarget (rightAddress.1 0))
          htargets)
        hleftInterior hrightWindow
  · intro htargets left right hne
    rw [Set.disjoint_left]
    intro point hleftInterior hrightWindow
    have hleftWindow :
        point ∈
          (capInternalWindows left : Set CAPProjectionPlane) :=
      interior_subset hleftInterior
    obtain ⟨leftAddress, hleftTarget, hleftPhase⟩ :=
      exists_windowAddressPhase_eq_of_mem
        left point hleftWindow
    obtain ⟨rightAddress, hrightTarget, hrightPhase⟩ :=
      exists_windowAddressPhase_eq_of_mem
        right point hrightWindow
    have hsamePhase :
        windowAddressPhase leftAddress =
          windowAddressPhase rightAddress :=
      hleftPhase.trans hrightPhase.symm
    have haddressInterior :
        windowAddressPhase leftAddress ∈
          interior
            (capInternalWindows
                (edgeTarget (leftAddress.1 0)) :
              Set CAPProjectionPlane) := by
      rw [hleftTarget, hleftPhase]
      exact hleftInterior
    have htargetEquality :=
      htargets
        leftAddress rightAddress hsamePhase haddressInterior
    apply hne
    calc
      left = edgeTarget (leftAddress.1 0) := hleftTarget.symm
      _ = edgeTarget (rightAddress.1 0) := htargetEquality
      _ = right := hrightTarget

/--
Equivalently, the deleted-cylinder frontier classification itself is exactly
interior target uniqueness for backward symbolic addresses.
-/
theorem distinctComponentFrontierClassification_iff_interiorAddressTargetUniqueness :
    DistinctComponentFrontierClassification ↔
      InteriorAddressTargetUniqueness :=
  distinctComponentFrontierClassification_iff_interiorSeparation.trans
    distinctComponentInteriorSeparation_iff_interiorAddressTargetUniqueness

/-!
The envelope theorem is deliberately kept adjacent to this boundary.  It
closes `NonemptyDistinctComponentClassification`, but its conclusion is
strictly weaker than `DistinctComponentFrontierClassification`.
-/
theorem exactEnvelopeComponentClassification :
    NonemptyDistinctComponentClassification :=
  exactNonemptyDistinctComponentClassification

/-! ## Seed-interior consequences once the topological boundary is supplied -/

/--
One seed interior plus cross-component frontier classification makes every
distinct component intersection planar-null.
-/
theorem volume_distinct_componentWindow_inter_eq_zero_of_seed
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed : Set CAPProjectionPlane)).Nonempty)
    (hfrontier : DistinctComponentFrontierClassification)
    (left right : CAPWindowClass)
    (hne : left ≠ right) :
    volume
        ((capInternalWindows left : Set CAPProjectionPlane) ∩
          (capInternalWindows right : Set CAPProjectionPlane)) = 0 :=
  measure_mono_null
    (hfrontier left right hne)
    (volume_componentFrontier_eq_zero_of_seed
      seed left hseed)

/-- Pairwise AE-disjointness of all component windows on the new route. -/
theorem componentWindow_pairwise_aedisjoint_of_seed
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed : Set CAPProjectionPlane)).Nonempty)
    (hfrontier : DistinctComponentFrontierClassification) :
    Pairwise (fun left right : CAPWindowClass =>
      AEDisjoint volume
        (capInternalWindows left : Set CAPProjectionPlane)
        (capInternalWindows right : Set CAPProjectionPlane)) := by
  intro left right hne
  exact
    volume_distinct_componentWindow_inter_eq_zero_of_seed
      seed hseed hfrontier left right hne

/--
Exact total-window component-sum volume on the deleted-cylinder route.
-/
theorem volume_capTotalInternalWindow_eq_sum_components_of_seed
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed : Set CAPProjectionPlane)).Nonempty)
    (hfrontier : DistinctComponentFrontierClassification) :
    volume
        (CAPTotalInternalWindow.capTotalInternalWindow :
          Set CAPProjectionPlane) =
      ∑ target : CAPWindowClass,
        volume
          (capInternalWindows target : Set CAPProjectionPlane) := by
  change
    volume
        (⋃ target : CAPWindowClass,
          (capInternalWindows target : Set CAPProjectionPlane)) = _
  rw [measure_iUnion₀
    (componentWindow_pairwise_aedisjoint_of_seed
      seed hseed hfrontier)
    (fun target =>
      (capInternalWindows target).isCompact.measurableSet
        |>.nullMeasurableSet)]
  exact tsum_fintype _

/-- Real-valued cross-component area additivity on the same route. -/
theorem crossComponentAreaAdditivity_of_seed
    (seed : CAPWindowClass)
    (hseed :
      (interior
        (capInternalWindows seed : Set CAPProjectionPlane)).Nonempty)
    (hfrontier : DistinctComponentFrontierClassification) :
    CrossComponentAreaAdditivity := by
  unfold CrossComponentAreaAdditivity componentMultiplicityVolumeReal
  rw [Measure.real_def,
    volume_capTotalInternalWindow_eq_sum_components_of_seed
      seed hseed hfrontier,
    ENNReal.toReal_sum]
  simp only [componentWindowVolumeReal, Measure.real_def]
  intro target _
  exact volume_capInternalWindows_ne_top target

end
end CAPWindowDeletedCylinderVolumeConsequences
end HatHull
end EEPRH
