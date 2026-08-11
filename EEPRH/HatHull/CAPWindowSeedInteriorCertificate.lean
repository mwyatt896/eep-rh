import EEPRH.HatHull.CAPTotalInternalWindow
import EEPRH.HatHull.CAPWindowPrimitivity
import Mathlib.Topology.Baire.Lemmas

/-!
# Exact seed-interior certificates for the CAP internal windows

The authenticated CAP source table gives a unique compact graph-directed
attractor, and `CAPWindowPrimitivity` proves that nonempty interior of any
one component propagates to all twenty-four components.  This file closes
the remaining *logical* gaps around a seed certificate:

* nonempty interior of the total compact window forces nonempty interior of
  at least one component, by the Baire category theorem;
* hence total-window interior propagates to every component;
* an exact positive-radius ball contained in the total window is a sufficient
  finite certificate;
* alternatively, an exact compact candidate family satisfying the same
  graph-directed fixed equation, together with a positive-radius seed ball,
  is a sufficient finite certificate.  Banach uniqueness identifies that
  candidate with the canonical CAP windows.

The Baake--Gähler--Sadun source archive states that the total window is a
regular hexagon and that the `F` window contains six regular triangles, but
the archive does not provide exact vertices, a twenty-four-region polygon
ledger, a return-word subsystem, or a machine-checkable lower-inclusion
certificate.  Consequently this file does **not** instantiate either
certificate structure.  It makes the missing datum exact and prevents a
published picture or prose statement from being silently promoted to a
formal seed-interior theorem.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowSeedInteriorCertificate

open Set
open CAPCutAndProjectDensity
open CAPInternalWindowIFS
open CAPTotalInternalWindow
open CAPWindowPrimitivity

noncomputable section

/-! ## Total interior forces component interior -/

/--
If the finite union of the twenty-four closed CAP windows has nonempty
interior, at least one component has nonempty interior.

The closedness hypothesis needed by Baire is supplied by compactness of each
canonical component.  No measure or boundary-regularity theorem is used.
-/
theorem exists_component_interior_nonempty_of_total
    (hTotal :
      (interior
        (capTotalInternalWindow :
          Set CAPProjectionPlane)).Nonempty) :
    ∃ target : CAPWindowClass,
      (interior
        (capInternalWindows target :
          Set CAPProjectionPlane)).Nonempty := by
  by_contra hseed
  simp only [not_exists, Set.not_nonempty_iff_eq_empty] at hseed
  have hnowhere :
      ∀ target : CAPWindowClass,
        IsNowhereDense
          (capInternalWindows target :
            Set CAPProjectionPlane) := by
    intro target
    apply
      (capInternalWindows target).isCompact.isClosed.isNowhereDense_iff.mpr
    exact hseed target
  have hmeagreUnion :
      IsMeagre
        (⋃ target : CAPWindowClass,
          (capInternalWindows target :
            Set CAPProjectionPlane)) :=
    isMeagre_iUnion
      (fun target => (hnowhere target).isMeagre)
  have hsubset :
      interior
          (capTotalInternalWindow :
            Set CAPProjectionPlane) ⊆
        ⋃ target : CAPWindowClass,
          (capInternalWindows target :
            Set CAPProjectionPlane) := by
    intro point hpoint
    have hpointTotal :
        point ∈
          (capTotalInternalWindow :
            Set CAPProjectionPlane) :=
      interior_subset hpoint
    change
      point ∈
        ⋃ target : CAPWindowClass,
          (capInternalWindows target :
            Set CAPProjectionPlane)
      at hpointTotal
    exact hpointTotal
  exact
    (not_isMeagre_of_isOpen isOpen_interior hTotal)
      (hmeagreUnion.mono hsubset)

/--
Nonempty interior of the total compact CAP window propagates to all
twenty-four oriented components.
-/
theorem all_components_interior_nonempty_of_total
    (hTotal :
      (interior
        (capTotalInternalWindow :
          Set CAPProjectionPlane)).Nonempty) :
    ∀ target : CAPWindowClass,
      (interior
        (capInternalWindows target :
          Set CAPProjectionPlane)).Nonempty :=
  all_capInternalWindows_interior_nonempty_of_exists
    (exists_component_interior_nonempty_of_total hTotal)

/-! ## A direct exact ball certificate for the total window -/

/--
A finite exact certificate that the total CAP window has interior.

In a concrete reconstruction, `center` and `radius` should be exact
algebraic values, while `closedBall_subset_total` should be proved from an
exact polygon or return-word lower-inclusion certificate.  Merely reading a
ball from the published raster image is not an instance of this structure.
-/
structure CAPTotalWindowBallCertificate where
  center : CAPProjectionPlane
  radius : ℝ
  radius_pos : 0 < radius
  closedBall_subset_total :
    Metric.closedBall center radius ⊆
      (capTotalInternalWindow :
        Set CAPProjectionPlane)

/-- A total-window ball certificate proves nonempty total interior. -/
theorem CAPTotalWindowBallCertificate.total_interior_nonempty
    (certificate : CAPTotalWindowBallCertificate) :
    (interior
      (capTotalInternalWindow :
        Set CAPProjectionPlane)).Nonempty := by
  refine ⟨certificate.center, ?_⟩
  apply
    interior_mono certificate.closedBall_subset_total
  exact
    Metric.ball_subset_interior_closedBall
      (Metric.mem_ball_self certificate.radius_pos)

/-- A total-window ball certificate proves interior for every component. -/
theorem CAPTotalWindowBallCertificate.all_components_interior_nonempty
    (certificate : CAPTotalWindowBallCertificate) :
    ∀ target : CAPWindowClass,
      (interior
        (capInternalWindows target :
          Set CAPProjectionPlane)).Nonempty :=
  all_components_interior_nonempty_of_total
    certificate.total_interior_nonempty

/-! ## An exact graph-directed candidate-family certificate -/

/--
The strongest finite exact seed certificate supported by the current IFS.

A future polygonal reconstruction supplies twenty-four nonempty compact
candidate regions, verifies the exact graph-directed fixed equation using
finite algebraic polygon/return-word identities, and places one exact
positive-radius ball inside one candidate component.  Fixed-point uniqueness
then identifies the entire candidate family with `capInternalWindows`.
-/
structure CAPExactSeedFamilyCertificate where
  candidate : CAPWindowFamily
  fixed :
    capWindowHutchinson candidate = candidate
  seed : CAPWindowClass
  center : CAPProjectionPlane
  radius : ℝ
  radius_pos : 0 < radius
  closedBall_subset_seed :
    Metric.closedBall center radius ⊆
      (candidate seed : Set CAPProjectionPlane)

/-- Any exact fixed candidate family is the canonical CAP window family. -/
theorem CAPExactSeedFamilyCertificate.candidate_eq
    (certificate : CAPExactSeedFamilyCertificate) :
    certificate.candidate = capInternalWindows :=
  capInternalWindows_unique
    certificate.candidate certificate.fixed

/-- The seed ball transfers from the candidate family to the canonical one. -/
theorem CAPExactSeedFamilyCertificate.closedBall_subset_canonical_seed
    (certificate : CAPExactSeedFamilyCertificate) :
    Metric.closedBall certificate.center certificate.radius ⊆
      (capInternalWindows certificate.seed :
        Set CAPProjectionPlane) := by
  simpa [certificate.candidate_eq] using
    certificate.closedBall_subset_seed

/-- An exact fixed-family certificate proves nonempty seed interior. -/
theorem CAPExactSeedFamilyCertificate.seed_interior_nonempty
    (certificate : CAPExactSeedFamilyCertificate) :
    (interior
      (capInternalWindows certificate.seed :
        Set CAPProjectionPlane)).Nonempty := by
  refine ⟨certificate.center, ?_⟩
  apply
    interior_mono
      certificate.closedBall_subset_canonical_seed
  exact
    Metric.ball_subset_interior_closedBall
      (Metric.mem_ball_self certificate.radius_pos)

/--
An exact fixed-family certificate proves nonempty interior for all
twenty-four canonical CAP windows.
-/
theorem CAPExactSeedFamilyCertificate.all_components_interior_nonempty
    (certificate : CAPExactSeedFamilyCertificate) :
    ∀ target : CAPWindowClass,
      (interior
        (capInternalWindows target :
          Set CAPProjectionPlane)).Nonempty :=
  all_capInternalWindows_interior_nonempty_of_seed
    certificate.seed certificate.seed_interior_nonempty

end

end CAPWindowSeedInteriorCertificate
end HatHull
end EEPRH
