import EEPRH.HatHull.CAPHierarchyTransversal
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# No nontrivial continuous plane action on the CAP hierarchy transversal

`CAPHierarchyAddress` is a closed subspace of a product of finite discrete
alphabets.  Although it is the correct compact hierarchy transversal, it
cannot itself be the physical translation hull.

Indeed, every continuous map from the connected physical plane `ℝ²` to the
hierarchy-address space is constant.  This is proved coordinatewise: each
hierarchy letter is discrete, so every continuous coordinate map out of the
preconnected plane is constant.

Consequently, every `CAPPhysicalRerooting` or
`CAPContinuousTranslationSystem` on this carrier is the trivial action.  A
nontrivial physical CAP hull must therefore add a continuous origin/puncture
coordinate, for example by a suspension or a local-pattern orbit closure.
-/

namespace EEPRH
namespace HatHull
namespace CAPHierarchyTransversal

open CAPTopologicalSpectrum

noncomputable section

/--
Every continuous map from the physical translation plane to the compact CAP
hierarchy transversal takes the same value at any two translations.
-/
theorem continuous_translationPlane_to_CAPHierarchyAddress_eq
    (map : TranslationPlane → CAPHierarchyAddress)
    (continuous_map : Continuous map)
    (left right : TranslationPlane) :
    map left = map right := by
  apply Subtype.ext
  funext index
  have continuous_coordinate :
      Continuous
        (fun translation : TranslationPlane =>
          (map translation).1 index) :=
    (continuous_apply index).comp
      (continuous_subtype_val.comp continuous_map)
  exact
    PreconnectedSpace.constant
      (α := TranslationPlane)
      inferInstance
      continuous_coordinate

/--
Every continuous map from the connected physical plane to
`CAPHierarchyAddress` is constant.
-/
theorem continuous_translationPlane_to_CAPHierarchyAddress_constant
    (map : TranslationPlane → CAPHierarchyAddress)
    (continuous_map : Continuous map) :
    ∀ left right, map left = map right := by
  intro left right
  exact
    continuous_translationPlane_to_CAPHierarchyAddress_eq
      map continuous_map left right

/--
Any continuous physical re-rooting operation on the hierarchy transversal is
pointwise trivial.

Only continuity and the zero-translation law are needed; the additive action
law plays no role in the obstruction.
-/
theorem CAPPhysicalRerooting.reroot_eq
    (rerooting : CAPPhysicalRerooting)
    (translation : TranslationPlane)
    (address : CAPHierarchyAddress) :
    rerooting.reroot translation address = address := by
  have continuous_fixed_address :
      Continuous
        (fun displacement : TranslationPlane =>
          rerooting.reroot displacement address) :=
    rerooting.continuous_reroot.comp
      (continuous_id.prodMk continuous_const)
  calc
    rerooting.reroot translation address =
        rerooting.reroot 0 address :=
      continuous_translationPlane_to_CAPHierarchyAddress_eq
        (fun displacement =>
          rerooting.reroot displacement address)
        continuous_fixed_address
        translation
        0
    _ = address := rerooting.reroot_zero address

/--
The same obstruction stated for the packaged continuous translation-system
interface: every purported physical translation fixes every hierarchy
address.
-/
theorem CAPContinuousTranslationSystem.translate_eq
    (system : CAPContinuousTranslationSystem)
    (translation : TranslationPlane)
    (address : CAPHierarchyAddress) :
    system.translate translation address = address := by
  have continuous_fixed_address :
      Continuous
        (fun displacement : TranslationPlane =>
          system.translate displacement address) :=
    system.continuous_translate.comp
      (continuous_id.prodMk continuous_const)
  calc
    system.translate translation address =
        system.translate 0 address :=
      continuous_translationPlane_to_CAPHierarchyAddress_eq
        (fun displacement =>
          system.translate displacement address)
        continuous_fixed_address
        translation
        0
    _ = address := system.translate_zero address

end

end CAPHierarchyTransversal
end HatHull
end EEPRH
