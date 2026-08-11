import EEPRH.HatHull.CAPTotalInternalWindow

/-!
# Sixfold rotation covariance of the abstract CAP windows

The exact CAP occurrence table is stored in one reference orientation and
then rotated through the six orientation classes.  This file proves that the
unique compact graph-directed windows inherit that covariance.  The proof is
address-level: rotate every parent orientation in a legal backward address,
rotate every exact star digit, and pass to the convergent code.

No physical-hull, density, boundary, or model-set theorem is used.
-/

namespace EEPRH
namespace HatHull
namespace CAPInternalWindowRotation

open Set
open MetaTile
open CAPReturnFourierModule
open CAPSourceDisplacementTable
open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPAncestryPhaseCocycle
open CAPInternalWindowIFS
open CAPInternalWindowCoding
open CAPTotalInternalWindow
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-- Rotate the orientation label of one CAP window class. -/
def rotateWindowClass
    (rotation : Fin 6)
    (component : CAPWindowClass) : CAPWindowClass :=
  (component.1,
    addOrientation rotation component.2)

/-- Rotate the parent orientation of one occurrence edge. -/
def rotateWindowEdge
    (rotation : Fin 6)
    (edge : CAPWindowEdge) : CAPWindowEdge :=
  ⟨rotateWindowClass rotation edge.1, edge.2⟩

@[simp] theorem edgeSource_rotateWindowEdge
    (rotation : Fin 6)
    (edge : CAPWindowEdge) :
    edgeSource (rotateWindowEdge rotation edge) =
      rotateWindowClass rotation (edgeSource edge) :=
  rfl

theorem edgeTarget_rotateWindowEdge
    (rotation : Fin 6)
    (edge : CAPWindowEdge) :
    edgeTarget (rotateWindowEdge rotation edge) =
      rotateWindowClass rotation (edgeTarget edge) := by
  rcases edge with ⟨⟨kind, orientation⟩, slot⟩
  apply Prod.ext
  · rfl
  · apply Fin.ext
    simp [edgeTarget, rotateWindowEdge,
      rotateWindowClass, orientedChildClass,
      addOrientation, Nat.add_mod]
    omega

/-- The finite orientation action agrees with composition of star rotations. -/
theorem internalStarRotation_addOrientation
    (left right : Fin 6)
    (point : CAPProjectionPlane) :
    internalStarRotation
        (addOrientation left right) point =
      internalStarRotation left
        (internalStarRotation right point) := by
  change
    (internalStarRotate60^[
        (left.1 + right.1) % 6]) point =
      (internalStarRotate60^[left.1])
        ((internalStarRotate60^[right.1]) point)
  rw [← Function.iterate_add_apply]
  exact
    (show Function.IsPeriodicPt
        internalStarRotate60 6 point from
      internalStarRotateBy_six point)
      |>.iterate_mod_apply (left.1 + right.1)

/--
Rotating an occurrence label rotates its internal star translation by the
same amount.
-/
theorem edgeInternalTranslation_rotateWindowEdge
    (rotation : Fin 6)
    (edge : CAPWindowEdge) :
    edgeInternalTranslation
        (rotateWindowEdge rotation edge) =
      internalStarRotation rotation
        (edgeInternalTranslation edge) := by
  rcases edge with ⟨⟨kind, orientation⟩, slot⟩
  change
    capInternalProjection
        (capXi ^
            (addOrientation rotation orientation).1 *
          sourceChildDisplacementCoefficient kind slot) =
      internalStarRotation rotation
        (capInternalProjection
          (capXi ^ orientation.1 *
            sourceChildDisplacementCoefficient kind slot))
  rw [capInternalProjection_capXi_pow_mul,
    capInternalProjection_capXi_pow_mul]
  exact
    internalStarRotation_addOrientation
      rotation orientation
      (capInternalProjection
        (sourceChildDisplacementCoefficient kind slot))

/-- Rotate every occurrence edge in a legal backward address. -/
def rotateWindowAddress
    (rotation : Fin 6)
    (address : CAPWindowBackwardAddress) :
    CAPWindowBackwardAddress :=
  ⟨fun depth =>
      rotateWindowEdge rotation (address.1 depth),
    by
      intro depth
      rw [edgeSource_rotateWindowEdge,
        edgeTarget_rotateWindowEdge,
        address.2 depth]⟩

@[simp] theorem rotateWindowAddress_apply
    (rotation : Fin 6)
    (address : CAPWindowBackwardAddress)
    (depth : ℕ) :
    (rotateWindowAddress rotation address).1 depth =
      rotateWindowEdge rotation (address.1 depth) :=
  rfl

theorem windowAddressTerm_rotateWindowAddress
    (rotation : Fin 6)
    (address : CAPWindowBackwardAddress)
    (depth : ℕ) :
    windowAddressTerm depth
        (rotateWindowAddress rotation address) =
      internalStarRotation rotation
        (windowAddressTerm depth address) := by
  rw [windowAddressTerm, windowAddressTerm,
    rotateWindowAddress_apply,
    edgeInternalTranslation_rotateWindowEdge]
  exact
    (internalStarRotateBy_smul
      rotation.1 (etaConjReal ^ depth)
      (edgeInternalTranslation
        (address.1 depth))).symm

theorem windowAddressPartialSum_rotateWindowAddress
    (rotation : Fin 6)
    (address : CAPWindowBackwardAddress)
    (depth : ℕ) :
    windowAddressPartialSum depth
        (rotateWindowAddress rotation address) =
      internalStarRotation rotation
        (windowAddressPartialSum depth address) := by
  change
    (∑ index ∈ Finset.range depth,
        windowAddressTerm index
          (rotateWindowAddress rotation address)) =
      internalStarRotateBy rotation.1
        (∑ index ∈ Finset.range depth,
          windowAddressTerm index address)
  change
    (∑ index ∈ Finset.range depth,
        windowAddressTerm index
          (rotateWindowAddress rotation address)) =
      (internalStarRotateAddHom rotation.1)
        (∑ index ∈ Finset.range depth,
          windowAddressTerm index address)
  rw [_root_.map_sum]
  apply Finset.sum_congr rfl
  intro index hindex
  exact
    windowAddressTerm_rotateWindowAddress
      rotation address index

/-- The infinite star code rotates exactly with its occurrence address. -/
theorem windowAddressPhase_rotateWindowAddress
    (rotation : Fin 6)
    (address : CAPWindowBackwardAddress) :
    windowAddressPhase
        (rotateWindowAddress rotation address) =
      internalStarRotation rotation
        (windowAddressPhase address) := by
  have hrotated :=
    tendsto_windowAddressPartialSum
      (rotateWindowAddress rotation address)
  have hsource :=
    (continuous_internalStarRotation rotation).continuousAt
      |>.tendsto.comp
        (tendsto_windowAddressPartialSum address)
  have hfunctions :
      (fun depth =>
        windowAddressPartialSum depth
          (rotateWindowAddress rotation address)) =
        (fun depth =>
          internalStarRotation rotation
            (windowAddressPartialSum depth address)) := by
    funext depth
    exact
      windowAddressPartialSum_rotateWindowAddress
        rotation address depth
  rw [hfunctions] at hrotated
  exact tendsto_nhds_unique hrotated hsource

/--
Sixfold rotation sends each canonical component into the correspondingly
rotated component.
-/
theorem internalStarRotation_image_subset
    (rotation : Fin 6)
    (component : CAPWindowClass) :
    internalStarRotation rotation ''
        (capInternalWindows component :
          Set CAPProjectionPlane) ⊆
      (capInternalWindows
          (rotateWindowClass rotation component) :
        Set CAPProjectionPlane) := by
  rintro point ⟨sourcePoint, sourceMembership, rfl⟩
  obtain ⟨address, htarget, hphase⟩ :=
    exists_windowAddressPhase_eq_of_mem
      component sourcePoint sourceMembership
  rw [← hphase,
    ← windowAddressPhase_rotateWindowAddress]
  have membership :=
    windowAddressPhase_mem_capInternalWindows
      (rotateWindowAddress rotation address)
  rw [rotateWindowAddress_apply,
    edgeTarget_rotateWindowEdge, htarget] at membership
  exact membership

/-- Additive inverse of a sixfold orientation. -/
def inverseOrientation
    (rotation : Fin 6) : Fin 6 :=
  ⟨(6 - rotation.1) % 6,
    Nat.mod_lt _ (by decide)⟩

theorem addOrientation_inverse_left
    (rotation orientation : Fin 6) :
    addOrientation (inverseOrientation rotation)
        (addOrientation rotation orientation) =
      orientation := by
  apply Fin.ext
  simp [inverseOrientation, addOrientation]
  omega

theorem addOrientation_inverse_right
    (rotation : Fin 6) :
    addOrientation rotation
        (inverseOrientation rotation) = 0 := by
  apply Fin.ext
  simp [inverseOrientation, addOrientation]

theorem rotateWindowClass_inverse
    (rotation : Fin 6)
    (component : CAPWindowClass) :
    rotateWindowClass (inverseOrientation rotation)
        (rotateWindowClass rotation component) =
      component := by
  rcases component with ⟨kind, orientation⟩
  simp only [rotateWindowClass]
  rw [addOrientation_inverse_left]

theorem internalStarRotation_inverse
    (rotation : Fin 6)
    (point : CAPProjectionPlane) :
    internalStarRotation rotation
        (internalStarRotation
          (inverseOrientation rotation) point) =
      point := by
  rw [← internalStarRotation_addOrientation,
    addOrientation_inverse_right]
  rfl

/--
Exact sixfold covariance of every one of the twenty-four compact internal
windows.
-/
theorem internalStarRotation_image_capInternalWindows
    (rotation : Fin 6)
    (component : CAPWindowClass) :
    internalStarRotation rotation ''
        (capInternalWindows component :
          Set CAPProjectionPlane) =
      (capInternalWindows
          (rotateWindowClass rotation component) :
        Set CAPProjectionPlane) := by
  apply Set.Subset.antisymm
  · exact internalStarRotation_image_subset
      rotation component
  · intro point membership
    have inverseMembership :
        internalStarRotation
            (inverseOrientation rotation) point ∈
          (capInternalWindows component :
            Set CAPProjectionPlane) := by
      have rotated :=
        internalStarRotation_image_subset
          (inverseOrientation rotation)
          (rotateWindowClass rotation component)
          ⟨point, membership, rfl⟩
      simpa [rotateWindowClass_inverse] using rotated
    refine
      ⟨internalStarRotation
          (inverseOrientation rotation) point,
        inverseMembership, ?_⟩
    exact internalStarRotation_inverse rotation point

/--
The total CAP internal window is invariant under every one of the six
canonical star rotations.
-/
theorem internalStarRotation_image_capTotalInternalWindow
    (rotation : Fin 6) :
    internalStarRotation rotation ''
        (capTotalInternalWindow :
          Set CAPProjectionPlane) =
      (capTotalInternalWindow :
        Set CAPProjectionPlane) := by
  apply Set.Subset.antisymm
  · rintro point ⟨sourcePoint, sourceMembership, rfl⟩
    rw [mem_capTotalInternalWindow_iff] at sourceMembership ⊢
    obtain ⟨component, componentMembership⟩ :=
      sourceMembership
    refine
      ⟨rotateWindowClass rotation component, ?_⟩
    exact
      internalStarRotation_image_subset
        rotation component
        ⟨sourcePoint, componentMembership, rfl⟩
  · intro point membership
    refine
      ⟨internalStarRotation
          (inverseOrientation rotation) point, ?_, ?_⟩
    · rw [mem_capTotalInternalWindow_iff] at membership ⊢
      obtain ⟨component, componentMembership⟩ :=
        membership
      refine
        ⟨rotateWindowClass
            (inverseOrientation rotation) component,
          ?_⟩
      exact
        internalStarRotation_image_subset
          (inverseOrientation rotation) component
          ⟨point, componentMembership, rfl⟩
    · exact internalStarRotation_inverse rotation point

end

end CAPInternalWindowRotation
end HatHull
end EEPRH
