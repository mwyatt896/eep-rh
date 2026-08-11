import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroCrossClockIncidence
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceMemoryHilbert

/-!
# Augmented stationary-H affine edge carrier

The first cross-clock cocycle does not belong to the coherent K6.1
occurrence range.  This file adds the smallest non-breaking carrier capable
of retaining the missing source coordinate: a separate product of the
existing 2,430-edge collared profile and the complete stationary-H source
profile.

No existing K3--K6 type is changed.  Physical coupling is a separate
proposition.  Forgetting the new coordinates returns the literal K4 current,
and a physically coupled augmented state therefore returns the compiled K4
kernel state.

The final section constructs only the generator-local stationary-H read.  It
uses the published legal source occurrence, the existing boundary-role
transport, and the positive CAP promotion.  No alternate-child equality,
refinement square, telescope, closure, or RH conclusion is asserted.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroAugmentedAffineEdgeCarrier

open NativeCanonicalEulerCollaredAPDuhamelShallowCarrierK60B
open NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64
open NativeCanonicalEulerCollaredAPFaceDrivenK4
open NativeCanonicalEulerCollaredAPFaceDrivenK5
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerFusedHodgeRoleTransport
open NativeCanonicalEulerXiZeroCrossClockIncidence
open NativeContinuousThetaCAPHilbertCarrier
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceMemoryHilbert
open NativeProfileFaithfulHatThetaSourceSystemNode

noncomputable section

local instance augmentedAffineLegalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-! ## Gate A1: a flat independent wrapper -/

/-- The missing affine fibre retains one complete continuous CAP coefficient
profile.  The authenticated stationary-H occurrence is supplied by the
generator-local read below; arbitrary occurrence vectors are not stored in
this fibre. -/
abbrev StationaryHSourceEdgeFiber :=
  ContinuousThetaCAPCoefficientHilbert

/-- The old geometric edge state and the independent stationary-H source
fibre.  This is an ordinary product with the existing normed complex-module
instances; it does not replace `CollaredAPEdgeProfileState`. -/
abbrev AugmentedAffineEdgeState :=
  CollaredAPEdgeProfileState × StationaryHSourceEdgeFiber

/-- A shallow K6.0B current together with its two edge coordinates. -/
structure AugmentedAffineEdgeCurrent (sigma tau : ℝ) where
  shallow : CollaredDuhamelCurrent sigma tau
  edgeState : AugmentedAffineEdgeState

/-- The retained geometric edge coordinate. -/
def augmentedAffineGeometricEdge
    {sigma tau : ℝ} (current : AugmentedAffineEdgeCurrent sigma tau) :
    CollaredAPEdgeProfileState :=
  current.edgeState.1

/-- The independently retained complete stationary-H source profile. -/
def augmentedAffineStationaryHSource
    {sigma tau : ℝ} (current : AugmentedAffineEdgeCurrent sigma tau) :
    StationaryHSourceEdgeFiber :=
  current.edgeState.2

/-! ## Gate A2: physical incidence and exact forgetfulness -/

/-- Physicality remains a proposition over a flat record.  The geometric
coordinate is the literal K4 cellular row, while the new source fibre is the
already constructed cross-role theta source profile. -/
structure IsPhysicalAugmentedAffineEdgeCurrent
    {sigma tau : ℝ} (current : AugmentedAffineEdgeCurrent sigma tau) : Prop where
  shallowPhysical : IsPhysicalCollaredDuhamelCurrent current.shallow
  geometricIncidence :
    augmentedAffineGeometricEdge current =
      (faceDrivenCollaredAPK4
        (collaredDuhamelForgetK4 current.shallow)).cellularGraph
  stationaryHSourceIncidence :
    augmentedAffineStationaryHSource current =
      fusedCrossRoleThetaSourceProfile current.shallow.cutoff

/-- Promote an existing shallow current without changing it.  The new
coordinates are attached only in this independent wrapper. -/
def promoteCollaredDuhamelToAugmentedAffineEdge
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau)
    (source : StationaryHSourceEdgeFiber) :
    AugmentedAffineEdgeCurrent sigma tau where
  shallow := current
  edgeState :=
    ((faceDrivenCollaredAPK4
        (collaredDuhamelForgetK4 current)).cellularGraph,
      source)

/-- The canonical augmented current uses the existing canonical shallow
current and its already authenticated cross-role theta source profile. -/
def canonicalAugmentedAffineEdgeCurrent
    (sigma tau : ℝ) (radius depth : ℕ) :
    AugmentedAffineEdgeCurrent sigma tau :=
  let shallow := canonicalCollaredDuhamelCurrent sigma tau radius depth
  promoteCollaredDuhamelToAugmentedAffineEdge shallow
    (fusedCrossRoleThetaSourceProfile shallow.cutoff)

/-- The canonical augmented current satisfies every new coupling by
construction and the old shallow physicality theorem. -/
theorem canonicalAugmentedAffineEdgeCurrent_isPhysical
    (sigma tau : ℝ) (radius depth : ℕ) :
    IsPhysicalAugmentedAffineEdgeCurrent
      (canonicalAugmentedAffineEdgeCurrent sigma tau radius depth) := by
  constructor
  · exact canonicalCollaredDuhamelCurrent_isPhysical
      sigma tau radius depth
  · rfl
  · rfl

/-- Forgetting the augmented coordinates returns the literal existing K4
current, not an isomorphic surrogate. -/
def augmentedAffineForgetK4
    {sigma tau : ℝ} (current : AugmentedAffineEdgeCurrent sigma tau) :
    FaceDrivenCollaredAPK4Current sigma tau :=
  collaredDuhamelForgetK4 current.shallow

@[simp]
theorem augmentedAffineForgetK4_promote
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau)
    (source : StationaryHSourceEdgeFiber) :
    augmentedAffineForgetK4
        (promoteCollaredDuhamelToAugmentedAffineEdge current source) =
      collaredDuhamelForgetK4 current :=
  rfl

/-- Canonical backward compatibility with the complete K4 carrier. -/
theorem augmentedAffineForgetK4_canonical
    (sigma tau : ℝ) (radius depth : ℕ) :
    augmentedAffineForgetK4
        (canonicalAugmentedAffineEdgeCurrent sigma tau radius depth) =
      canonicalFaceDrivenCollaredAPK4Current
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius) depth := by
  exact collaredDuhamelForgetK4_canonical sigma tau radius depth

/-- Every physically coupled augmented state forgets into the exact K4
kernel; neither new coordinate changes an old equation. -/
theorem augmentedAffineForgetK4_eq_zero
    {sigma tau : ℝ} {current : AugmentedAffineEdgeCurrent sigma tau}
    (hphysical : IsPhysicalAugmentedAffineEdgeCurrent current) :
    faceDrivenCollaredAPK4 (augmentedAffineForgetK4 current) = 0 := by
  exact faceDrivenCollaredAPK4_forget_eq_zero
    hphysical.shallowPhysical

/-- The exact old K5 kernel state recovered from a physically coupled
augmented current. -/
def augmentedAffineForgetK5
    {sigma tau : ℝ} (current : AugmentedAffineEdgeCurrent sigma tau)
    (hphysical : IsPhysicalAugmentedAffineEdgeCurrent current) :
    FaceDrivenPhysicalKernelState sigma tau where
  current := augmentedAffineForgetK4 current
  kernel := augmentedAffineForgetK4_eq_zero hphysical

/-- The canonical forgotten K5 state is exactly the previously compiled
canonical K5 state. -/
theorem augmentedAffineForgetK5_canonical
    (sigma tau : ℝ) (radius depth : ℕ) :
    augmentedAffineForgetK5
        (canonicalAugmentedAffineEdgeCurrent sigma tau radius depth)
        (canonicalAugmentedAffineEdgeCurrent_isPhysical
          sigma tau radius depth) =
      canonicalFaceDrivenPhysicalKernelState
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius) depth := by
  unfold augmentedAffineForgetK5
  congr 1

/-! ## Gate A3 foundation: the generator-local stationary-H read -/

/-- Linear insertion of a complete profile at the published stationary-H
source occurrence. -/
def stationaryHSourceOccurrenceInsertionLinear :
    StationaryHSourceEdgeFiber →ₗ[ℂ]
      ThetaProfileOccurrenceHilbert 0 where
  toFun := thetaSourceOccurrenceSeed
  map_add' := thetaSourceOccurrenceSeed_add
  map_smul' := thetaSourceOccurrenceSeed_smul

/-- The published singleton insertion is isometric. -/
def stationaryHSourceOccurrenceInsertion :
    StationaryHSourceEdgeFiber →ₗᵢ[ℂ]
      ThetaProfileOccurrenceHilbert 0 :=
  LinearIsometry.mk stationaryHSourceOccurrenceInsertionLinear
    norm_thetaSourceOccurrenceSeed

/-- Generator-local `J_H`: insert at the authenticated stationary-H address,
transport the entire occurrence to the physical boundary role, and promote
every local CAP profile into the positive metric. -/
def stationaryHPositiveBoundaryRead :
    StationaryHSourceEdgeFiber →L[ℂ]
      PositiveThetaProfileOccurrenceHilbert 0 :=
  (positiveThetaProfileOccurrenceCLM 0).comp
    ((thetaProfileArithmeticScaleRoleTransport
        0 .archimedean .boundary).toContinuousLinearMap.comp
      stationaryHSourceOccurrenceInsertion.toContinuousLinearMap)

@[simp]
theorem stationaryHPositiveBoundaryRead_apply
    (profile : StationaryHSourceEdgeFiber) :
    stationaryHPositiveBoundaryRead profile =
      positiveThetaProfileOccurrence 0
        (thetaProfileArithmeticScaleRoleTransport
          0 .archimedean .boundary
            (thetaSourceOccurrenceSeed profile)) := by
  rw [show stationaryHPositiveBoundaryRead profile =
      positiveThetaProfileOccurrenceCLM 0
        (thetaProfileArithmeticScaleRoleTransport
          0 .archimedean .boundary
            (thetaSourceOccurrenceSeed profile)) from rfl]
  exact positiveThetaProfileOccurrenceCLM_apply 0 _

/-- On the canonical source fibre, the new generator-local read is exactly
the independently constructed K6.4 source occurrence. -/
theorem stationaryHPositiveBoundaryRead_canonical
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau) :
    stationaryHPositiveBoundaryRead
        (fusedCrossRoleThetaSourceProfile cutoff) =
      fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence cutoff := by
  rw [stationaryHPositiveBoundaryRead_apply]
  rfl

/-- The source projection of the canonical augmented current reads as the
literal K6.4 affine occurrence at the same analytic radius. -/
theorem stationaryHPositiveBoundaryRead_canonicalAugmented
    (sigma tau : ℝ) (radius depth : ℕ) :
    stationaryHPositiveBoundaryRead
        (augmentedAffineStationaryHSource
          (canonicalAugmentedAffineEdgeCurrent
            sigma tau radius depth)) =
      canonicalK64PositiveThetaSourceOccurrence sigma tau radius := by
  change
    stationaryHPositiveBoundaryRead
        (fusedCrossRoleThetaSourceProfile
          (canonicalFusedHodgeThetaCutoffNat sigma tau radius)) =
      fusedPositiveBoundaryRoleCrossRoleThetaSourceOccurrence
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius)
  exact stationaryHPositiveBoundaryRead_canonical _

end

end NativeCanonicalEulerXiZeroAugmentedAffineEdgeCarrier
end AnalyticEEP
end HatHull
end EEPRH
