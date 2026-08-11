import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroAugmentedAffinePathTransportA4
import EEPRH.HatHull.CAPHierarchyTransversal

/-!
# Gate A5: continuous promotion of the augmented stationary-H transport

Gate A4 constructed the exact finite occurrence permutation which transports
each legal alternate stationary-H child to the published source occurrence.
This file packages that permutation as a bounded complex-linear operator on
the complete occurrence `PiLp 2` carrier and composes it with the independent
source fibre of the augmented edge state.

The construction is an isometric coordinate reindexing.  It does not unfold
the logarithmic `L²` fibre, integrate a transported function, or enlarge
support with depth.  The promoted augmented operator has norm at most one and
its output is supported at the single authenticated stationary-H occurrence.
The bound is therefore parameter and depth independent.

The last section records the precise scope boundary.  Existing local physical
incidence suffices to identify the promoted source of every physical
augmented current.  A global restriction to the actual Hat hull and its
contracted fractile refinement still requires both the concrete
`CAPPhysicalHullCoupling` and the separately declared directed-edge-pair
physical crosswalk.  Neither datum is constructed by the current source
tables, so rectangular hull/refinement naturality is not asserted here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroAugmentedAffineContinuousPromotionA5

open CAPDirectedEdgeCollarAmbiguity
open CAPDirectedEdgePairRefinement
open CAPHierarchyTransversal
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerFusedHodgeDuhamelPositiveStokesTarget
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerXiZeroAugmentedAffineEdgeCarrier
open NativeCanonicalEulerXiZeroAugmentedAffinePathTransportA4
open NativeContinuousThetaCAPHilbertCarrier
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceSystemNode

noncomputable section

local instance a5LegalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-! ## Isometric promotion of the A4 occurrence permutation -/

/-- The A4 finite occurrence permutation, bundled as a complex-linear
isometric equivalence of the complete `PiLp 2` occurrence carrier. -/
def stationaryHAffineOccurrenceReindex
    (phase : HMiddleReversePhase) :
    ThetaProfileOccurrenceHilbert 0 ≃ₗᵢ[ℂ]
      ThetaProfileOccurrenceHilbert 0 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ
    ContinuousThetaCAPCoefficientHilbert
    (stationaryHAlternatePathOccurrenceEquiv phase)

/-- Continuous-linear form of the A4 coordinate transport. -/
def stationaryHAffineOccurrenceReindexCLM
    (phase : HMiddleReversePhase) :
    ThetaProfileOccurrenceHilbert 0 →L[ℂ]
      ThetaProfileOccurrenceHilbert 0 :=
  (stationaryHAffineOccurrenceReindex phase).toContinuousLinearEquiv
    |>.toContinuousLinearMap

/-- The bundled isometry is definitionally the raw A4 reindexing. -/
@[simp]
theorem stationaryHAffineOccurrenceReindexCLM_apply
    (phase : HMiddleReversePhase)
    (state : ThetaProfileOccurrenceHilbert 0) :
    stationaryHAffineOccurrenceReindexCLM phase state =
      stationaryHAlternatePathCoordinateTransport phase state := by
  apply PiLp.ext
  intro patch
  rfl

/-- The promoted occurrence reindexing is uniformly contractive.  In fact it
is an isometry; the inequality avoids requiring a nontriviality instance for
the entire dependent `PiLp` carrier. -/
theorem stationaryHAffineOccurrenceReindexCLM_norm_le_one
    (phase : HMiddleReversePhase) :
    ‖stationaryHAffineOccurrenceReindexCLM phase‖ ≤ 1 := by
  exact
    (stationaryHAffineOccurrenceReindex phase).toLinearIsometry
      |>.norm_toContinuousLinearMap_le

theorem stationaryHAffineOccurrenceReindexCLM_norm_map
    (phase : HMiddleReversePhase)
    (state : ThetaProfileOccurrenceHilbert 0) :
    ‖stationaryHAffineOccurrenceReindexCLM phase state‖ = ‖state‖ :=
  (stationaryHAffineOccurrenceReindex phase).norm_map state

/-! ## Path-specific source insertion -/

/-- Linear insertion of the complete stationary-H source fibre at the legal
occurrence selected by one alternate path. -/
def stationaryHAlternatePathInsertionLinear
    (phase : HMiddleReversePhase) :
    StationaryHSourceEdgeFiber →ₗ[ℂ]
      ThetaProfileOccurrenceHilbert 0 where
  toFun := stationaryHAlternatePathSeed phase
  map_add' := by
    intro left right
    apply PiLp.ext
    intro patch
    classical
    by_cases h : patch = stationaryHAlternatePathOccurrence phase
    · simp [stationaryHAlternatePathSeed, h]
    · simp [stationaryHAlternatePathSeed, h]
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro patch
    simp [stationaryHAlternatePathSeed]

/-- Each path-specific singleton insertion is isometric. -/
def stationaryHAlternatePathInsertion
    (phase : HMiddleReversePhase) :
    StationaryHSourceEdgeFiber →ₗᵢ[ℂ]
      ThetaProfileOccurrenceHilbert 0 :=
  LinearIsometry.mk (stationaryHAlternatePathInsertionLinear phase) (by
    intro profile
    exact PiLp.norm_single
      (β := fun _ : hierarchySystem.LegalPatch 2 =>
        ContinuousThetaCAPCoefficientHilbert)
      2 (stationaryHAlternatePathOccurrence phase) profile)

/-! ## Global continuous promotion on the flat augmented carrier -/

/-- `M_aff`: project the independent stationary-H source fibre from the flat
augmented edge carrier, insert it at the path-selected legal occurrence, and
apply the A4 coordinate isometry.  The legacy 2,430-edge coordinate is left
untouched and no old carrier is refactored. -/
def stationaryHAffineContinuousPromotion
    (phase : HMiddleReversePhase) :
    AugmentedAffineEdgeState →L[ℂ]
      ThetaProfileOccurrenceHilbert 0 :=
  (stationaryHAffineOccurrenceReindexCLM phase).comp
    ((stationaryHAlternatePathInsertion phase).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℂ CollaredAPEdgeProfileState
        StationaryHSourceEdgeFiber))

/-- The promoted map is the literal A4 transport of the selected path seed. -/
theorem stationaryHAffineContinuousPromotion_apply_A4
    (phase : HMiddleReversePhase)
    (state : AugmentedAffineEdgeState) :
    stationaryHAffineContinuousPromotion phase state =
      stationaryHAlternatePathCoordinateTransport phase
        (stationaryHAlternatePathSeed phase state.2) := by
  change
    stationaryHAffineOccurrenceReindexCLM phase
        ((stationaryHAlternatePathInsertion phase) state.2) = _
  rw [stationaryHAffineOccurrenceReindexCLM_apply]
  rfl

/-- Every path is promoted to the same authenticated stationary-H singleton. -/
@[simp]
theorem stationaryHAffineContinuousPromotion_apply
    (phase : HMiddleReversePhase)
    (state : AugmentedAffineEdgeState) :
    stationaryHAffineContinuousPromotion phase state =
      thetaSourceOccurrenceSeed state.2 := by
  rw [stationaryHAffineContinuousPromotion_apply_A4,
    stationaryHAlternatePathCoordinateTransport_seed]

/-- The continuous promotion is path independent on every augmented state,
not only on the canonical generator. -/
theorem stationaryHAffineContinuousPromotion_pathIndependent
    (state : AugmentedAffineEdgeState)
    (p q : HMiddleReversePhase) :
    stationaryHAffineContinuousPromotion p state =
      stationaryHAffineContinuousPromotion q state := by
  rw [stationaryHAffineContinuousPromotion_apply,
    stationaryHAffineContinuousPromotion_apply]

/-- Exact localized norm law: only the independent source fibre is read. -/
theorem norm_stationaryHAffineContinuousPromotion
    (phase : HMiddleReversePhase)
    (state : AugmentedAffineEdgeState) :
    ‖stationaryHAffineContinuousPromotion phase state‖ = ‖state.2‖ := by
  rw [stationaryHAffineContinuousPromotion_apply,
    norm_thetaSourceOccurrenceSeed]

/-- Uniform, depth-free and parameter-free operator-norm bound. -/
theorem stationaryHAffineContinuousPromotion_norm_le_one
    (phase : HMiddleReversePhase) :
    ‖stationaryHAffineContinuousPromotion phase‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro state
  rw [norm_stationaryHAffineContinuousPromotion, one_mul]
  exact norm_snd_le state

/-! ## Strict authenticated occurrence support -/

/-- The finite physical source subspace is the range of the published
stationary-H singleton insertion. -/
def StationaryHAuthenticatedBoundarySubspace :
    Submodule ℂ (ThetaProfileOccurrenceHilbert 0) :=
  LinearMap.range stationaryHSourceOccurrenceInsertionLinear

/-- The continuous promotion never leaks outside the authenticated singleton
occurrence subspace. -/
theorem stationaryHAffineContinuousPromotion_mem_authenticatedBoundary
    (phase : HMiddleReversePhase)
    (state : AugmentedAffineEdgeState) :
    stationaryHAffineContinuousPromotion phase state ∈
      StationaryHAuthenticatedBoundarySubspace := by
  rw [stationaryHAffineContinuousPromotion_apply]
  exact ⟨state.2, rfl⟩

/-- Coordinate form of the strict finite support cutoff. -/
theorem stationaryHAffineContinuousPromotion_apply_off_source
    (phase : HMiddleReversePhase)
    (state : AugmentedAffineEdgeState)
    (patch : hierarchySystem.LegalPatch 2)
    (hpatch : patch ≠ thetaSourceOccurrencePatch) :
    stationaryHAffineContinuousPromotion phase state patch = 0 := by
  rw [stationaryHAffineContinuousPromotion_apply]
  simp [thetaSourceOccurrenceSeed, hpatch]

/-! ## Existing physical incidence and the exact hull stop condition -/

/-- On every already-authenticated augmented physical current, `M_aff` reads
the literal cross-role theta source from the same shallow current. -/
theorem stationaryHAffineContinuousPromotion_of_physical
    {sigma tau : ℝ} (phase : HMiddleReversePhase)
    (current : AugmentedAffineEdgeCurrent sigma tau)
    (hphysical : IsPhysicalAugmentedAffineEdgeCurrent current) :
    stationaryHAffineContinuousPromotion phase current.edgeState =
      thetaSourceOccurrenceSeed
        (fusedCrossRoleThetaSourceProfile current.shallow.cutoff) := by
  rw [stationaryHAffineContinuousPromotion_apply]
  have hsource := hphysical.stationaryHSourceIncidence
  change current.edgeState.2 =
    fusedCrossRoleThetaSourceProfile current.shallow.cutoff at hsource
  rw [hsource]

/-- Exact external data required before the local A5 operator can be
restricted to the actual Hat hull and proved natural for contracted fractile
refinement.  This is a target interface, not an inhabited certificate. -/
structure A5PhysicalHullFractileControl
    (SeedOccurs : HMiddleReversePhase → Prop)
    (FractileRefines : HMiddleReversePhase → CAPFHAddressStep → Prop) where
  hullCoupling : CAPPhysicalHullCoupling
  pairCrosswalk :
    CAPDirectedEdgePairPhysicalCrosswalk SeedOccurs FractileRefines

/-- The full A5 hull/refinement assertion is deliberately parameterized by
the concrete geometric predicates it must authenticate.  Supplying arbitrary
predicates such as `True` is not accepted as physical hull control. -/
def HasA5PhysicalHullFractileControl
    (SeedOccurs : HMiddleReversePhase → Prop)
    (FractileRefines : HMiddleReversePhase → CAPFHAddressStep → Prop) : Prop :=
  Nonempty (A5PhysicalHullFractileControl SeedOccurs FractileRefines)

end

end NativeCanonicalEulerXiZeroAugmentedAffineContinuousPromotionA5
end AnalyticEEP
end HatHull
end EEPRH
