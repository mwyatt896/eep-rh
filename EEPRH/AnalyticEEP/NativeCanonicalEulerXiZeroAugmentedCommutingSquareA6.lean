import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroAugmentedAffineContinuousPromotionA5

/-!
# Gate A6: discrete augmented boundary/occurrence commuting square

The legacy `CAPPhysicalHullCoupling` asks for a jointly continuous action of
the connected physical plane on the totally disconnected hierarchy
transversal.  It is therefore not the type of the finite coordinate
permutation constructed in Gates A4--A5.  This file leaves that legacy type
unchanged and packages the finite statement under a separate discrete
interface.

The geometric side uses the literal `2430 x 180` collared cellular boundary.
An augmented face state consists of a collared face profile and the
independent stationary-`H` source fibre.  Its boundary is the collared
boundary of the face profile together with the unchanged source fibre.  The
occurrence side first inserts that fibre at the path-selected legal child and
then applies the exact A4 coordinate permutation.  The resulting square is
proved as an equality of top-level complex linear maps.

The complete collared face substitution is also retained.  It acts only on
the 180-face coordinate and leaves the affine source fibre stationary.  The
same square therefore holds after every finite substitution depth.

This is a discrete source-aware square.  It does not construct a continuous
physical-plane hull action, a contracted fractile realization, or an
independent 2430-edge substitution matrix.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroAugmentedCommutingSquareA6

open CAPDirectedEdgePairRefinement
open CAPDirectedEdgeCollarAmbiguity
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerCollaredAPTwoComplex
open NativeCanonicalEulerXiZeroAugmentedAffineContinuousPromotionA5
open NativeCanonicalEulerXiZeroAugmentedAffineEdgeCarrier
open NativeCanonicalEulerXiZeroAugmentedAffinePathTransportA4
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceSystemNode

noncomputable section

set_option maxRecDepth 100000

/-! ## Generator-local finite crosswalk -/

/-- The selected first source address is locally well typed as an `F/H`
pair for each of the three authenticated reverse phases.  Actual occurrence
transport is supplied independently by the A4 path certificate below. -/
def A6PolygonalSeedOccurs (phase : HMiddleReversePhase) : Prop :=
  (hMiddleFirstAddressStep phase).preservesFH

/-- Exact finite paired-address predicate.  It records preservation of the
ordered `F/H` terminal types and restricts the step to the authenticated
first or recurrent loop address from the primitive table. -/
def A6PolygonalPairRefines
    (phase : HMiddleReversePhase) (step : CAPFHAddressStep) : Prop :=
  step.preservesFH ∧
    (step = hMiddleFirstAddressStep phase ∨
      step = hMiddleLoopAddressStep phase)

/-- Local seed-address authentication, discharged by the primitive
generator lemma without evaluating the global carrier. -/
theorem a6PolygonalSeedOccurs
    (phase : HMiddleReversePhase) :
    A6PolygonalSeedOccurs phase := by
  exact hMiddleFirstAddressStep_preservesFH phase

/-- The first address is an authenticated local `F/H` refinement step. -/
theorem a6PolygonalFirstRefines
    (phase : HMiddleReversePhase) :
    A6PolygonalPairRefines phase
      (hMiddleFirstAddressStep phase) := by
  exact ⟨hMiddleFirstAddressStep_preservesFH phase, Or.inl rfl⟩

/-- The recurrent address is an authenticated local `F/H` refinement step. -/
theorem a6PolygonalLoopRefines
    (phase : HMiddleReversePhase) :
    A6PolygonalPairRefines phase
      (hMiddleLoopAddressStep phase) := by
  exact ⟨hMiddleLoopAddressStep_preservesFH phase, Or.inr rfl⟩

/-- Finite directed-pair address crosswalk used by the discrete interface.
It deliberately does not inhabit the legacy *physical fractile* crosswalk:
that stronger type asks for geometric data not present in the finite source
tables. -/
structure A6DiscreteDirectedEdgePairCrosswalk where
  seedAddressWellTyped :
    ∀ phase, A6PolygonalSeedOccurs phase
  firstRefines :
    ∀ phase,
      A6PolygonalPairRefines phase
        (hMiddleFirstAddressStep phase)
  loopRefines :
    ∀ phase,
      A6PolygonalPairRefines phase
        (hMiddleLoopAddressStep phase)

/-- The three local generator lemmas assemble into the discrete address
crosswalk without asserting contracted-fractile realization. -/
theorem a6PolygonalDirectedEdgePairCrosswalk :
    A6DiscreteDirectedEdgePairCrosswalk where
  seedAddressWellTyped := a6PolygonalSeedOccurs
  firstRefines := a6PolygonalFirstRefines
  loopRefines := a6PolygonalLoopRefines

/-! ## Independent discrete coupling interface -/

/-- Finite coupling data actually supplied by A4 and the primitive paired
incidence table.  Every field lives on a finite index type. -/
structure CAPDiscreteHullCoupling where
  occurrenceTransport :
    HMiddleReversePhase →
      ThetaProfileOccurrenceHilbert 0 →ₗ[ℂ]
        ThetaProfileOccurrenceHilbert 0
  occurrenceTransport_eq :
    ∀ phase,
      occurrenceTransport phase =
        (stationaryHAffineOccurrenceReindexCLM phase).toLinearMap
  selectedSeed_to_source :
    ∀ phase profile,
      occurrenceTransport phase
          (stationaryHAlternatePathSeed phase profile) =
        thetaSourceOccurrenceSeed profile
  seamRead_pathIndependent :
    ∀ p q,
      stationaryHCanonicalGlobalSeamRead p =
        stationaryHCanonicalGlobalSeamRead q
  pairCrosswalk :
    A6DiscreteDirectedEdgePairCrosswalk

/-- The exact A4 permutation and the local finite paired-address proofs give
an inhabitant of the new discrete interface. -/
def capDiscreteHullCoupling : CAPDiscreteHullCoupling where
  occurrenceTransport := fun phase =>
    (stationaryHAffineOccurrenceReindexCLM phase).toLinearMap
  occurrenceTransport_eq := fun _ => rfl
  selectedSeed_to_source := by
    intro phase profile
    change
      stationaryHAffineOccurrenceReindexCLM phase
          (stationaryHAlternatePathSeed phase profile) =
        thetaSourceOccurrenceSeed profile
    rw [stationaryHAffineOccurrenceReindexCLM_apply]
    exact stationaryHAlternatePathCoordinateTransport_seed phase profile
  seamRead_pathIndependent :=
    stationaryHCanonicalGlobalSeamRead_pathIndependent
  pairCrosswalk := a6PolygonalDirectedEdgePairCrosswalk

/-! ## Literal augmented rectangular boundary -/

/-- The 180-face state together with the independent affine source fibre. -/
abbrev A6AugmentedFaceState :=
  CollaredAPSourceProfileState × StationaryHSourceEdgeFiber

/-- The full rectangular collared boundary on the first coordinate, carrying
the affine source fibre unchanged. -/
def a6AugmentedCollaredBoundaryLinear :
    A6AugmentedFaceState →ₗ[ℂ] AugmentedAffineEdgeState where
  toFun state := (collaredAPBoundaryLinear state.1, state.2)
  map_add' left right := by
    ext <;> simp
  map_smul' scalar state := by
    ext <;> simp

@[simp]
theorem a6AugmentedCollaredBoundaryLinear_geometric
    (state : A6AugmentedFaceState) :
    (a6AugmentedCollaredBoundaryLinear state).1 =
      collaredAPBoundaryLinear state.1 :=
  rfl

@[simp]
theorem a6AugmentedCollaredBoundaryLinear_source
    (state : A6AugmentedFaceState) :
    (a6AugmentedCollaredBoundaryLinear state).2 = state.2 :=
  rfl

/-- Face-side crosswalk: insert the affine source at the exact legal child
selected by one primitive phase. -/
def a6AffineEdgeCrosswalkLinear
    (phase : HMiddleReversePhase) :
    A6AugmentedFaceState →ₗ[ℂ]
      ThetaProfileOccurrenceHilbert 0 where
  toFun state := stationaryHAlternatePathSeed phase state.2
  map_add' left right := by
    apply PiLp.ext
    intro patch
    classical
    by_cases hpatch :
        patch = stationaryHAlternatePathOccurrence phase
    · simp [stationaryHAlternatePathSeed, hpatch]
    · simp [stationaryHAlternatePathSeed, hpatch]
  map_smul' scalar state := by
    apply PiLp.ext
    intro patch
    simp [stationaryHAlternatePathSeed]

/-- The discrete occurrence boundary is the A4 finite coordinate
permutation, expressed as a linear map. -/
def a6OccurrenceBoundaryLinear
    (phase : HMiddleReversePhase) :
    ThetaProfileOccurrenceHilbert 0 →ₗ[ℂ]
      ThetaProfileOccurrenceHilbert 0 :=
  capDiscreteHullCoupling.occurrenceTransport phase

/-! ## The augmented rectangular commuting square -/

/-- Generator-first form of the square.  The literal rectangular boundary
and the path-local occurrence insertion have the same transported read. -/
theorem a6AugmentedCommutingSquare_apply
    (phase : HMiddleReversePhase)
    (state : A6AugmentedFaceState) :
    stationaryHAffineContinuousPromotion phase
        (a6AugmentedCollaredBoundaryLinear state) =
      a6OccurrenceBoundaryLinear phase
        (a6AffineEdgeCrosswalkLinear phase state) := by
  rw [stationaryHAffineContinuousPromotion_apply]
  exact
    (capDiscreteHullCoupling.selectedSeed_to_source
      phase state.2).symm

/-- Operator form requested by Gate A6:
`M_aff ∘ ∂₂_aug = ∂_occ ∘ M_aff_edge`.

Both sides are top-level complex linear-map compositions; no elementwise
boundary array is unfolded in the statement. -/
theorem a6AugmentedCommutingSquare :
    ∀ phase : HMiddleReversePhase,
      (stationaryHAffineContinuousPromotion phase).toLinearMap.comp
          a6AugmentedCollaredBoundaryLinear =
        (a6OccurrenceBoundaryLinear phase).comp
          (a6AffineEdgeCrosswalkLinear phase) := by
  intro phase
  apply LinearMap.ext
  intro state
  exact a6AugmentedCommutingSquare_apply phase state

/-! ## Complete face substitution and every finite depth -/

/-- The complete collared `S₂` on the 180-face coordinate, with the affine
source port held stationary. -/
def a6AugmentedFaceRefinementLinear :
    A6AugmentedFaceState →ₗ[ℂ] A6AugmentedFaceState where
  toFun state := (collaredAPTopologicalInflationLinear state.1, state.2)
  map_add' left right := by
    ext <;> simp
  map_smul' scalar state := by
    ext <;> simp

@[simp]
theorem a6AugmentedFaceRefinementLinear_face
    (state : A6AugmentedFaceState) :
    (a6AugmentedFaceRefinementLinear state).1 =
      collaredAPTopologicalInflationLinear state.1 :=
  rfl

@[simp]
theorem a6AugmentedFaceRefinementLinear_source
    (state : A6AugmentedFaceState) :
    (a6AugmentedFaceRefinementLinear state).2 = state.2 :=
  rfl

/-- Finite-depth iterate as a linear map on one fixed parent carrier. -/
def a6AugmentedFaceRefinementIterate :
    ℕ → A6AugmentedFaceState →ₗ[ℂ] A6AugmentedFaceState
  | 0 => LinearMap.id
  | depth + 1 =>
      a6AugmentedFaceRefinementLinear.comp
        (a6AugmentedFaceRefinementIterate depth)

@[simp]
theorem a6AugmentedFaceRefinementIterate_source
    (depth : ℕ) (state : A6AugmentedFaceState) :
    (a6AugmentedFaceRefinementIterate depth state).2 = state.2 := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      change (a6AugmentedFaceRefinementIterate depth state).2 = state.2
      exact ih

/-- The path insertion is invariant under the complete vertical face
refinement because the independent affine source fibre is stationary. -/
theorem a6AffineEdgeCrosswalk_refinement_naturality
    (phase : HMiddleReversePhase) :
    (a6AffineEdgeCrosswalkLinear phase).comp
        a6AugmentedFaceRefinementLinear =
      a6AffineEdgeCrosswalkLinear phase := by
  apply LinearMap.ext
  intro state
  rfl

/-- The augmented rectangular square after every finite substitution depth.
The 180-face coordinate is genuinely advanced by `S₂`; the stationary source
coordinate is transported by the exact A4 permutation. -/
theorem a6AugmentedCommutingSquare_allDepths
    (phase : HMiddleReversePhase) (depth : ℕ) :
    ((stationaryHAffineContinuousPromotion phase).toLinearMap.comp
        a6AugmentedCollaredBoundaryLinear).comp
          (a6AugmentedFaceRefinementIterate depth) =
      ((a6OccurrenceBoundaryLinear phase).comp
        (a6AffineEdgeCrosswalkLinear phase)).comp
          (a6AugmentedFaceRefinementIterate depth) := by
  rw [a6AugmentedCommutingSquare phase]

/-! ## Exact scope audit -/

/-- `M_aff` deliberately reads the independent affine source fibre and is
blind to the old geometric edge coordinate.  Consequently the square above
is a source-aware augmented square; it is not an independently derived
edge-substitution chain map. -/
theorem stationaryHAffineContinuousPromotion_geometric_blind
    (phase : HMiddleReversePhase)
    (left right : CollaredAPEdgeProfileState)
    (source : StationaryHSourceEdgeFiber) :
    stationaryHAffineContinuousPromotion phase (left, source) =
      stationaryHAffineContinuousPromotion phase (right, source) := by
  rw [stationaryHAffineContinuousPromotion_apply,
    stationaryHAffineContinuousPromotion_apply]

/-- A value of the old A5 target still contains the legacy continuous hull
coupling.  The new discrete certificate is intentionally not coerced into
that incompatible type. -/
theorem hasA5PhysicalHullFractileControl_implies_legacyCoupling
    (SeedOccurs : HMiddleReversePhase → Prop)
    (FractileRefines : HMiddleReversePhase → CAPFHAddressStep → Prop) :
    HasA5PhysicalHullFractileControl SeedOccurs FractileRefines →
      Nonempty CAPHierarchyTransversal.CAPPhysicalHullCoupling := by
  rintro ⟨control⟩
  exact ⟨control.hullCoupling⟩

end

end NativeCanonicalEulerXiZeroAugmentedCommutingSquareA6
end AnalyticEEP
end HatHull
end EEPRH
