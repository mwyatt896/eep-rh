import EEPRH.AnalyticEEP.NativeEulerCAPSourceOccurrenceBlock
import EEPRH.AnalyticEEP.NativeHilbertFoldObstruction

/-!
# A concrete primitive-source occurrence candidate

This file constructs the first explicit bridge from the nonlinear five-role
Euler Fold source to the positive legal-Hat occurrence carrier.

The complete finite source is inserted at an authenticated hierarchy patch.
Its visible PF component is removed, leaving an actual occurrence detail in
the kernel of coarsening.  Adding that detail to the legal refinement of the
weighted Mellin output produces a concrete occurrence state whose visible
coarsening is correct by construction.

No detail coefficient is chosen from a norm deficit.  The exact remaining
finite identity is instead exposed as `PrimitiveSourceOccurrenceEnergyMatch`:
the norm of this source-derived incidence detail must equal the residual in
the source-facing Green identity.  The file proves that this identity is
equivalent to the concrete candidate being a full
`EulerSourceOccurrenceRealization`.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPPrimitiveSourceOccurrenceCandidate

open scoped BigOperators RealInnerProductSpace
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPBoundaryGreenIdentity
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPSourceFacingColligation
open NativeEulerCAPSourceOccurrenceBlock
open NativeEulerCAPTileFirst
open NativeEulerMellinCellwiseEmbedding
open NativeHilbertFoldObstruction
open NativeHatFrequencyModule
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiMellinSelectionBoundary
open MetaTile

noncomputable section

local instance legalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-- Sum the five typed source roles before representing them as a Hat mode. -/
def finiteEulerJunctionSourceAmplitude
    (cutoff : ℕ) (point : SpectralPoint) : PhaseScalar :=
  ∑ kind : EulerCAPCellKind,
    (finiteEulerCAPJunctionSource cutoff
      (spectralPointComplex point) kind 0 +
     finiteEulerCAPJunctionSource cutoff
      (spectralPointComplex point) kind 1)

/-- Spectral coefficient carried by the complete finite Euler source. -/
def finiteEulerJunctionSourceMode
    (cutoff : ℕ) (point : SpectralPoint) : SpectralHatHilbert :=
  traceMode (finiteEulerJunctionSourceAmplitude cutoff point)

/-- Authenticated stationary occurrence at the child depth used by the seed. -/
def sourceOccurrencePatch (depth : ℕ) :
    hierarchySystem.LegalPatch depth.succ.succ :=
  ⟨stationaryHPrefix depth.succ.succ,
    stationaryHPrefix_legal depth.succ.succ⟩

/-- Insert the complete five-role source at one genuine legal occurrence. -/
def primitiveEulerSourceOccurrenceSeed
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    MellinCAPHilbert depth.succ :=
  PiLp.single 2 (sourceOccurrencePatch depth)
    (finiteEulerJunctionSourceMode cutoff point)

/-! ## Exact one-cell incidence coefficient -/

/-- At the first nonempty level, the authenticated source occurrence is the
explicit stationary `H` child used in the published substitution tower. -/
theorem sourceOccurrencePatch_zero :
    sourceOccurrencePatch 0 = stationaryHLegalPatchTwo := by
  apply Subtype.ext
  funext index
  fin_cases index <;> rfl

/-- The first source occurrence has the expected parent/slot address. -/
theorem sourceOccurrencePatch_zero_address :
    legalPatchSuccEquiv 0 (sourceOccurrencePatch 0) =
      ⟨stationaryHLegalPatchOne, hSlotZero⟩ := by
  rw [sourceOccurrencePatch_zero]
  change
    legalPatchSuccEquiv 0
        ((legalPatchSuccEquiv 0).symm
          ⟨stationaryHLegalPatchOne, hSlotZero⟩) =
      ⟨stationaryHLegalPatchOne, hSlotZero⟩
  exact
    (legalPatchSuccEquiv 0).apply_symm_apply
      ⟨stationaryHLegalPatchOne, hSlotZero⟩

/-- The authenticated root patch used by `J₀` is the stationary parent of
the source occurrence. -/
theorem mellinCAPRootPatch_eq_stationaryHLegalPatchOne :
    mellinCAPRootPatch = stationaryHLegalPatchOne := by
  rfl

/-- The adjoint PF coarsening of one source occurrence is exactly its parent
singleton multiplied by the square root of the declared child probability. -/
theorem mellinOccurrenceP_primitiveEulerSourceOccurrenceSeed_zero
    (cutoff : ℕ) (point : SpectralPoint) :
    mellinOccurrenceP 0
        (primitiveEulerSourceOccurrenceSeed cutoff point 0) =
      Real.sqrt (slotProbability H hSlotZero) •
        mellinCAPJ 0 (finiteEulerJunctionSourceMode cutoff point) := by
  apply ext_inner_right ℝ
  intro test
  unfold mellinOccurrenceP
  rw [ContinuousLinearMap.adjoint_inner_left]
  unfold primitiveEulerSourceOccurrenceSeed
  rw [PiLp.inner_apply]
  have hsum :
      (∑ patch : hierarchySystem.LegalPatch 2,
        inner ℝ
          ((PiLp.single 2 (sourceOccurrencePatch 0)
            (finiteEulerJunctionSourceMode cutoff point) :
              MellinCAPHilbert 1) patch)
          ((mellinCAPPureRefineIsometry 0).toContinuousLinearMap
            test patch)) =
        inner ℝ
          (finiteEulerJunctionSourceMode cutoff point)
          ((mellinCAPPureRefineIsometry 0).toContinuousLinearMap
            test (sourceOccurrencePatch 0)) := by
    rw [Finset.sum_eq_single (sourceOccurrencePatch 0)]
    · simp [PiLp.single_apply]
    · intro patch _ hpatch
      simp [PiLp.single_apply, hpatch]
    · simp
  rw [hsum]
  change
    inner ℝ
        (finiteEulerJunctionSourceMode cutoff point)
        (mellinCAPPureRefine 0 test (sourceOccurrencePatch 0)) = _
  rw [mellinCAPPureRefine_apply, sourceOccurrencePatch_zero_address]
  change
    inner ℝ
        (finiteEulerJunctionSourceMode cutoff point)
        (Real.sqrt (slotProbability H hSlotZero) •
          test stationaryHLegalPatchOne) =
      inner ℝ
        (Real.sqrt (slotProbability H hSlotZero) •
          mellinCAPJ 0
            (finiteEulerJunctionSourceMode cutoff point))
        test
  rw [inner_smul_right, inner_smul_left]
  change
    Real.sqrt (slotProbability H hSlotZero) *
        inner ℝ
          (finiteEulerJunctionSourceMode cutoff point)
          (test stationaryHLegalPatchOne) =
      Real.sqrt (slotProbability H hSlotZero) *
        inner ℝ
          (mellinCAPJ 0
            (finiteEulerJunctionSourceMode cutoff point))
          test
  congr 1
  change
    inner ℝ
        (finiteEulerJunctionSourceMode cutoff point)
        (test stationaryHLegalPatchOne) =
      inner ℝ
        (PiLp.single 2 mellinCAPRootPatch
          (finiteEulerJunctionSourceMode cutoff point))
        test
  have hroot :
      inner ℝ
          (PiLp.single 2 mellinCAPRootPatch
            (finiteEulerJunctionSourceMode cutoff point) :
              MellinCAPHilbert 0)
          test =
        inner ℝ
          (finiteEulerJunctionSourceMode cutoff point)
          (test mellinCAPRootPatch) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single mellinCAPRootPatch]
    · simp
    · intro patch _ hpatch
      simp [hpatch]
    · simp
  rw [hroot, mellinCAPRootPatch_eq_stationaryHLegalPatchOne]

/-- Every primitive occurrence detail is killed by parent coarsening. -/
@[simp]
theorem mellinOccurrenceP_detail
    (depth : ℕ) (state : MellinCAPHilbert depth.succ) :
    mellinOccurrenceP depth
        (mellinOccurrenceDetail depth state) = 0 := by
  unfold mellinOccurrenceDetail mellinOccurrenceVisible
  rw [map_sub, ContinuousLinearMap.comp_apply]
  have hPW :=
    mellinOccurrenceP_W depth (mellinOccurrenceP depth state)
  have hPW' :
      mellinOccurrenceP depth
          ((mellinCAPPureRefineIsometry depth).toContinuousLinearMap
            (mellinOccurrenceP depth state)) =
        mellinOccurrenceP depth state := by
    change
      mellinOccurrenceP depth
          (mellinCAPPureRefineIsometry depth
            (mellinOccurrenceP depth state)) =
        mellinOccurrenceP depth state
    exact hPW
  change
    mellinOccurrenceP depth state -
        mellinOccurrenceP depth
          ((mellinCAPPureRefineIsometry depth).toContinuousLinearMap
            (mellinOccurrenceP depth state)) = 0
  rw [hPW']
  exact sub_self _

/-- The source seed's genuinely incidence-derived orthogonal component. -/
def primitiveEulerSourceOccurrenceDetail
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    MellinCAPHilbert depth.succ :=
  mellinOccurrenceDetail depth
    (primitiveEulerSourceOccurrenceSeed cutoff point depth)

/--
The source detail at one authenticated `H` child has the exact PF-incidence
energy `(1-p)‖q‖²`.  This is the promised closed formula for the left side of
the source/Green match; it is derived solely from the published child
probability and orthogonal PF coarsening.
-/
theorem primitiveEulerSourceOccurrenceDetail_zero_energy
    (cutoff : ℕ) (point : SpectralPoint) :
    ‖primitiveEulerSourceOccurrenceDetail cutoff point 0‖ ^ 2 =
      (1 - slotProbability H hSlotZero) *
        ‖finiteEulerJunctionSourceMode cutoff point‖ ^ 2 := by
  have henergy :=
    mellinOccurrence_energy 0
      (primitiveEulerSourceOccurrenceSeed cutoff point 0)
  have hseed :
      ‖primitiveEulerSourceOccurrenceSeed cutoff point 0‖ =
        ‖finiteEulerJunctionSourceMode cutoff point‖ := by
    unfold primitiveEulerSourceOccurrenceSeed
    exact
      PiLp.norm_single
        (β := fun _ : hierarchySystem.LegalPatch 2 =>
          SpectralHatHilbert)
        2 (sourceOccurrencePatch 0)
        (finiteEulerJunctionSourceMode cutoff point)
  have hvisible :
      ‖mellinOccurrenceVisible 0
          (primitiveEulerSourceOccurrenceSeed cutoff point 0)‖ =
        Real.sqrt (slotProbability H hSlotZero) *
          ‖finiteEulerJunctionSourceMode cutoff point‖ := by
    unfold mellinOccurrenceVisible
    rw [ContinuousLinearMap.comp_apply,
      mellinOccurrenceP_primitiveEulerSourceOccurrenceSeed_zero]
    change
      ‖mellinCAPPureRefineIsometry 0
          (Real.sqrt (slotProbability H hSlotZero) •
            mellinCAPJ 0
              (finiteEulerJunctionSourceMode cutoff point))‖ = _
    rw [(mellinCAPPureRefineIsometry 0).norm_map,
      norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_mellinCAPJ]
  have hsquare :=
    Real.sq_sqrt (slotProbability_pos H hSlotZero).le
  change
    ‖mellinOccurrenceDetail 0
        (primitiveEulerSourceOccurrenceSeed cutoff point 0)‖ ^ 2 = _
  rw [hseed, hvisible] at henergy
  nlinarith

/-- The source-derived detail is invisible to the parent readout. -/
@[simp]
theorem primitiveEulerSourceOccurrenceDetail_coarsening
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    mellinOccurrenceP depth
        (primitiveEulerSourceOccurrenceDetail cutoff point depth) = 0 := by
  simp [primitiveEulerSourceOccurrenceDetail]

/--
Concrete candidate: legally refine the weighted visible output and add only
the orthogonal occurrence detail generated by the five-role source.
-/
def primitiveEulerSourceOccurrenceCandidate
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ)
    (state : SpectralHatHilbert) : MellinCAPHilbert depth.succ :=
  primitiveUnweightedOccurrence depth
      (spectralForwardHierarchyTransfer point state) +
    primitiveEulerSourceOccurrenceDetail cutoff point depth

/-- Coarsening the candidate is exactly the weighted Mellin/Hat readout. -/
@[simp]
theorem primitiveEulerSourceOccurrenceCandidate_coarsening
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ)
    (state : SpectralHatHilbert) :
    mellinOccurrenceP depth
        (primitiveEulerSourceOccurrenceCandidate
          cutoff point depth state) =
      mellinCAPJ depth
        (spectralForwardHierarchyTransfer point state) := by
  simp [primitiveEulerSourceOccurrenceCandidate]

/-- The candidate's occurrence detail is exactly the source-derived detail. -/
@[simp]
theorem primitiveEulerSourceOccurrenceCandidate_detail
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ)
    (state : SpectralHatHilbert) :
    mellinOccurrenceDetail depth
        (primitiveEulerSourceOccurrenceCandidate
          cutoff point depth state) =
      primitiveEulerSourceOccurrenceDetail cutoff point depth := by
  unfold mellinOccurrenceDetail mellinOccurrenceVisible
  rw [ContinuousLinearMap.comp_apply,
    primitiveEulerSourceOccurrenceCandidate_coarsening]
  unfold primitiveEulerSourceOccurrenceCandidate
    primitiveUnweightedOccurrence
  change
    mellinCAPPureRefineIsometry depth
          (mellinCAPJ depth
            (spectralForwardHierarchyTransfer point state)) +
        primitiveEulerSourceOccurrenceDetail cutoff point depth -
      mellinCAPPureRefineIsometry depth
        (mellinCAPJ depth
          (spectralForwardHierarchyTransfer point state)) =
      primitiveEulerSourceOccurrenceDetail cutoff point depth
  abel

/-- Exact energy of the concrete source/occurrence candidate. -/
theorem primitiveEulerSourceOccurrenceCandidate_energy
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ)
    (state : SpectralHatHilbert) :
    ‖primitiveEulerSourceOccurrenceCandidate
        cutoff point depth state‖ ^ 2 =
      ‖spectralForwardHierarchyTransfer point state‖ ^ 2 +
        ‖primitiveEulerSourceOccurrenceDetail
          cutoff point depth‖ ^ 2 := by
  have henergy :=
    mellinOccurrence_energy depth
      (primitiveEulerSourceOccurrenceCandidate
        cutoff point depth state)
  have hvisible :
      ‖mellinOccurrenceVisible depth
          (primitiveEulerSourceOccurrenceCandidate
            cutoff point depth state)‖ =
        ‖spectralForwardHierarchyTransfer point state‖ := by
    unfold mellinOccurrenceVisible
    rw [ContinuousLinearMap.comp_apply,
      primitiveEulerSourceOccurrenceCandidate_coarsening]
    change
      ‖mellinCAPPureRefineIsometry depth
          (mellinCAPJ depth
            (spectralForwardHierarchyTransfer point state))‖ = _
    rw [(mellinCAPPureRefineIsometry depth).norm_map,
      norm_mellinCAPJ]
  rw [hvisible,
    primitiveEulerSourceOccurrenceCandidate_detail] at henergy
  exact henergy

/--
The one remaining finite symbolic identity for this explicit candidate.  Its
left side is an actual occurrence-detail norm derived from the source seed;
its right side is the already-derived source-facing Green residual.
-/
def PrimitiveSourceOccurrenceEnergyMatch
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ)
    (state : SpectralHatHilbert) : Prop :=
  ‖primitiveEulerSourceOccurrenceDetail cutoff point depth‖ ^ 2 =
    sourceFacingDetailRadicand cutoff point state

/--
At one primitive Hat cell the abstract-looking match is exactly one scalar
identity involving only the published Hat area scale, the native five-role
source, and the source-facing Green residual.
-/
theorem primitiveSourceOccurrenceEnergyMatch_zero_iff_explicit
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    PrimitiveSourceOccurrenceEnergyMatch cutoff point 0 state ↔
      (1 - 1 / areaScale) *
          ‖finiteEulerJunctionSourceMode cutoff point‖ ^ 2 =
        sourceFacingDetailRadicand cutoff point state := by
  unfold PrimitiveSourceOccurrenceEnergyMatch
  rw [primitiveEulerSourceOccurrenceDetail_zero_energy,
    hSlotZero_probability]

/-- At a closed Euler boundary the explicit equation has no hidden boundary
term: the incidence detail must equal the weighted Mellin energy defect. -/
theorem primitiveSourceOccurrenceEnergyMatch_zero_of_boundary_zero
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    PrimitiveSourceOccurrenceEnergyMatch cutoff point 0 state ↔
      (1 - 1 / areaScale) *
          ‖finiteEulerJunctionSourceMode cutoff point‖ ^ 2 =
        weightedMellinEnergyDefect point state := by
  rw [primitiveSourceOccurrenceEnergyMatch_zero_iff_explicit,
    sourceFacingDetailRadicand_eq_weightedDefect_of_boundary_zero
      state hzero]

/-- The energy match promotes the explicit candidate to the full interface. -/
def primitiveEulerSourceOccurrenceRealization
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ)
    (state : SpectralHatHilbert)
    (hmatch :
      PrimitiveSourceOccurrenceEnergyMatch
        cutoff point depth state) :
    EulerSourceOccurrenceRealization cutoff point depth state where
  occurrence :=
    primitiveEulerSourceOccurrenceCandidate cutoff point depth state
  visible_coarsening :=
    primitiveEulerSourceOccurrenceCandidate_coarsening
      cutoff point depth state
  source_energy := by
    rw [primitiveEulerSourceOccurrenceCandidate_energy, hmatch,
      sourceFacingDetailRadicand]
    unfold weightedMellinEnergyDefect
    rw [norm_mellinCAPJ]
    ring

/--
Conversely, the concrete candidate realizes the source/occurrence block only
if its source-derived detail satisfies the displayed finite energy identity.
-/
theorem primitiveEulerSourceOccurrenceRealization_iff_energyMatch
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ)
    (state : SpectralHatHilbert) :
    (∃ realization :
        EulerSourceOccurrenceRealization cutoff point depth state,
      realization.occurrence =
        primitiveEulerSourceOccurrenceCandidate
          cutoff point depth state) ↔
      PrimitiveSourceOccurrenceEnergyMatch
        cutoff point depth state := by
  constructor
  · rintro ⟨realization, hcandidate⟩
    have hsource := realization.source_energy
    rw [hcandidate,
      primitiveEulerSourceOccurrenceCandidate_energy,
      norm_mellinCAPJ] at hsource
    unfold PrimitiveSourceOccurrenceEnergyMatch
      sourceFacingDetailRadicand weightedMellinEnergyDefect
    linarith
  · intro hmatch
    exact
      ⟨primitiveEulerSourceOccurrenceRealization
          cutoff point depth state hmatch, rfl⟩

/--
At a closed Euler port the explicit finite identity reduces to the positive
weighted Mellin defect, with no remaining boundary reservoir.
-/
theorem primitiveSourceOccurrenceEnergyMatch_of_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint} (depth : ℕ)
    (state : SpectralHatHilbert)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    PrimitiveSourceOccurrenceEnergyMatch cutoff point depth state ↔
      ‖primitiveEulerSourceOccurrenceDetail cutoff point depth‖ ^ 2 =
        weightedMellinEnergyDefect point state := by
  unfold PrimitiveSourceOccurrenceEnergyMatch
  rw [sourceFacingDetailRadicand_eq_weightedDefect_of_boundary_zero
    state hzero]

set_option maxHeartbeats 800000 in
/-- A closed nonzero match forces the forward critical half-plane bound. -/
theorem leftHalfPlane_of_primitiveSourceOccurrenceEnergyMatch
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ)
    (state : SpectralHatHilbert)
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hmatch :
      PrimitiveSourceOccurrenceEnergyMatch
        cutoff point depth state) :
    point.1 ≤ (1 / 2 : ℝ) := by
  exact leftHalfPlane_of_sourceOccurrenceRealization
    cutoff point depth state hstate hzero
    (primitiveEulerSourceOccurrenceRealization
      cutoff point depth state hmatch)

end

end NativeEulerCAPPrimitiveSourceOccurrenceCandidate
end AnalyticEEP
end HatHull
end EEPRH
