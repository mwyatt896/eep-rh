import EEPRH.AnalyticEEP.NativeEulerCAPPrimitiveSourceOccurrenceCandidate

/-!
# The ten-slot role-separated Euler/CAP occurrence carrier

The stationary `H` substitution has ten genuine child occurrences.  The
native Euler Fold junction has five typed roles and two channels, also ten
entries.  This file uses that exact cardinality match rather than collapsing
all sources into one child.

Each role/channel source is placed at its own authenticated Hat child.  PF
coarsening gives a weighted parent mode, and the orthogonal complement is the
actual incidence imbalance of the full junction.  The resulting energy law
is a theorem of the primitive substitution incidence; no square-root deficit
or zero-location premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPRoleSeparatedOccurrenceCandidate

open scoped BigOperators RealInnerProductSpace
open MetaTile
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPPrimitiveSourceOccurrenceCandidate
open NativeEulerCAPSourceOccurrenceBlock
open NativeEulerCAPSourceFacingColligation
open NativeEulerCAPBoundaryGreenIdentity
open NativeEulerCAPTileFirst
open NativeEulerMellinCellwiseEmbedding
open NativeHilbertFoldObstruction
open NativeHatFrequencyModule
open NativeSpectralHatCoupling
open NativeCriticalStripDependency
open NativeXiMellinSelectionBoundary

noncomputable section

local instance legalPatchDecidableEq (depth : ℕ) :
    DecidableEq (hierarchySystem.LegalPatch depth) :=
  Classical.decEq _

/-! ## The exact `10 = 5 × 2` role/occurrence dictionary -/

/-- The published stationary `H` parent has ten child occurrences. -/
theorem hChildSlot_card : Fintype.card (ChildSlot H) = 10 := by
  decide

/-- Interpret one `H` child as one Euler role and one reciprocal/boundary
channel.  This is the canonical row-major `Fin 5 × Fin 2 ≃ Fin 10`
dictionary. -/
def hChildRoleAddress
    (slot : ChildSlot H) : EulerCAPCellKind × Fin 2 :=
  (finProdFinEquiv : Fin 5 × Fin 2 ≃ Fin (5 * 2)).symm slot

/-- The authenticated depth-two child patch selected by an `H` slot. -/
def hChildOccurrencePatch
    (slot : ChildSlot H) : hierarchySystem.LegalPatch 2 :=
  refineLegalPatch stationaryHLegalPatchOne slot

/-- Its one-step address is exactly the chosen stationary parent and slot. -/
theorem hChildOccurrencePatch_address
    (slot : ChildSlot H) :
    legalPatchSuccEquiv 0 (hChildOccurrencePatch slot) =
      ⟨stationaryHLegalPatchOne, slot⟩ := by
  change
    legalPatchSuccEquiv 0
        ((legalPatchSuccEquiv 0).symm
          ⟨stationaryHLegalPatchOne, slot⟩) =
      ⟨stationaryHLegalPatchOne, slot⟩
  exact
    (legalPatchSuccEquiv 0).apply_symm_apply
      ⟨stationaryHLegalPatchOne, slot⟩

/-- Distinct source slots are distinct legal Hat occurrences. -/
theorem hChildOccurrencePatch_injective :
    Function.Injective hChildOccurrencePatch := by
  intro left right heq
  have haddress := congrArg (legalPatchSuccEquiv 0) heq
  rw [hChildOccurrencePatch_address,
    hChildOccurrencePatch_address] at haddress
  exact eq_of_heq (Sigma.mk.inj_iff.mp haddress).2

/-- One role/channel coefficient, represented in the two-channel Hat scale
Hilbert carrier. -/
def finiteEulerRoleMode
    (cutoff : ℕ) (point : SpectralPoint)
    (slot : ChildSlot H) : SpectralHatHilbert :=
  traceMode
    (finiteEulerCAPJunctionSource cutoff
      (spectralPointComplex point)
      (hChildRoleAddress slot).1
      (hChildRoleAddress slot).2)

/-! ## Exact coarsening of a primitive child -/

/-- The adjoint PF coarsening of an arbitrary stationary `H` child. -/
theorem mellinOccurrenceP_hChildSingle
    (slot : ChildSlot H) (mode : SpectralHatHilbert) :
    mellinOccurrenceP 0
        (PiLp.single 2 (hChildOccurrencePatch slot) mode :
          MellinCAPHilbert 1) =
      Real.sqrt (slotProbability H slot) •
        mellinCAPJ 0 mode := by
  apply ext_inner_right ℝ
  intro test
  unfold mellinOccurrenceP
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
  have hsum :
      (∑ patch : hierarchySystem.LegalPatch 2,
        inner ℝ
          ((PiLp.single 2 (hChildOccurrencePatch slot) mode :
              MellinCAPHilbert 1) patch)
          ((mellinCAPPureRefineIsometry 0).toContinuousLinearMap
            test patch)) =
        inner ℝ mode
          ((mellinCAPPureRefineIsometry 0).toContinuousLinearMap
            test (hChildOccurrencePatch slot)) := by
    rw [Finset.sum_eq_single (hChildOccurrencePatch slot)]
    · simp
    · intro patch _ hpatch
      simp [hpatch]
    · simp
  rw [hsum]
  change
    inner ℝ mode
        (mellinCAPPureRefine 0 test
          (hChildOccurrencePatch slot)) = _
  rw [mellinCAPPureRefine_apply,
    hChildOccurrencePatch_address]
  change
    inner ℝ mode
        (Real.sqrt (slotProbability H slot) •
          test stationaryHLegalPatchOne) =
      inner ℝ
        (Real.sqrt (slotProbability H slot) •
          mellinCAPJ 0 mode) test
  rw [inner_smul_right, inner_smul_left]
  congr 1
  change
    inner ℝ mode (test stationaryHLegalPatchOne) =
      inner ℝ
        (PiLp.single 2 mellinCAPRootPatch mode :
          MellinCAPHilbert 0) test
  have hroot :
      inner ℝ
          (PiLp.single 2 mellinCAPRootPatch mode :
            MellinCAPHilbert 0) test =
        inner ℝ mode (test mellinCAPRootPatch) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single mellinCAPRootPatch]
    · simp
    · intro patch _ hpatch
      simp [hpatch]
    · simp
  rw [hroot, mellinCAPRootPatch_eq_stationaryHLegalPatchOne]

/-! ## The complete role-separated source and its incidence detail -/

/-- Place all ten native source entries on the ten real `H` children. -/
def roleSeparatedEulerSourceSeed
    (cutoff : ℕ) (point : SpectralPoint) : MellinCAPHilbert 1 :=
  ∑ slot : ChildSlot H,
    (PiLp.single 2 (hChildOccurrencePatch slot)
      (finiteEulerRoleMode cutoff point slot) : MellinCAPHilbert 1)

/-- Singletons on distinct role occurrences are orthogonal. -/
theorem hChildOccurrenceSingles_orthogonal
    {left right : ChildSlot H}
    (hne : left ≠ right)
    (leftMode rightMode : SpectralHatHilbert) :
    inner ℝ
        (PiLp.single 2 (hChildOccurrencePatch left) leftMode :
          MellinCAPHilbert 1)
        (PiLp.single 2 (hChildOccurrencePatch right) rightMode :
          MellinCAPHilbert 1) = 0 := by
  have hpatch :
      hChildOccurrencePatch left ≠
        hChildOccurrencePatch right :=
    fun heq => hne (hChildOccurrencePatch_injective heq)
  rw [PiLp.inner_apply,
    Finset.sum_eq_single (hChildOccurrencePatch left)]
  · simp [hpatch]
  · intro patch _ hneLeft
    simp [hneLeft]
  · simp

/-- Pythagoras for any family placed on the ten distinct source slots. -/
theorem norm_sq_sum_hChildOccurrenceSingles
    (mode : ChildSlot H → SpectralHatHilbert) :
    ‖∑ slot : ChildSlot H,
        (PiLp.single 2 (hChildOccurrencePatch slot) (mode slot) :
          MellinCAPHilbert 1)‖ ^ 2 =
      ∑ slot : ChildSlot H, ‖mode slot‖ ^ 2 := by
  let vector : ChildSlot H → MellinCAPHilbert 1 :=
    fun slot =>
      PiLp.single 2 (hChildOccurrencePatch slot) (mode slot)
  have hfinite :
      ∀ slots : Finset (ChildSlot H),
        ‖∑ slot ∈ slots, vector slot‖ ^ 2 =
          ∑ slot ∈ slots, ‖mode slot‖ ^ 2 := by
    intro slots
    induction slots using Finset.induction_on with
    | empty => simp
    | @insert slot slots hslot ih =>
        have horth :
            inner ℝ (∑ other ∈ slots, vector other)
                (vector slot) = 0 := by
          rw [sum_inner]
          apply Finset.sum_eq_zero
          intro other hother
          have hne : other ≠ slot := by
            intro heq
            subst other
            exact hslot hother
          exact hChildOccurrenceSingles_orthogonal
            hne _ _
        rw [Finset.sum_insert hslot,
          Finset.sum_insert hslot]
        rw [add_comm (vector slot)
            (∑ other ∈ slots, vector other)]
        have hpyth :
            ‖(∑ other ∈ slots, vector other) + vector slot‖ ^ 2 =
              ‖∑ other ∈ slots, vector other‖ ^ 2 +
                ‖vector slot‖ ^ 2 := by
          simpa only [pow_two] using
            norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
              (∑ other ∈ slots, vector other) (vector slot) horth
        rw [hpyth, ih]
        change
          (∑ other ∈ slots, ‖mode other‖ ^ 2) +
              ‖(PiLp.single 2 (hChildOccurrencePatch slot)
                (mode slot) : MellinCAPHilbert 1)‖ ^ 2 =
            ‖mode slot‖ ^ 2 +
              ∑ other ∈ slots, ‖mode other‖ ^ 2
        rw [PiLp.norm_single]
        ac_rfl
  convert hfinite Finset.univ using 1 <;> simp [vector]

/-- Weighted parent mode obtained by authentic PF coarsening. -/
def roleSeparatedEulerParentMode
    (cutoff : ℕ) (point : SpectralPoint) : SpectralHatHilbert :=
  ∑ slot : ChildSlot H,
    Real.sqrt (slotProbability H slot) •
      finiteEulerRoleMode cutoff point slot

/-- Coarsening the complete ten-slot source gives exactly its PF-weighted
parent mode. -/
theorem mellinOccurrenceP_roleSeparatedEulerSourceSeed
    (cutoff : ℕ) (point : SpectralPoint) :
    mellinOccurrenceP 0
        (roleSeparatedEulerSourceSeed cutoff point) =
      mellinCAPJ 0
        (roleSeparatedEulerParentMode cutoff point) := by
  unfold roleSeparatedEulerSourceSeed
    roleSeparatedEulerParentMode
  rw [map_sum]
  calc
    (∑ slot : ChildSlot H,
        mellinOccurrenceP 0
          (PiLp.single 2 (hChildOccurrencePatch slot)
            (finiteEulerRoleMode cutoff point slot) :
              MellinCAPHilbert 1)) =
      ∑ slot : ChildSlot H,
        Real.sqrt (slotProbability H slot) •
          mellinCAPJ 0 (finiteEulerRoleMode cutoff point slot) := by
      apply Finset.sum_congr rfl
      intro slot _
      exact mellinOccurrenceP_hChildSingle slot _
    _ = mellinCAPJ 0
        (∑ slot : ChildSlot H,
          Real.sqrt (slotProbability H slot) •
            finiteEulerRoleMode cutoff point slot) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro slot _
      rw [map_smul]

/-- The full junction's primitive incidence imbalance. -/
def roleSeparatedEulerSourceDetail
    (cutoff : ℕ) (point : SpectralPoint) : MellinCAPHilbert 1 :=
  mellinOccurrenceDetail 0
    (roleSeparatedEulerSourceSeed cutoff point)

/-- The role-separated detail is invisible under parent coarsening. -/
@[simp]
theorem roleSeparatedEulerSourceDetail_coarsening
    (cutoff : ℕ) (point : SpectralPoint) :
    mellinOccurrenceP 0
        (roleSeparatedEulerSourceDetail cutoff point) = 0 := by
  simp [roleSeparatedEulerSourceDetail,
    mellinOccurrenceP_detail]

/-- The visible part of the complete source is its weighted parent mode. -/
theorem norm_roleSeparatedEulerSourceVisible
    (cutoff : ℕ) (point : SpectralPoint) :
    ‖mellinOccurrenceVisible 0
        (roleSeparatedEulerSourceSeed cutoff point)‖ =
      ‖roleSeparatedEulerParentMode cutoff point‖ := by
  unfold mellinOccurrenceVisible
  rw [ContinuousLinearMap.comp_apply,
    mellinOccurrenceP_roleSeparatedEulerSourceSeed]
  change
    ‖mellinCAPPureRefineIsometry 0
        (mellinCAPJ 0
          (roleSeparatedEulerParentMode cutoff point))‖ = _
  rw [(mellinCAPPureRefineIsometry 0).norm_map,
    norm_mellinCAPJ]

/-- Exact, positive, source-derived variance identity for the ten-slot
junction. -/
theorem roleSeparatedEulerSource_energy
    (cutoff : ℕ) (point : SpectralPoint) :
    ‖roleSeparatedEulerSourceSeed cutoff point‖ ^ 2 =
      ‖roleSeparatedEulerParentMode cutoff point‖ ^ 2 +
        ‖roleSeparatedEulerSourceDetail cutoff point‖ ^ 2 := by
  have h := mellinOccurrence_energy 0
    (roleSeparatedEulerSourceSeed cutoff point)
  rw [norm_roleSeparatedEulerSourceVisible] at h
  exact h

/-- Fully expanded finite incidence variance of the ten-role source. -/
theorem roleSeparatedEulerSourceDetail_energy_explicit
    (cutoff : ℕ) (point : SpectralPoint) :
    ‖roleSeparatedEulerSourceDetail cutoff point‖ ^ 2 =
      (∑ slot : ChildSlot H,
          ‖finiteEulerRoleMode cutoff point slot‖ ^ 2) -
        ‖roleSeparatedEulerParentMode cutoff point‖ ^ 2 := by
  have henergy := roleSeparatedEulerSource_energy cutoff point
  have hseed :=
    norm_sq_sum_hChildOccurrenceSingles
      (finiteEulerRoleMode cutoff point)
  change
    ‖∑ slot : ChildSlot H,
        (PiLp.single 2 (hChildOccurrencePatch slot)
          (finiteEulerRoleMode cutoff point slot) : MellinCAPHilbert 1)‖ ^ 2 =
      ‖roleSeparatedEulerParentMode cutoff point‖ ^ 2 +
        ‖roleSeparatedEulerSourceDetail cutoff point‖ ^ 2 at henergy
  rw [hseed] at henergy
  linarith

/-! ## The complete role-separated source/occurrence block -/

/-- Refine the desired arithmetic readout and add only the ten-slot source's
orthogonal incidence imbalance. -/
def roleSeparatedEulerOccurrenceCandidate
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) : MellinCAPHilbert 1 :=
  primitiveUnweightedOccurrence 0
      (spectralForwardHierarchyTransfer point state) +
    roleSeparatedEulerSourceDetail cutoff point

/-- The visible parent of the candidate is exactly the weighted Mellin
transfer. -/
@[simp]
theorem roleSeparatedEulerOccurrenceCandidate_coarsening
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    mellinOccurrenceP 0
        (roleSeparatedEulerOccurrenceCandidate cutoff point state) =
      mellinCAPJ 0
        (spectralForwardHierarchyTransfer point state) := by
  simp [roleSeparatedEulerOccurrenceCandidate]

/-- Its primitive detail is exactly the source-derived ten-slot imbalance. -/
@[simp]
theorem roleSeparatedEulerOccurrenceCandidate_detail
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    mellinOccurrenceDetail 0
        (roleSeparatedEulerOccurrenceCandidate cutoff point state) =
      roleSeparatedEulerSourceDetail cutoff point := by
  unfold mellinOccurrenceDetail mellinOccurrenceVisible
  rw [ContinuousLinearMap.comp_apply,
    roleSeparatedEulerOccurrenceCandidate_coarsening]
  unfold roleSeparatedEulerOccurrenceCandidate
    primitiveUnweightedOccurrence
  change
    mellinCAPPureRefineIsometry 0
          (mellinCAPJ 0
            (spectralForwardHierarchyTransfer point state)) +
        roleSeparatedEulerSourceDetail cutoff point -
      mellinCAPPureRefineIsometry 0
        (mellinCAPJ 0
          (spectralForwardHierarchyTransfer point state)) =
      roleSeparatedEulerSourceDetail cutoff point
  abel

/-- Exact candidate energy, with no unspecified reservoir. -/
theorem roleSeparatedEulerOccurrenceCandidate_energy
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    ‖roleSeparatedEulerOccurrenceCandidate cutoff point state‖ ^ 2 =
      ‖spectralForwardHierarchyTransfer point state‖ ^ 2 +
        ‖roleSeparatedEulerSourceDetail cutoff point‖ ^ 2 := by
  have h := mellinOccurrence_energy 0
    (roleSeparatedEulerOccurrenceCandidate cutoff point state)
  have hvisible :
      ‖mellinOccurrenceVisible 0
          (roleSeparatedEulerOccurrenceCandidate cutoff point state)‖ =
        ‖spectralForwardHierarchyTransfer point state‖ := by
    unfold mellinOccurrenceVisible
    rw [ContinuousLinearMap.comp_apply,
      roleSeparatedEulerOccurrenceCandidate_coarsening]
    change
      ‖mellinCAPPureRefineIsometry 0
          (mellinCAPJ 0
            (spectralForwardHierarchyTransfer point state))‖ = _
    rw [(mellinCAPPureRefineIsometry 0).norm_map,
      norm_mellinCAPJ]
  rw [hvisible,
    roleSeparatedEulerOccurrenceCandidate_detail] at h
  exact h

/-- The single remaining finite equality for the complete, role-separated
source.  Unlike the earlier singleton diagnostic, its left side is the
incidence variance of all ten native Fold entries. -/
def RoleSeparatedSourceOccurrenceEnergyMatch
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) : Prop :=
  ‖roleSeparatedEulerSourceDetail cutoff point‖ ^ 2 =
    sourceFacingDetailRadicand cutoff point state

/-- The remaining match is now a fully expanded ten-role variance equation. -/
theorem roleSeparatedSourceOccurrenceEnergyMatch_iff_explicit
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert) :
    RoleSeparatedSourceOccurrenceEnergyMatch cutoff point state ↔
      (∑ slot : ChildSlot H,
          ‖finiteEulerRoleMode cutoff point slot‖ ^ 2) -
          ‖roleSeparatedEulerParentMode cutoff point‖ ^ 2 =
        sourceFacingDetailRadicand cutoff point state := by
  unfold RoleSeparatedSourceOccurrenceEnergyMatch
  rw [roleSeparatedEulerSourceDetail_energy_explicit]

/-- At a closed Euler boundary the ten-role variance must equal precisely the
weighted Mellin defect. -/
theorem roleSeparatedSourceOccurrenceEnergyMatch_of_boundary_zero
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0) :
    RoleSeparatedSourceOccurrenceEnergyMatch cutoff point state ↔
      (∑ slot : ChildSlot H,
          ‖finiteEulerRoleMode cutoff point slot‖ ^ 2) -
          ‖roleSeparatedEulerParentMode cutoff point‖ ^ 2 =
        weightedMellinEnergyDefect point state := by
  rw [roleSeparatedSourceOccurrenceEnergyMatch_iff_explicit,
    sourceFacingDetailRadicand_eq_weightedDefect_of_boundary_zero
      state hzero]

/-- An exact role-separated match supplies the source/occurrence realization
required by the already-proved Green colligation. -/
def roleSeparatedEulerSourceOccurrenceRealization
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hmatch :
      RoleSeparatedSourceOccurrenceEnergyMatch cutoff point state) :
    EulerSourceOccurrenceRealization cutoff point 0 state where
  occurrence := roleSeparatedEulerOccurrenceCandidate cutoff point state
  visible_coarsening :=
    roleSeparatedEulerOccurrenceCandidate_coarsening cutoff point state
  source_energy := by
    rw [roleSeparatedEulerOccurrenceCandidate_energy, hmatch,
      sourceFacingDetailRadicand]
    unfold weightedMellinEnergyDefect
    rw [norm_mellinCAPJ]
    ring

/-- At a closed nonzero Euler mode, the finite role-separated energy match
forces the forward critical half-plane bound. -/
theorem leftHalfPlane_of_roleSeparatedSourceOccurrenceEnergyMatch
    (cutoff : ℕ) (point : SpectralPoint)
    (state : SpectralHatHilbert)
    (hstate : state ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hmatch :
      RoleSeparatedSourceOccurrenceEnergyMatch cutoff point state) :
    point.1 ≤ (1 / 2 : ℝ) :=
  leftHalfPlane_of_sourceOccurrenceRealization
    cutoff point 0 state hstate hzero
    (roleSeparatedEulerSourceOccurrenceRealization
      cutoff point state hmatch)

end

end NativeEulerCAPRoleSeparatedOccurrenceCandidate
end AnalyticEEP
end HatHull
end EEPRH
