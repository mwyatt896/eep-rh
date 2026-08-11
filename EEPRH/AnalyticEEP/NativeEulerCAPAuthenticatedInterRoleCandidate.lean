import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedOccurrenceHilbert
import EEPRH.AnalyticEEP.NativeEulerCAPSourceFacingColligation

/-!
# A fully authenticated five-role source occurrence candidate

This file constructs the first source correction entirely on the genuine
five-by-twenty-two CAP occurrence Hilbert carrier.

For each Euler role and each published parent face, the Fold-coupled source
coefficient is placed at the first actual authenticated child slot.  Its
canonical visible component is removed, leaving a genuine element of the
kernel of occurrence coarsening.  That incidence detail is then added to the
legal occurrence lift of the desired parameter-weighted visible parent.

The candidate therefore has the correct visible readout automatically, and
its total positive energy is the visible energy plus a concrete
source-derived occurrence variance.  The augmented Green realization is
reduced to equality of this explicit variance with the independently derived
source-facing residual.  No square root of that residual is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPAuthenticatedInterRoleCandidate

open scoped RealInnerProductSpace
open MetaTile
open NativeCriticalStripDependency
open NativeEulerCAPAuthenticatedOccurrenceHilbert
open NativeEulerCAPAuthenticatedRoleOccurrenceRouting
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPFiniteColligation
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPSourceFacingColligation
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPTileFirst
open NativeSpectralHatCoupling
open NativeSpectralEulerHalfPlane
open NativeXiMellinSelectionBoundary

noncomputable section

/-! ## A source seed using only actual published child slots -/

/-- Canonical first authenticated child of a published parent metatile. -/
def firstAuthenticatedChildSlot
    (parent : MetaTile) : ChildSlot parent :=
  ⟨0, by
    simpa [Fintype.card_fin] using
      (NativeEulerCAPOccurrencePorts.childSlot_card_pos parent)⟩

/-- Put every Fold-coupled parent coefficient at an actual labelled child
occurrence.  Values are already written in the parent gauge used by the
authenticated Hilbert carrier. -/
def authenticatedFiveRoleSourceSeed
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    AuthenticatedEulerOccurrenceHilbert :=
  WithLp.toLp 2 fun index =>
    if index.2.2 = firstAuthenticatedChildSlot index.2.1 then
      xiPhasePositiveEmbedding
        (cells index.1
          (CAPAPFaceSubstitution.metaTileFace index.2.1))
    else
      0

/-- The genuine positive occurrence imbalance of the five-role source. -/
def authenticatedFiveRoleSourceDetail
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    AuthenticatedEulerOccurrenceHilbert :=
  authenticatedOccurrenceDetail
    (authenticatedFiveRoleSourceSeed cells)

/-- The visible part of the first-child source seed.  For a parent with
`N` authenticated children, a singleton child coarsens with coefficient
`1 / sqrt N`. -/
def authenticatedFiveRoleSourceCoarse
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    AuthenticatedEulerParentHilbert :=
  WithLp.toLp 2 fun index =>
    authenticatedOccurrenceWeight
        ⟨index.2, firstAuthenticatedChildSlot index.2⟩ •
      xiPhasePositiveEmbedding
        (cells index.1
          (CAPAPFaceSubstitution.metaTileFace index.2))

/-- Exact coarsening of the authenticated first-child source seed. -/
theorem authenticatedOccurrenceP_fiveRoleSourceSeed
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    authenticatedOccurrenceP
        (authenticatedFiveRoleSourceSeed cells) =
      authenticatedFiveRoleSourceCoarse cells := by
  rw [authenticatedOccurrenceP_eq_explicit]
  apply PiLp.ext
  intro index
  unfold authenticatedFiveRoleSourceSeed
    authenticatedFiveRoleSourceCoarse
  simp

/-- Raw positive energy of the five-role first-child source before removing
its visible parent average. -/
def authenticatedFiveRoleSourceRawEnergy
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) : ℝ :=
  ∑ kind : EulerCAPCellKind, ∑ parent : MetaTile,
    ‖xiPhasePositiveEmbedding
      (cells kind (CAPAPFaceSubstitution.metaTileFace parent))‖ ^ 2

/-- Positive energy retained by the visible parent average of that source. -/
def authenticatedFiveRoleSourceCoarseEnergy
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) : ℝ :=
  ∑ kind : EulerCAPCellKind, ∑ parent : MetaTile,
    (Fintype.card (ChildSlot parent) : ℝ)⁻¹ *
      ‖xiPhasePositiveEmbedding
        (cells kind (CAPAPFaceSubstitution.metaTileFace parent))‖ ^ 2

/-- Completely explicit authenticated occurrence variance. -/
def authenticatedFiveRoleSourceVariance
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) : ℝ :=
  authenticatedFiveRoleSourceRawEnergy cells -
    authenticatedFiveRoleSourceCoarseEnergy cells

/-- Contribution of one typed role and one parent face to the selected-child
variance. -/
def authenticatedFiveRoleSourceVarianceTerm
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar)
    (kind : EulerCAPCellKind) (parent : MetaTile) : ℝ :=
  (1 - (Fintype.card (ChildSlot parent) : ℝ)⁻¹) *
    ‖xiPhasePositiveEmbedding
      (cells kind (CAPAPFaceSubstitution.metaTileFace parent))‖ ^ 2

/-- Closed finite formula for the complete selected-child variance. -/
theorem authenticatedFiveRoleSourceVariance_eq_sum
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    authenticatedFiveRoleSourceVariance cells =
      ∑ kind : EulerCAPCellKind, ∑ parent : MetaTile,
        authenticatedFiveRoleSourceVarianceTerm cells kind parent := by
  unfold authenticatedFiveRoleSourceVariance
    authenticatedFiveRoleSourceRawEnergy
    authenticatedFiveRoleSourceCoarseEnergy
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro kind _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro parent _
  unfold authenticatedFiveRoleSourceVarianceTerm
  ring

/-- Every parent contribution is nonnegative. -/
theorem authenticatedFiveRoleSourceVarianceTerm_nonnegative
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar)
    (kind : EulerCAPCellKind) (parent : MetaTile) :
    0 ≤ authenticatedFiveRoleSourceVarianceTerm cells kind parent := by
  unfold authenticatedFiveRoleSourceVarianceTerm
  have hfactor :
      0 ≤ 1 - (Fintype.card (ChildSlot parent) : ℝ)⁻¹ := by
    cases parent <;> norm_num [ChildSlot, substitutionWord]
  exact mul_nonneg hfactor (sq_nonneg _)

/-- A nonzero coefficient on a `P` parent creates strictly positive
selected-child variance because `P` has five authenticated children. -/
theorem authenticatedFiveRoleSourceVarianceTerm_P_pos
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar)
    (kind : EulerCAPCellKind)
    (hcoefficient :
      cells kind (CAPAPFaceSubstitution.metaTileFace P) ≠ 0) :
    0 < authenticatedFiveRoleSourceVarianceTerm cells kind P := by
  have hnorm := norm_xiPhasePositiveEmbedding_pos hcoefficient
  unfold authenticatedFiveRoleSourceVarianceTerm
  norm_num [ChildSlot, substitutionWord]
  positivity

/-- In particular, any nonzero `P`-face role makes the complete source
variance strictly positive. -/
theorem authenticatedFiveRoleSourceVariance_pos_of_P
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar)
    (kind : EulerCAPCellKind)
    (hcoefficient :
      cells kind (CAPAPFaceSubstitution.metaTileFace P) ≠ 0) :
    0 < authenticatedFiveRoleSourceVariance cells := by
  rw [authenticatedFiveRoleSourceVariance_eq_sum]
  apply Finset.sum_pos'
  · intro outer _
    exact Finset.sum_nonneg fun parent _ =>
      authenticatedFiveRoleSourceVarianceTerm_nonnegative cells outer parent
  · refine ⟨kind, Finset.mem_univ _, ?_⟩
    apply Finset.sum_pos'
    · intro parent _
      exact authenticatedFiveRoleSourceVarianceTerm_nonnegative
        cells kind parent
    · exact ⟨P, Finset.mem_univ _,
        authenticatedFiveRoleSourceVarianceTerm_P_pos
          cells kind hcoefficient⟩

set_option maxHeartbeats 1000000 in
/-- The seed energy is the sum of the five-by-four selected occurrence
energies. -/
theorem norm_fiveRoleSourceSeed_sq
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    ‖authenticatedFiveRoleSourceSeed cells‖ ^ 2 =
      authenticatedFiveRoleSourceRawEnergy cells := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold authenticatedFiveRoleSourceRawEnergy
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro kind _
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro parent _
  rw [Finset.sum_eq_single (firstAuthenticatedChildSlot parent)]
  · simp [authenticatedFiveRoleSourceSeed]
  · intro slot _ hslot
    simp [authenticatedFiveRoleSourceSeed, hslot]
  · simp

set_option maxHeartbeats 1000000 in
/-- The coarsened seed energy is its exact reciprocal-child-count weighted
parent energy. -/
theorem norm_fiveRoleSourceCoarse_sq
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    ‖authenticatedFiveRoleSourceCoarse cells‖ ^ 2 =
      authenticatedFiveRoleSourceCoarseEnergy cells := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold authenticatedFiveRoleSourceCoarseEnergy
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro kind _
  apply Finset.sum_congr rfl
  intro parent _
  simp only [authenticatedFiveRoleSourceCoarse, PiLp.toLp_apply]
  have hweight :
      0 ≤ authenticatedOccurrenceWeight
        ⟨parent, firstAuthenticatedChildSlot parent⟩ :=
    Real.sqrt_nonneg _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight,
    mul_pow, authenticatedOccurrenceWeight_sq]

/-- The norm of the genuine kernel detail is exactly the explicit
first-child occurrence variance. -/
theorem norm_fiveRoleSourceDetail_sq
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    ‖authenticatedFiveRoleSourceDetail cells‖ ^ 2 =
      authenticatedFiveRoleSourceVariance cells := by
  have henergy :=
    authenticatedOccurrence_energy
      (authenticatedFiveRoleSourceSeed cells)
  have hvis :
      ‖authenticatedOccurrenceVisibleProjection
          (authenticatedFiveRoleSourceSeed cells)‖ =
        ‖authenticatedFiveRoleSourceCoarse cells‖ := by
    unfold authenticatedOccurrenceVisibleProjection
    rw [ContinuousLinearMap.comp_apply,
      authenticatedOccurrenceP_fiveRoleSourceSeed]
    change
      ‖authenticatedOccurrenceW
          (authenticatedFiveRoleSourceCoarse cells)‖ =
        ‖authenticatedFiveRoleSourceCoarse cells‖
    exact authenticatedOccurrenceW.norm_map _
  rw [hvis] at henergy
  rw [norm_fiveRoleSourceSeed_sq,
    norm_fiveRoleSourceCoarse_sq] at henergy
  unfold authenticatedFiveRoleSourceDetail
    authenticatedFiveRoleSourceVariance
  linarith

/-- The explicit authenticated variance is nonnegative because it is the
squared norm of a genuine occurrence-kernel state. -/
theorem authenticatedFiveRoleSourceVariance_nonnegative
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    0 ≤ authenticatedFiveRoleSourceVariance cells := by
  rw [← norm_fiveRoleSourceDetail_sq]
  exact sq_nonneg _

/-- The source-derived detail is invisible to parent coarsening. -/
@[simp]
theorem authenticatedFiveRoleSourceDetail_coarsening
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    authenticatedOccurrenceP
        (authenticatedFiveRoleSourceDetail cells) = 0 := by
  exact authenticatedOccurrenceP_detail _

/-! ## Correct the weighted visible route by only the source detail -/

/-- Legal occurrence lift of a requested parent state plus the concrete
five-role source imbalance. -/
def authenticatedInterRoleOccurrenceCandidate
    (target : AuthenticatedEulerParentHilbert)
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    AuthenticatedEulerOccurrenceHilbert :=
  authenticatedOccurrenceW target +
    authenticatedFiveRoleSourceDetail cells

/-- The candidate coarsens exactly to the requested visible parent. -/
@[simp]
theorem authenticatedInterRoleOccurrenceCandidate_coarsening
    (target : AuthenticatedEulerParentHilbert)
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    authenticatedOccurrenceP
        (authenticatedInterRoleOccurrenceCandidate target cells) =
      target := by
  unfold authenticatedInterRoleOccurrenceCandidate
  rw [map_add, authenticatedOccurrenceP_W,
    authenticatedFiveRoleSourceDetail_coarsening, add_zero]

/-- Exact positive energy of the authenticated candidate. -/
theorem authenticatedInterRoleOccurrenceCandidate_energy
    (target : AuthenticatedEulerParentHilbert)
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    ‖authenticatedInterRoleOccurrenceCandidate target cells‖ ^ 2 =
      ‖target‖ ^ 2 +
        ‖authenticatedFiveRoleSourceDetail cells‖ ^ 2 := by
  exact authenticatedOccurrence_W_add_detail_energy target
    (authenticatedFiveRoleSourceSeed cells)

/-! ## The actual finite Euler/Fold specialization -/

/-- Positive parent state of the actual nonlinear Euler Fold current. -/
def finiteEulerAuthenticatedParentState
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    AuthenticatedEulerParentHilbert :=
  authenticatedEulerParentHilbertState
    (fun kind =>
      finiteEulerCAPJunctionFaceCellAt cutoff
        (spectralPointComplex point) depth kind)

/-- The desired parameter-weighted parent readout. -/
def finiteEulerAuthenticatedWeightedParentState
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    AuthenticatedEulerParentHilbert :=
  hierarchyMultiplier point •
    finiteEulerAuthenticatedParentState cutoff point depth

/-- Source cells used by the actual finite nonlinear Fold junction. -/
def finiteEulerAuthenticatedSourceCells
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    EulerCAPCellKind → CAPFacePort PhaseScalar :=
  fun kind =>
    finiteEulerCAPJunctionFaceCellAt cutoff
      (spectralPointComplex point) depth kind

/-- The fully authenticated finite Euler occurrence candidate. -/
def finiteEulerAuthenticatedOccurrenceCandidate
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    AuthenticatedEulerOccurrenceHilbert :=
  authenticatedInterRoleOccurrenceCandidate
    (finiteEulerAuthenticatedWeightedParentState cutoff point depth)
    (finiteEulerAuthenticatedSourceCells cutoff point depth)

/-- Its conditional expectation is exactly the weighted visible parent. -/
@[simp]
theorem finiteEulerAuthenticatedOccurrenceCandidate_coarsening
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    authenticatedOccurrenceP
        (finiteEulerAuthenticatedOccurrenceCandidate cutoff point depth) =
      finiteEulerAuthenticatedWeightedParentState cutoff point depth := by
  exact authenticatedInterRoleOccurrenceCandidate_coarsening _ _

/-- Its energy is the weighted visible energy plus the exact authenticated
source occurrence detail. -/
theorem finiteEulerAuthenticatedOccurrenceCandidate_energy
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    ‖finiteEulerAuthenticatedOccurrenceCandidate cutoff point depth‖ ^ 2 =
      ‖finiteEulerAuthenticatedWeightedParentState cutoff point depth‖ ^ 2 +
        ‖authenticatedFiveRoleSourceDetail
          (finiteEulerAuthenticatedSourceCells cutoff point depth)‖ ^ 2 := by
  exact authenticatedInterRoleOccurrenceCandidate_energy _ _

/-! ## Exact augmented-Green acceptance identity -/

/-- The source-derived occurrence detail has the energy required by the
source-facing Green ledger.  Both sides are independently defined. -/
def AuthenticatedSourceGreenEnergyMatch
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) : Prop :=
  authenticatedFiveRoleSourceVariance
      (finiteEulerAuthenticatedSourceCells cutoff point depth) =
    ‖finiteEulerAuthenticatedParentState cutoff point depth‖ ^ 2 -
      ‖finiteEulerAuthenticatedWeightedParentState cutoff point depth‖ ^ 2 -
      signedGreenFlux (canonicalEulerSourcePort cutoff point)

/-- On the center line with a closed Euler boundary, the required residual
vanishes.  Hence this particular first-child source insertion can match the
Green ledger only when its genuine occurrence variance vanishes. -/
theorem sourceVariance_zero_of_match_of_centered_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint} {depth : ℕ}
    (hcenter : point.1 = (1 / 2 : ℝ))
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hmatch : AuthenticatedSourceGreenEnergyMatch cutoff point depth) :
    authenticatedFiveRoleSourceVariance
        (finiteEulerAuthenticatedSourceCells cutoff point depth) = 0 := by
  have hflux :
      signedGreenFlux (canonicalEulerSourcePort cutoff point) = 0 := by
    obtain ⟨hvalue, hnormal⟩ :=
      canonicalEulerSourcePort_closed_of_boundary_zero hzero
    simp [signedGreenFlux, hvalue, hnormal]
  unfold AuthenticatedSourceGreenEnergyMatch at hmatch
  have hmultiplier : hierarchyMultiplier point = 1 := by
    simp [hierarchyMultiplier, hcenter]
  unfold finiteEulerAuthenticatedWeightedParentState at hmatch
  rw [hmultiplier, one_smul, hflux, sub_zero] at hmatch
  linarith

/-- Therefore any strictly positive authenticated source variance rejects
the first-child candidate at a centered closed Euler port. -/
theorem not_match_of_centered_boundary_zero_of_variance_pos
    {cutoff : ℕ} {point : SpectralPoint} {depth : ℕ}
    (hcenter : point.1 = (1 / 2 : ℝ))
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hvariance :
      0 < authenticatedFiveRoleSourceVariance
        (finiteEulerAuthenticatedSourceCells cutoff point depth)) :
    ¬ AuthenticatedSourceGreenEnergyMatch cutoff point depth := by
  intro hmatch
  have hvanish :=
    sourceVariance_zero_of_match_of_centered_boundary_zero
      hcenter hzero hmatch
  linarith

/-- The explicit finite match is exactly what upgrades the authenticated
candidate to the source-facing augmented conservative ledger. -/
theorem finiteEulerAuthenticated_augmentedGreen_of_match
    {cutoff : ℕ} {point : SpectralPoint} {depth : ℕ}
    (hmatch : AuthenticatedSourceGreenEnergyMatch cutoff point depth) :
    ‖finiteEulerAuthenticatedParentState cutoff point depth‖ ^ 2 -
        ‖finiteEulerAuthenticatedWeightedParentState cutoff point depth‖ ^ 2 =
      ‖authenticatedFiveRoleSourceDetail
        (finiteEulerAuthenticatedSourceCells cutoff point depth)‖ ^ 2 +
        signedGreenFlux (canonicalEulerSourcePort cutoff point) := by
  unfold AuthenticatedSourceGreenEnergyMatch at hmatch
  rw [norm_fiveRoleSourceDetail_sq]
  linarith

set_option maxHeartbeats 1000000 in
/-- At a closed source port, a nonzero parent and the authenticated energy
match force the forward centered half-plane inequality. -/
theorem leftHalfPlane_of_authenticatedMatch_of_boundary_zero
    {cutoff : ℕ} {point : SpectralPoint} {depth : ℕ}
    (hparent : finiteEulerAuthenticatedParentState cutoff point depth ≠ 0)
    (hzero : junctionBoundarySource cutoff
      (spectralPointComplex point) = 0)
    (hmatch : AuthenticatedSourceGreenEnergyMatch cutoff point depth) :
    point.1 ≤ (1 / 2 : ℝ) := by
  have hgreen :=
    finiteEulerAuthenticated_augmentedGreen_of_match hmatch
  have hflux :
      signedGreenFlux (canonicalEulerSourcePort cutoff point) = 0 := by
    obtain ⟨hvalue, hnormal⟩ :=
      canonicalEulerSourcePort_closed_of_boundary_zero hzero
    simp [signedGreenFlux, hvalue, hnormal]
  rw [hflux, add_zero] at hgreen
  have hdetail :
      0 ≤ ‖authenticatedFiveRoleSourceDetail
        (finiteEulerAuthenticatedSourceCells cutoff point depth)‖ ^ 2 :=
    sq_nonneg _
  have hnorm :
      ‖finiteEulerAuthenticatedWeightedParentState cutoff point depth‖ ≤
        ‖finiteEulerAuthenticatedParentState cutoff point depth‖ := by
    have hinput :
        0 ≤ ‖finiteEulerAuthenticatedParentState cutoff point depth‖ :=
      norm_nonneg _
    have houtput :
        0 ≤ ‖finiteEulerAuthenticatedWeightedParentState
          cutoff point depth‖ := norm_nonneg _
    nlinarith
  unfold finiteEulerAuthenticatedWeightedParentState at hnorm
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (hierarchyMultiplier_pos point)] at hnorm
  have hparentNorm :
      0 < ‖finiteEulerAuthenticatedParentState cutoff point depth‖ :=
    norm_pos_iff.mpr hparent
  have hmultiplier : hierarchyMultiplier point ≤ 1 := by
    nlinarith
  exact (hierarchyMultiplier_le_one_iff point).mp hmultiplier

end

end NativeEulerCAPAuthenticatedInterRoleCandidate
end AnalyticEEP
end HatHull
end EEPRH
