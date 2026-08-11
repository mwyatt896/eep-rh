import EEPRH.AnalyticEEP.NativeFaithfulHatCylinderCompletedTower

/-!
# Spectral reality on the faithful real two-phase CAP carrier

`SpectralHatHilbert` is the real two-channel realization of a complex
Hilbert coefficient.  This file keeps that native representation and proves
the Hilbert--Polya reality step directly.  The quarter-turn is the complex
structure.  The faithful global generator commutes with it, the positive
gauge preserves it, and it is skew-adjoint in the positive real metric.

Therefore any nonzero centered phase mode of the symmetric faithful pencil
has zero phase-imaginary coordinate.  No Euler mode is asserted here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeFaithfulHatCylinderSpectralReality

open scoped RealInnerProductSpace
open NativeSpectralEulerOperator
open NativeSpectralHatCoupling
open NativeSpectralEulerHalfPlane
open NativeEulerMellinCellwiseEmbedding
open NativeFaithfulHatCylinderPositiveCAP
open NativeFaithfulHatCylinderGlobalPencil

noncomputable section

theorem inner_spectralHatQuarterTurn_skew
    (left right : SpectralHatHilbert) :
    inner ℝ (spectralHatQuarterTurn left) right =
      -inner ℝ left (spectralHatQuarterTurn right) := by
  rw [eq_spectralHatMk_channels left,
    eq_spectralHatMk_channels right]
  simp only [spectralHatQuarterTurn,
    spectralHatRe_mk, spectralHatIm_mk,
    inner_spectralHatMk, inner_neg_left,
    inner_neg_right]
  ring

theorem inner_spectralHat_self_quarter
    (state : SpectralHatHilbert) :
    inner ℝ state (spectralHatQuarterTurn state) = 0 := by
  have hskew := inner_spectralHatQuarterTurn_skew state state
  have hcomm :
      inner ℝ (spectralHatQuarterTurn state) state =
        inner ℝ state (spectralHatQuarterTurn state) :=
    real_inner_comm _ _
  linarith

theorem spectralHatQuarterTurn_add
    (left right : SpectralHatHilbert) :
    spectralHatQuarterTurn (left + right) =
      spectralHatQuarterTurn left + spectralHatQuarterTurn right := by
  apply spectralHat_ext <;>
    simp [spectralHatQuarterTurn, add_comm]

theorem spectralHatQuarterTurn_smul
    (scalar : ℝ) (state : SpectralHatHilbert) :
    spectralHatQuarterTurn (scalar • state) =
      scalar • spectralHatQuarterTurn state := by
  rw [eq_spectralHatMk_channels state]
  apply spectralHat_ext <;>
    simp [spectralHatQuarterTurn] <;>
    module

theorem spectralHatQuarterTurn_neg
    (state : SpectralHatHilbert) :
    spectralHatQuarterTurn (-state) =
      -spectralHatQuarterTurn state := by
  simpa only [neg_one_smul ℝ] using
    spectralHatQuarterTurn_smul (-1) state

/-- Quarter-turn at every authenticated cylinder. -/
def mellinCAPQuarterTurn
    (depth : ℕ) (state : MellinCAPHilbert depth) :
    MellinCAPHilbert depth :=
  WithLp.toLp 2 fun patch => spectralHatQuarterTurn (state patch)

theorem mellinCAPQuarterTurn_add
    (depth : ℕ) (left right : MellinCAPHilbert depth) :
    mellinCAPQuarterTurn depth (left + right) =
      mellinCAPQuarterTurn depth left + mellinCAPQuarterTurn depth right := by
  apply PiLp.ext
  intro patch
  exact spectralHatQuarterTurn_add (left patch) (right patch)

theorem mellinCAPQuarterTurn_neg
    (depth : ℕ) (state : MellinCAPHilbert depth) :
    mellinCAPQuarterTurn depth (-state) =
      -mellinCAPQuarterTurn depth state := by
  apply PiLp.ext
  intro patch
  exact spectralHatQuarterTurn_neg (state patch)

theorem mellinCAPQuarterTurn_smul
    (depth : ℕ) (scalar : ℝ) (state : MellinCAPHilbert depth) :
    mellinCAPQuarterTurn depth (scalar • state) =
      scalar • mellinCAPQuarterTurn depth state := by
  apply PiLp.ext
  intro patch
  exact spectralHatQuarterTurn_smul scalar (state patch)

theorem inner_mellinCAPQuarterTurn_skew
    (depth : ℕ) (left right : MellinCAPHilbert depth) :
    inner ℝ (mellinCAPQuarterTurn depth left) right =
      -inner ℝ left (mellinCAPQuarterTurn depth right) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro patch _
  exact inner_spectralHatQuarterTurn_skew (left patch) (right patch)

theorem norm_mellinCAPQuarterTurn
    (depth : ℕ) (state : MellinCAPHilbert depth) :
    ‖mellinCAPQuarterTurn depth state‖ = ‖state‖ := by
  have hsquare :
      ‖mellinCAPQuarterTurn depth state‖ ^ 2 = ‖state‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro patch _
    change ‖spectralHatQuarterTurn (state patch)‖ ^ 2 =
      ‖state patch‖ ^ 2
    rw [norm_spectralHatQuarterTurn]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · nlinarith [norm_nonneg (mellinCAPQuarterTurn depth state),
      norm_nonneg state]

/-- Complex structure on both faithful CAP-domain ports. -/
def faithfulCAPDomainQuarterTurn
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    FaithfulCAPDomain depth :=
  WithLp.toLp 2 fun index =>
    mellinCAPQuarterTurn depth.succ (state index)

/-- Complex structure on all four positive chiral channels. -/
def faithfulCAPCarrierQuarterTurn
    (depth : ℕ) (state : FaithfulCAPCarrier depth) :
    FaithfulCAPCarrier depth :=
  WithLp.toLp 2 fun index =>
    mellinCAPQuarterTurn depth.succ (state index)

theorem faithfulCAPCarrierQuarterTurn_add
    (depth : ℕ) (left right : FaithfulCAPCarrier depth) :
    faithfulCAPCarrierQuarterTurn depth (left + right) =
      faithfulCAPCarrierQuarterTurn depth left +
        faithfulCAPCarrierQuarterTurn depth right := by
  apply PiLp.ext
  intro index
  exact mellinCAPQuarterTurn_add depth.succ (left index) (right index)

theorem inner_faithfulCAPCarrierQuarterTurn_skew
    (depth : ℕ) (left right : FaithfulCAPCarrier depth) :
    inner ℝ (faithfulCAPCarrierQuarterTurn depth left) right =
      -inner ℝ left (faithfulCAPCarrierQuarterTurn depth right) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro index _
  exact inner_mellinCAPQuarterTurn_skew depth.succ
    (left index) (right index)

theorem inner_faithfulCAPCarrier_self_quarter
    (depth : ℕ) (state : FaithfulCAPCarrier depth) :
    inner ℝ state (faithfulCAPCarrierQuarterTurn depth state) = 0 := by
  have hskew := inner_faithfulCAPCarrierQuarterTurn_skew depth state state
  have hcomm :
      inner ℝ (faithfulCAPCarrierQuarterTurn depth state) state =
        inner ℝ state (faithfulCAPCarrierQuarterTurn depth state) :=
    real_inner_comm _ _
  linarith

theorem norm_faithfulCAPCarrierQuarterTurn
    (depth : ℕ) (state : FaithfulCAPCarrier depth) :
    ‖faithfulCAPCarrierQuarterTurn depth state‖ = ‖state‖ := by
  have hsquare :
      ‖faithfulCAPCarrierQuarterTurn depth state‖ ^ 2 = ‖state‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro index _
    change ‖mellinCAPQuarterTurn depth.succ (state index)‖ ^ 2 =
      ‖state index‖ ^ 2
    rw [norm_mellinCAPQuarterTurn]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · nlinarith [norm_nonneg (faithfulCAPCarrierQuarterTurn depth state),
      norm_nonneg state]

theorem faithfulCAPPositiveEmbedding_quarterTurn
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    faithfulCAPPositiveEmbeddingLinear depth
        (faithfulCAPDomainQuarterTurn depth state) =
      faithfulCAPCarrierQuarterTurn depth
        (faithfulCAPPositiveEmbeddingLinear depth state) := by
  apply PiLp.ext
  intro index
  fin_cases index
  · change mellinCAPQuarterTurn depth.succ (state 0) +
        mellinCAPQuarterTurn depth.succ (state 1) =
      mellinCAPQuarterTurn depth.succ (state 0 + state 1)
    exact (mellinCAPQuarterTurn_add depth.succ _ _).symm
  · change mellinCAPQuarterTurn depth.succ (state 0) +
        mellinCAPQuarterTurn depth.succ (state 1) =
      mellinCAPQuarterTurn depth.succ (state 0 + state 1)
    exact (mellinCAPQuarterTurn_add depth.succ _ _).symm
  · rfl
  · rfl

theorem coupledHatScaleAdjacency_quarterTurn
    (state : SpectralHatHilbert) :
    coupledHatScaleAdjacencyAction
        (spectralHatQuarterTurn state) =
      spectralHatQuarterTurn
        (coupledHatScaleAdjacencyAction state) := by
  apply spectralHat_ext <;>
    simp [coupledHatScaleAdjacencyAction,
      spectralHatQuarterTurn, add_comm]

theorem mellinCAPScaleAdjacency_quarterTurn
    (depth : ℕ) (state : MellinCAPHilbert depth) :
    mellinCAPScaleAdjacencyLinear depth
        (mellinCAPQuarterTurn depth state) =
      mellinCAPQuarterTurn depth
        (mellinCAPScaleAdjacencyLinear depth state) := by
  apply PiLp.ext
  intro patch
  exact coupledHatScaleAdjacency_quarterTurn (state patch)

theorem faithfulCAPDomainDiagonalAdjacency_quarterTurn
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    faithfulCAPDomainDiagonalAdjacency depth
        (faithfulCAPDomainQuarterTurn depth state) =
      faithfulCAPDomainQuarterTurn depth
        (faithfulCAPDomainDiagonalAdjacency depth state) := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    exact mellinCAPScaleAdjacency_quarterTurn depth.succ _

theorem faithfulCAPCompanionSubstitution_quarterTurn
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    faithfulCAPCompanionSubstitution depth
        (faithfulCAPDomainQuarterTurn depth state) =
      faithfulCAPDomainQuarterTurn depth
        (faithfulCAPCompanionSubstitution depth state) := by
  apply PiLp.ext
  intro index
  fin_cases index
  · change -mellinCAPQuarterTurn depth.succ (state 1) =
      mellinCAPQuarterTurn depth.succ (-state 1)
    exact (mellinCAPQuarterTurn_neg depth.succ _).symm
  · change mellinCAPQuarterTurn depth.succ (state 0) +
        (3 : ℝ) • mellinCAPQuarterTurn depth.succ (state 1) =
      mellinCAPQuarterTurn depth.succ
        (state 0 + (3 : ℝ) • state 1)
    rw [mellinCAPQuarterTurn_add, mellinCAPQuarterTurn_smul]

theorem faithfulCAPGlobalGenerator_quarterTurn
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    faithfulCAPGlobalGenerator depth
        (faithfulCAPDomainQuarterTurn depth state) =
      faithfulCAPCarrierQuarterTurn depth
        (faithfulCAPGlobalGenerator depth state) := by
  unfold faithfulCAPGlobalGenerator
    faithfulCAPPositiveScaleGenerator
    faithfulCAPGaugedGenerator
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  rw [faithfulCAPDomainDiagonalAdjacency_quarterTurn,
    faithfulCAPCompanionSubstitution_quarterTurn,
    faithfulCAPPositiveEmbedding_quarterTurn,
    faithfulCAPPositiveEmbedding_quarterTurn]
  exact (faithfulCAPCarrierQuarterTurn_add depth _ _).symm

/-! ## Naturality under authenticated Hat refinement -/

theorem mellinCAPQuarterTurn_refine
    (depth : ℕ) (state : MellinCAPHilbert depth) :
    mellinCAPQuarterTurn depth.succ
        (mellinCAPPureRefine depth state) =
      mellinCAPPureRefine depth
        (mellinCAPQuarterTurn depth state) := by
  apply PiLp.ext
  intro next
  apply spectralHat_ext <;>
    simp [mellinCAPQuarterTurn, mellinCAPPureRefine_apply,
      spectralHatQuarterTurn]

theorem faithfulCAPDomainQuarterTurn_refine
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    faithfulCAPDomainQuarterTurn depth.succ
        (faithfulCAPDomainRefine depth state) =
      faithfulCAPDomainRefine depth
        (faithfulCAPDomainQuarterTurn depth state) := by
  apply PiLp.ext
  intro index
  exact mellinCAPQuarterTurn_refine depth.succ (state index)

theorem faithfulCAPCarrierQuarterTurn_refine
    (depth : ℕ) (state : FaithfulCAPCarrier depth) :
    faithfulCAPCarrierQuarterTurn depth.succ
        (faithfulCAPCarrierRefine depth state) =
      faithfulCAPCarrierRefine depth
        (faithfulCAPCarrierQuarterTurn depth state) := by
  apply PiLp.ext
  intro index
  exact mellinCAPQuarterTurn_refine depth.succ (state index)

theorem faithfulCAPCarrierRefine_add
    (depth : ℕ) (left right : FaithfulCAPCarrier depth) :
    faithfulCAPCarrierRefine depth (left + right) =
      faithfulCAPCarrierRefine depth left +
        faithfulCAPCarrierRefine depth right := by
  apply PiLp.ext
  intro index
  exact (mellinCAPPureRefineIsometry depth.succ).map_add
    (left index) (right index)

theorem faithfulCAPCarrierRefine_smul
    (depth : ℕ) (scalar : ℝ) (state : FaithfulCAPCarrier depth) :
    faithfulCAPCarrierRefine depth (scalar • state) =
      scalar • faithfulCAPCarrierRefine depth state := by
  apply PiLp.ext
  intro index
  exact (mellinCAPPureRefineIsometry depth.succ).map_smul
    scalar (state index)

@[simp]
theorem faithfulCAPCarrierRefine_zero
    (depth : ℕ) :
    faithfulCAPCarrierRefine depth 0 = 0 := by
  apply PiLp.ext
  intro index
  exact (mellinCAPPureRefineIsometry depth.succ).map_zero

theorem faithfulCAPCarrierRefine_injective
    (depth : ℕ) :
    Function.Injective (faithfulCAPCarrierRefine depth) := by
  intro left right heq
  apply PiLp.ext
  intro index
  apply (mellinCAPPureRefineIsometry depth.succ).injective
  exact congrArg (fun state => state index) heq

/-- Native complex-phase action on the faithful positive carrier. -/
def faithfulCAPCarrierPhaseAction
    (depth : ℕ) (value : PhaseScalar)
    (state : FaithfulCAPCarrier depth) : FaithfulCAPCarrier depth :=
  phaseRe value • state +
    phaseIm value • faithfulCAPCarrierQuarterTurn depth state

theorem faithfulCAPCarrierPhaseAction_refine
    (depth : ℕ) (value : PhaseScalar)
    (state : FaithfulCAPCarrier depth) :
    faithfulCAPCarrierRefine depth
        (faithfulCAPCarrierPhaseAction depth value state) =
      faithfulCAPCarrierPhaseAction depth.succ value
        (faithfulCAPCarrierRefine depth state) := by
  rw [faithfulCAPCarrierPhaseAction,
    faithfulCAPCarrierRefine_add,
    faithfulCAPCarrierRefine_smul,
    faithfulCAPCarrierRefine_smul,
    ← faithfulCAPCarrierQuarterTurn_refine]
  rfl

/-- Centered pencil equation in native real two-phase coordinates. -/
def IsFaithfulCAPCenteredMode
    (depth : ℕ) (value : PhaseScalar)
    (mode : FaithfulCAPDomain depth) : Prop :=
  faithfulCAPGlobalGenerator depth mode +
      faithfulCAPCarrierPhaseAction depth value
        (faithfulCAPPositiveEmbeddingLinear depth mode) = 0

theorem IsFaithfulCAPCenteredMode.refine
    {depth : ℕ} {value : PhaseScalar}
    {mode : FaithfulCAPDomain depth}
    (hmode : IsFaithfulCAPCenteredMode depth value mode) :
    IsFaithfulCAPCenteredMode depth.succ value
      (faithfulCAPDomainRefine depth mode) := by
  unfold IsFaithfulCAPCenteredMode at hmode ⊢
  rw [faithfulCAPGlobalGenerator_refine,
    faithfulCAPPositiveEmbedding_refine,
    ← faithfulCAPCarrierPhaseAction_refine,
    ← faithfulCAPCarrierRefine_add,
    hmode,
    faithfulCAPCarrierRefine_zero]

theorem faithfulCAPPositiveEmbedding_refine_ne_zero
    {depth : ℕ} {mode : FaithfulCAPDomain depth}
    (hnonzero : faithfulCAPPositiveEmbeddingLinear depth mode ≠ 0) :
    faithfulCAPPositiveEmbeddingLinear depth.succ
        (faithfulCAPDomainRefine depth mode) ≠ 0 := by
  rw [faithfulCAPPositiveEmbedding_refine]
  intro hzero
  apply hnonzero
  apply faithfulCAPCarrierRefine_injective depth
  rw [hzero, faithfulCAPCarrierRefine_zero]

/-- The finite faithful Hilbert--Polya step: a nonzero visible mode of the
positive symmetric CAP pencil has no imaginary phase coordinate. -/
theorem phaseIm_eq_zero_of_faithfulCAPCenteredMode
    (depth : ℕ) (value : PhaseScalar)
    (mode : FaithfulCAPDomain depth)
    (hmode : IsFaithfulCAPCenteredMode depth value mode)
    (hvisible : faithfulCAPPositiveEmbeddingLinear depth mode ≠ 0) :
    phaseIm value = 0 := by
  let visible := faithfulCAPPositiveEmbeddingLinear depth mode
  let generated := faithfulCAPGlobalGenerator depth mode
  let jvisible := faithfulCAPCarrierQuarterTurn depth visible
  have hcross : inner ℝ generated jvisible = 0 := by
    have hsymmetric := faithfulCAPGlobalGenerator_symmetric depth
      mode (faithfulCAPDomainQuarterTurn depth mode)
    rw [faithfulCAPPositiveEmbedding_quarterTurn,
      faithfulCAPGlobalGenerator_quarterTurn] at hsymmetric
    have hskew := inner_faithfulCAPCarrierQuarterTurn_skew depth
      visible generated
    have hcomm := real_inner_comm generated jvisible
    change inner ℝ generated jvisible = 0
    change inner ℝ generated jvisible =
      inner ℝ visible (faithfulCAPCarrierQuarterTurn depth generated)
        at hsymmetric
    change inner ℝ jvisible generated =
      -inner ℝ visible (faithfulCAPCarrierQuarterTurn depth generated)
        at hskew
    nlinarith
  have horth : inner ℝ visible jvisible = 0 := by
    exact inner_faithfulCAPCarrier_self_quarter depth visible
  have hjself : inner ℝ jvisible jvisible = ‖visible‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖faithfulCAPCarrierQuarterTurn depth visible‖ ^ 2 =
      ‖visible‖ ^ 2
    rw [norm_faithfulCAPCarrierQuarterTurn]
  have haction :
      inner ℝ (faithfulCAPCarrierPhaseAction depth value visible)
          jvisible = phaseIm value * ‖visible‖ ^ 2 := by
    simp only [faithfulCAPCarrierPhaseAction, inner_add_left,
      inner_smul_left]
    rw [horth, hjself]
    simp
  have hmodeInner := congrArg
    (fun state : FaithfulCAPCarrier depth => inner ℝ state jvisible)
    hmode
  change inner ℝ
      (generated + faithfulCAPCarrierPhaseAction depth value visible)
      jvisible = inner ℝ 0 jvisible at hmodeInner
  rw [inner_add_left, inner_zero_left, hcross, haction] at hmodeInner
  have hnorm : ‖visible‖ ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hvisible)
  exact (mul_eq_zero.mp (by linarith : phaseIm value * ‖visible‖ ^ 2 = 0)).resolve_right hnorm

end

end NativeFaithfulHatCylinderSpectralReality
end AnalyticEEP
end HatHull
end EEPRH
