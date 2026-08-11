import EEPRH.AnalyticEEP.NativeEulerMellinCrossCarrierFactorization

/-!
# Arithmetic CAP scattering for the weighted Mellin transfer

The primitive Hat refinement already gives a parameter-free isometry `W`,
an isometric insertion `J`, and a contractive readout `P`.  This file adds the
smallest positive colligation capable of realizing the parameter-weighted
Mellin transfer on the forward-passive half-plane.

For `m = eta^(Re(s)-1/2) <= 1`, the visible and detail amplitudes are

`m` and `sqrt (1 - m^2)`.

They form an exact two-port isometry.  The visible port is precisely the
weighted Mellin transfer, while the detail port stores the complementary CAP
energy.  The construction is then inserted into two distinct authenticated
legal Hat hierarchy cells and propagated by the already-proved PF-normalized
refinement isometry.

The converse is equally important: on a nonzero state, the existence of any
isometric-carrier/contractive-readout realization forces `Re(s) <= 1/2`.
Consequently this construction does not assume a hidden pulled-back norm, and
it makes the exact remaining arithmetic admission boundary explicit.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerMellinArithmeticCAPScattering

open scoped Classical RealInnerProductSpace
open NativeCriticalStripDependency
open NativeCompletedXiEEP
open NativeEulerMellinCellwiseEmbedding
open NativeEulerMellinCrossCarrierFactorization
open NativeSpectralHatCoupling
open NativeXiCyclic
open NativeXiMellinEnergy
open NativeXiMellinSelectionBoundary
open NativeRiemannReduction

noncomputable section

/-! ## The positive two-port CAP colligation -/

/-- Visible and orthogonal-detail ports for one arithmetic CAP cell. -/
abbrev ArithmeticCAPPortHilbert :=
  PiLp 2 (fun _ : Fin 2 => SpectralHatHilbert)

/-- The complementary amplitude left after the visible Mellin multiplier. -/
def arithmeticCAPDefectAmplitude
    (point : SpectralPoint) : ℝ :=
  Real.sqrt (1 - hierarchyMultiplier point ^ 2)

/-- The visible port of the two-port CAP carrier. -/
def arithmeticCAPVisible :
    ArithmeticCAPPortHilbert →L[ℝ] SpectralHatHilbert :=
  PiLp.proj 2 (fun _ : Fin 2 => SpectralHatHilbert) 0

/-- The orthogonal detail/reservoir port of the two-port CAP carrier. -/
def arithmeticCAPDetail :
    ArithmeticCAPPortHilbert →L[ℝ] SpectralHatHilbert :=
  PiLp.proj 2 (fun _ : Fin 2 => SpectralHatHilbert) 1

/-- Forward-passive points have a real nonnegative defect energy. -/
theorem arithmeticCAP_defectRadicand_nonneg
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ)) :
    0 ≤ 1 - hierarchyMultiplier point ^ 2 := by
  have hmpos : 0 < hierarchyMultiplier point :=
    hierarchyMultiplier_pos point
  have hmle : hierarchyMultiplier point ≤ 1 :=
    (hierarchyMultiplier_le_one_iff point).2 hpoint
  nlinarith

/-- Exact Pythagorean identity for the visible and detail amplitudes. -/
theorem arithmeticCAP_amplitude_ledger
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ)) :
    hierarchyMultiplier point ^ 2 +
        arithmeticCAPDefectAmplitude point ^ 2 = 1 := by
  rw [arithmeticCAPDefectAmplitude,
    Real.sq_sqrt (arithmeticCAP_defectRadicand_nonneg point hpoint)]
  ring

/--
On the strict right half-plane no real detail amplitude can complete the
weighted Mellin multiplier to a positive lossless two-port cell.
-/
theorem no_real_arithmeticCAP_detail_of_strictRight
    (point : SpectralPoint)
    (hpoint : (1 / 2 : ℝ) < point.1)
    (detail : ℝ) :
    hierarchyMultiplier point ^ 2 + detail ^ 2 ≠ 1 := by
  have hmnotle : ¬ hierarchyMultiplier point ≤ 1 := by
    simpa [hierarchyMultiplier_le_one_iff point] using
      (not_le.mpr hpoint)
  have hmgt : 1 < hierarchyMultiplier point := lt_of_not_ge hmnotle
  nlinarith [sq_nonneg detail]

/--
One lossless arithmetic CAP scattering cell.  Coordinate zero is the visible
Mellin output and coordinate one is its orthogonal detail reservoir.
-/
def arithmeticCAPScatteringLinear
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ)) :
    SpectralHatHilbert →ₗ[ℝ] ArithmeticCAPPortHilbert where
  toFun state :=
    WithLp.toLp 2 fun port =>
      if port = 0 then
        hierarchyMultiplier point •
          coupledHatScaleShiftEquiv state
      else
        arithmeticCAPDefectAmplitude point •
          coupledHatScaleShiftEquiv state
  map_add' left right := by
    apply PiLp.ext
    intro port
    simp only [PiLp.toLp_apply, PiLp.add_apply]
    split <;> simp [map_add, smul_add]
  map_smul' scalar state := by
    apply PiLp.ext
    intro port
    simp only [PiLp.toLp_apply, PiLp.smul_apply]
    split <;> rw [map_smul] <;> exact smul_comm _ _ _

@[simp]
theorem arithmeticCAPScatteringLinear_visible
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ))
    (state : SpectralHatHilbert) :
    arithmeticCAPVisible
        (arithmeticCAPScatteringLinear point hpoint state) =
      hierarchyMultiplier point •
        coupledHatScaleShiftEquiv state :=
  by
    simp [arithmeticCAPVisible,
      arithmeticCAPScatteringLinear]

@[simp]
theorem arithmeticCAPScatteringLinear_detail
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ))
    (state : SpectralHatHilbert) :
    arithmeticCAPDetail
        (arithmeticCAPScatteringLinear point hpoint state) =
      arithmeticCAPDefectAmplitude point •
        coupledHatScaleShiftEquiv state :=
  by
    simp [arithmeticCAPDetail,
      arithmeticCAPScatteringLinear]

set_option maxHeartbeats 800000 in
/-- The arithmetic scattering cell is exactly norm preserving. -/
theorem norm_arithmeticCAPScatteringLinear
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ))
    (state : SpectralHatHilbert) :
    ‖arithmeticCAPScatteringLinear point hpoint state‖ = ‖state‖ := by
  have hmnonneg : 0 ≤ hierarchyMultiplier point :=
    (hierarchyMultiplier_pos point).le
  have hdnonneg : 0 ≤ arithmeticCAPDefectAmplitude point :=
    Real.sqrt_nonneg _
  have hsquare :
      ‖arithmeticCAPScatteringLinear point hpoint state‖ ^ 2 =
        ‖state‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [Fin.sum_univ_two]
    change
      ‖hierarchyMultiplier point •
          coupledHatScaleShiftEquiv state‖ ^ 2 +
        ‖arithmeticCAPDefectAmplitude point •
          coupledHatScaleShiftEquiv state‖ ^ 2 =
        ‖state‖ ^ 2
    rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hmnonneg,
      abs_of_nonneg hdnonneg,
      coupledHatScaleShiftEquiv.norm_map]
    calc
      (hierarchyMultiplier point * ‖state‖) ^ 2 +
          (arithmeticCAPDefectAmplitude point * ‖state‖) ^ 2 =
        (hierarchyMultiplier point ^ 2 +
            arithmeticCAPDefectAmplitude point ^ 2) *
          ‖state‖ ^ 2 := by ring
      _ = ‖state‖ ^ 2 := by
        rw [arithmeticCAP_amplitude_ledger point hpoint,
          one_mul]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · nlinarith [norm_nonneg
        (arithmeticCAPScatteringLinear point hpoint state),
      norm_nonneg state]

/-- The lossless arithmetic CAP scattering bundled as a linear isometry. -/
def arithmeticCAPScattering
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ)) :
    SpectralHatHilbert →ₗᵢ[ℝ] ArithmeticCAPPortHilbert :=
  LinearIsometry.mk
    (arithmeticCAPScatteringLinear point hpoint)
    (norm_arithmeticCAPScatteringLinear point hpoint)

/-- The visible projection of lossless scattering is exactly `T_s`. -/
theorem arithmeticCAP_visible_factorization
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ))
    (state : SpectralHatHilbert) :
    arithmeticCAPVisible
        (arithmeticCAPScattering point hpoint state) =
      spectralForwardHierarchyTransfer point state := by
  rfl

/--
Positive one-cell energy conservation: input energy is visible arithmetic
energy plus the orthogonal detail energy retained by the CAP cell.
-/
theorem arithmeticCAP_positive_cell_ledger
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ))
    (state : SpectralHatHilbert) :
    ‖state‖ ^ 2 =
      ‖spectralForwardHierarchyTransfer point state‖ ^ 2 +
        ‖arithmeticCAPDetail
            (arithmeticCAPScattering point hpoint state)‖ ^ 2 := by
  have hmnonneg : 0 ≤ hierarchyMultiplier point :=
    (hierarchyMultiplier_pos point).le
  have hdnonneg : 0 ≤ arithmeticCAPDefectAmplitude point :=
    Real.sqrt_nonneg _
  have hdetail :
      arithmeticCAPDetail
          (arithmeticCAPScattering point hpoint state) =
        arithmeticCAPDefectAmplitude point •
          coupledHatScaleShiftEquiv state := by
    change
      arithmeticCAPDetail
          (arithmeticCAPScatteringLinear point hpoint state) = _
    exact arithmeticCAPScatteringLinear_detail point hpoint state
  rw [norm_spectralForwardHierarchyTransfer, hdetail,
    norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hdnonneg,
    coupledHatScaleShiftEquiv.norm_map]
  change
    ‖state‖ ^ 2 =
      (hierarchyMultiplier point * ‖state‖) ^ 2 +
        (arithmeticCAPDefectAmplitude point * ‖state‖) ^ 2
  calc
    ‖state‖ ^ 2 =
        (hierarchyMultiplier point ^ 2 +
            arithmeticCAPDefectAmplitude point ^ 2) *
          ‖state‖ ^ 2 := by
      rw [arithmeticCAP_amplitude_ledger point hpoint,
        one_mul]
    _ = (hierarchyMultiplier point * ‖state‖) ^ 2 +
          (arithmeticCAPDefectAmplitude point * ‖state‖) ^ 2 := by
      ring

/-! ## Two distinct authenticated legal Hat cells -/

/-- A second legal depth-one `H` cell, using authenticated child slot one. -/
def mellinCAPDetailPatch : hierarchySystem.LegalPatch 1 :=
  ⟨fun _ => ⟨MetaTile.H, ⟨1, by decide⟩⟩,
    by
      intro index hasNext
      omega⟩

/-- The detail cell and the stationary visible cell are genuinely distinct. -/
theorem mellinCAPDetailPatch_ne_root :
    mellinCAPDetailPatch ≠ mellinCAPRootPatch := by
  intro heq
  have hstep := congrFun (congrArg Subtype.val heq) (0 : Fin 1)
  have hslot := congrArg (fun step : HierarchyStep => step.2.1) hstep
  change (1 : ℕ) = 0 at hslot
  omega

/-- Insert the visible/detail ports into two distinct legal Hat cells. -/
def arithmeticCAPCellEmbeddingLinear :
    ArithmeticCAPPortHilbert →ₗ[ℝ] MellinCAPHilbert 0 where
  toFun ports :=
    (PiLp.single 2 mellinCAPRootPatch (ports 0) :
        MellinCAPHilbert 0) +
      (PiLp.single 2 mellinCAPDetailPatch (ports 1) :
        MellinCAPHilbert 0)
  map_add' left right := by
    apply PiLp.ext
    intro patch
    by_cases hroot : patch = mellinCAPRootPatch
    · subst patch
      simp [mellinCAPDetailPatch_ne_root]
    · by_cases hdetail : patch = mellinCAPDetailPatch
      · subst patch
        simp [mellinCAPDetailPatch_ne_root, hroot]
      · simp [hroot, hdetail]
  map_smul' scalar state := by
    apply PiLp.ext
    intro patch
    by_cases hroot : patch = mellinCAPRootPatch
    · subst patch
      simp [mellinCAPDetailPatch_ne_root]
    · by_cases hdetail : patch = mellinCAPDetailPatch
      · subst patch
        simp [mellinCAPDetailPatch_ne_root, hroot]
      · simp [hroot, hdetail]

set_option maxHeartbeats 800000 in
/-- Two-port insertion into authenticated Hat cells preserves the norm. -/
theorem norm_arithmeticCAPCellEmbeddingLinear
    (ports : ArithmeticCAPPortHilbert) :
    ‖arithmeticCAPCellEmbeddingLinear ports‖ = ‖ports‖ := by
  have horth :
      inner ℝ
          (PiLp.single 2 mellinCAPRootPatch (ports 0) :
            MellinCAPHilbert 0)
          (PiLp.single 2 mellinCAPDetailPatch (ports 1) :
            MellinCAPHilbert 0) = 0 := by
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro patch _
    by_cases hroot : patch = mellinCAPRootPatch
    · subst patch
      simp [mellinCAPDetailPatch_ne_root]
    · simp [hroot]
  have hsquare :
      ‖arithmeticCAPCellEmbeddingLinear ports‖ ^ 2 =
        ‖ports‖ ^ 2 := by
    change
      ‖PiLp.single 2 mellinCAPRootPatch (ports 0) +
          (PiLp.single 2 mellinCAPDetailPatch (ports 1) :
            MellinCAPHilbert 0)‖ ^ 2 =
        ‖ports‖ ^ 2
    calc
      ‖PiLp.single 2 mellinCAPRootPatch (ports 0) +
          (PiLp.single 2 mellinCAPDetailPatch (ports 1) :
            MellinCAPHilbert 0)‖ ^ 2 =
        ‖(PiLp.single 2 mellinCAPRootPatch (ports 0) :
            MellinCAPHilbert 0)‖ ^ 2 +
          ‖(PiLp.single 2 mellinCAPDetailPatch (ports 1) :
            MellinCAPHilbert 0)‖ ^ 2 := by
          simpa [pow_two] using
            (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
              (PiLp.single 2 mellinCAPRootPatch (ports 0) :
                MellinCAPHilbert 0)
              (PiLp.single 2 mellinCAPDetailPatch (ports 1) :
                MellinCAPHilbert 0) horth)
      _ = ‖ports 0‖ ^ 2 + ‖ports 1‖ ^ 2 := by
        rw [PiLp.norm_single 2
              (fun _ : hierarchySystem.LegalPatch 1 =>
                SpectralHatHilbert)
              mellinCAPRootPatch (ports 0),
          PiLp.norm_single 2
              (fun _ : hierarchySystem.LegalPatch 1 =>
                SpectralHatHilbert)
              mellinCAPDetailPatch (ports 1)]
      _ = ‖ports‖ ^ 2 := by
        simpa [Fin.sum_univ_two] using
          (PiLp.norm_sq_eq_of_L2
            (fun _ : Fin 2 => SpectralHatHilbert) ports).symm
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · nlinarith [norm_nonneg
        (arithmeticCAPCellEmbeddingLinear ports),
      norm_nonneg ports]

/-- Isometric insertion of arithmetic ports into legal Hat hierarchy cells. -/
def arithmeticCAPCellEmbedding :
    ArithmeticCAPPortHilbert →ₗᵢ[ℝ] MellinCAPHilbert 0 :=
  LinearIsometry.mk arithmeticCAPCellEmbeddingLinear
    norm_arithmeticCAPCellEmbeddingLinear

/--
The complete depth-zero arithmetic CAP scattering: weighted Mellin transport
is realized inside two authenticated legal Hat cells without loss of energy.
-/
def arithmeticCAPLegalCellScattering
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ)) :
    SpectralHatHilbert →ₗᵢ[ℝ] MellinCAPHilbert 0 :=
  arithmeticCAPCellEmbedding.comp
    (arithmeticCAPScattering point hpoint)

/-! ## Refinement, telescoping, and completion-ready coherence -/

/-- Propagate the lossless arithmetic CAP cell through legal Hat refinement. -/
def arithmeticCAPScatteringAtDepth
    (depth : ℕ)
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ)) :
    SpectralHatHilbert →ₗᵢ[ℝ] MellinCAPHilbert depth :=
  match depth with
  | 0 => arithmeticCAPLegalCellScattering point hpoint
  | depth + 1 =>
      (mellinCAPPureRefineIsometry depth).comp
        (arithmeticCAPScatteringAtDepth depth point hpoint)

/-- Every finite refined scattering state has exactly the input norm. -/
theorem norm_arithmeticCAPScatteringAtDepth
    (depth : ℕ)
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ))
    (state : SpectralHatHilbert) :
    ‖arithmeticCAPScatteringAtDepth depth point hpoint state‖ =
      ‖state‖ :=
  (arithmeticCAPScatteringAtDepth depth point hpoint).norm_map state

/-- The finite family is coherent under one primitive legal refinement. -/
theorem arithmeticCAPScatteringAtDepth_succ
    (depth : ℕ)
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ))
    (state : SpectralHatHilbert) :
    arithmeticCAPScatteringAtDepth depth.succ point hpoint state =
      mellinCAPPureRefineIsometry depth
        (arithmeticCAPScatteringAtDepth depth point hpoint state) :=
  rfl

/-! ## The completed arithmetic CAP carrier -/

/-- The underlying isometric tower map for the two-cell arithmetic carrier. -/
def arithmeticCAPTowerMap
    (depth : ℕ) :
    MellinCAPHilbert depth → MellinCAPHilbert depth.succ :=
  mellinCAPPureRefineIsometry depth

/-- Every arithmetic CAP tower transition is an isometry. -/
theorem arithmeticCAPTowerMap_isometry
    (depth : ℕ) :
    Isometry (arithmeticCAPTowerMap depth) :=
  (mellinCAPPureRefineIsometry depth).isometry

/-- Metric direct limit of the refined arithmetic CAP cell carriers. -/
abbrev ArithmeticCAPInductiveLimit :=
  Metric.InductiveLimit
    (f := arithmeticCAPTowerMap)
    arithmeticCAPTowerMap_isometry

/-- Uniform completion of the arithmetic CAP direct limit. -/
abbrev ArithmeticCAPCompletion :=
  UniformSpace.Completion ArithmeticCAPInductiveLimit

/-- Insert a finite arithmetic CAP state into the common direct limit. -/
def arithmeticCAPToInductiveLimit
    (depth : ℕ)
    (state : MellinCAPHilbert depth) :
    ArithmeticCAPInductiveLimit :=
  Metric.toInductiveLimit
    arithmeticCAPTowerMap_isometry depth state

/-- Finite arithmetic CAP states embed isometrically in the direct limit. -/
theorem arithmeticCAPToInductiveLimit_isometry
    (depth : ℕ) :
    Isometry (arithmeticCAPToInductiveLimit depth) :=
  Metric.toInductiveLimit_isometry
    arithmeticCAPTowerMap_isometry depth

/-- Adjacent refinements denote the same completed arithmetic CAP state. -/
theorem arithmeticCAPToInductiveLimit_refine
    (depth : ℕ) :
    arithmeticCAPToInductiveLimit depth.succ ∘
        arithmeticCAPTowerMap depth =
      arithmeticCAPToInductiveLimit depth :=
  Metric.toInductiveLimit_commute
    arithmeticCAPTowerMap_isometry depth

/-- The globally completed arithmetic CAP scattering state. -/
def completedArithmeticCAPScattering
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ))
    (state : SpectralHatHilbert) :
    ArithmeticCAPCompletion :=
  UniformSpace.Completion.coe'
    (arithmeticCAPToInductiveLimit 0
      (arithmeticCAPScatteringAtDepth 0 point hpoint state))

/--
The completed scattering map is an isometry: neither direct-limit gluing nor
completion changes the positive one-cell energy ledger.
-/
theorem completedArithmeticCAPScattering_isometry
    (point : SpectralPoint)
    (hpoint : point.1 ≤ (1 / 2 : ℝ)) :
    Isometry (completedArithmeticCAPScattering point hpoint) :=
  UniformSpace.Completion.coe_isometry.comp <|
    (arithmeticCAPToInductiveLimit_isometry 0).comp <|
      (arithmeticCAPScatteringAtDepth 0 point hpoint).isometry

/-! ## Exact admission boundary -/

/--
For a nonzero mode, an arithmetic CAP scattering factorization exists exactly
on the forward-passive half-plane.
-/
theorem arithmeticCAPScattering_exists_iff_leftHalfPlane
    (point : SpectralPoint)
    {state : SpectralHatHilbert}
    (hstate : state ≠ 0) :
    (∃ (J : SpectralHatHilbert →ₗᵢ[ℝ]
          ArithmeticCAPPortHilbert)
        (P : ArithmeticCAPPortHilbert →L[ℝ]
          SpectralHatHilbert),
      (∀ x, ‖P x‖ ≤ ‖x‖) ∧
      spectralForwardHierarchyTransfer point state = P (J state)) ↔
      point.1 ≤ (1 / 2 : ℝ) := by
  constructor
  · rintro ⟨J, P, hP, hfactor⟩
    rw [← norm_spectralForwardHierarchyTransfer_le_iff point hstate]
    rw [hfactor]
    calc
      ‖P (J state)‖ ≤ ‖J state‖ := hP _
      _ = ‖state‖ := J.norm_map _
  · intro hpoint
    refine ⟨arithmeticCAPScattering point hpoint,
      arithmeticCAPVisible, ?_, ?_⟩
    · intro ports
      have hsquare := PiLp.norm_sq_eq_of_L2
        (fun _ : Fin 2 => SpectralHatHilbert) ports
      rw [Fin.sum_univ_two] at hsquare
      have hvisibleNonneg : 0 ≤ ‖arithmeticCAPVisible ports‖ :=
        norm_nonneg _
      have hportsNonneg : 0 ≤ ‖ports‖ := norm_nonneg _
      have hdetailSq : 0 ≤ ‖ports 1‖ ^ 2 := sq_nonneg _
      change ‖ports 0‖ ≤ ‖ports‖
      nlinarith
    · exact (arithmeticCAP_visible_factorization point hpoint state).symm

/-- No positive lossless arithmetic CAP factorization exists strictly right. -/
theorem no_arithmeticCAPScattering_of_strictRight
    (point : SpectralPoint)
    {state : SpectralHatHilbert}
    (hstate : state ≠ 0)
    (hpoint : (1 / 2 : ℝ) < point.1) :
    ¬ ∃ (J : SpectralHatHilbert →ₗᵢ[ℝ]
            ArithmeticCAPPortHilbert)
        (P : ArithmeticCAPPortHilbert →L[ℝ]
            SpectralHatHilbert),
      (∀ x, ‖P x‖ ≤ ‖x‖) ∧
      spectralForwardHierarchyTransfer point state = P (J state) := by
  rw [arithmeticCAPScattering_exists_iff_leftHalfPlane point hstate]
  exact not_le.mpr hpoint

/-! ## Native Xi admission and the exact RH-strength boundary -/

/--
Every native Xi zero admits a lossless arithmetic CAP scattering whose
visible port is its parameter-weighted nonzero Mellin mode.

Unlike bare primitive refinement, this statement explicitly requires the
arithmetic detail port to exist at every zero.  The following theorems prove
that this is exactly the forward zero-mode selection statement.
-/
def NativeXiArithmeticCAPScatteringAdmission : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      ∃ (J : SpectralHatHilbert →ₗᵢ[ℝ]
            ArithmeticCAPPortHilbert)
          (P : ArithmeticCAPPortHilbert →L[ℝ]
            SpectralHatHilbert),
        (∀ x, ‖P x‖ ≤ ‖x‖) ∧
        spectralForwardHierarchyTransfer (sigma, tau)
            (pairedMellinHatMode sigma tau) =
          P (J (pairedMellinHatMode sigma tau))

/-- Arithmetic CAP scattering admission is exactly Mellin-mode selection. -/
theorem nativeXiArithmeticCAPScatteringAdmission_iff_selection :
    NativeXiArithmeticCAPScatteringAdmission ↔
      NativeXiMellinModeSelection := by
  constructor
  · intro hadmission sigma tau hzero
    obtain ⟨J, P, hP, hfactor⟩ :=
      hadmission sigma tau hzero
    rw [hfactor]
    calc
      ‖P (J (pairedMellinHatMode sigma tau))‖ ≤
          ‖J (pairedMellinHatMode sigma tau)‖ := hP _
      _ = ‖pairedMellinHatMode sigma tau‖ :=
        J.norm_map _
  · intro hselection sigma tau hzero
    have hstate : pairedMellinHatMode sigma tau ≠ 0 :=
      pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero hzero
    have hpoint : sigma ≤ (1 / 2 : ℝ) := by
      rw [← norm_spectralForwardHierarchyTransfer_le_iff
        (sigma, tau) hstate]
      exact hselection sigma tau hzero
    exact
      (arithmeticCAPScattering_exists_iff_leftHalfPlane
        (sigma, tau) hstate).2 hpoint

/--
The new arithmetic CAP admission law is equivalent to centered native Xi
zeros.  Reflection supplies the reverse inequality automatically.
-/
theorem nativeXiArithmeticCAPScatteringAdmission_iff_criticalLine :
    NativeXiArithmeticCAPScatteringAdmission ↔
      (∀ sigma tau : ℝ,
        nativeXiEEP sigma tau = 0 →
          sigma = (1 / 2 : ℝ)) := by
  rw [nativeXiArithmeticCAPScatteringAdmission_iff_selection,
    nativeXiMellinModeSelection_iff_criticalLine]

/--
Closed downstream implication: an incidence-derived proof that every native
Xi zero selects the arithmetic CAP scattering proves Mathlib's exact RH.
-/
theorem riemannHypothesis_of_nativeXiArithmeticCAPScatteringAdmission
    (hadmission : NativeXiArithmeticCAPScatteringAdmission) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_nativeXiCriticalLine
  exact
    nativeXiArithmeticCAPScatteringAdmission_iff_criticalLine.mp
      hadmission

end

end NativeEulerMellinArithmeticCAPScattering
end AnalyticEEP
end HatHull
end EEPRH
