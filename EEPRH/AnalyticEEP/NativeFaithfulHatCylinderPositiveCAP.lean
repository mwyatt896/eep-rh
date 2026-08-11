import EEPRH.AnalyticEEP.NativeFaithfulHatCylinderScaleFlow

/-!
# Faithful Hat cylinders in the positive chiral CAP carrier

The rank-four chiral chart `(x,y) ↦ (x+y,x+y,x,y)` is applied here to the
repaired occurrence-faithful Hat-cylinder Hilbert space.  Its four positive
channels therefore retain every finite cylinder address, the bilateral
inflation coordinate in every coefficient, and both scale-memory ports.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeFaithfulHatCylinderPositiveCAP

open scoped RealInnerProductSpace
open NativeEulerMellinCellwiseEmbedding
open NativeEulerMellinScaleMemoryColligation
open NativeFaithfulHatCylinderSynthesis
open NativeFaithfulHatCylinderProjections
open NativeFaithfulHatCylinderScaleFlow

noncomputable section

abbrev FaithfulCAPDomain (depth : ℕ) :=
  PiLp 2 (fun _ : Fin 2 => MellinCAPHilbert depth.succ)

abbrev FaithfulCAPCarrier (depth : ℕ) :=
  PiLp 2 (fun _ : Fin 4 => MellinCAPHilbert depth.succ)

def scaleMemoryToCAPDomain
    (depth : ℕ) (state : MellinScaleMemoryState depth) :
    FaithfulCAPDomain depth :=
  WithLp.toLp 2 ![state.visible, state.memory]

def capDomainToScaleMemory
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    MellinScaleMemoryState depth :=
  ⟨state 0, state 1⟩

@[simp]
theorem capDomainToScaleMemory_toCAPDomain
    (depth : ℕ) (state : MellinScaleMemoryState depth) :
    capDomainToScaleMemory depth
        (scaleMemoryToCAPDomain depth state) = state := by
  ext <;> rfl

@[simp]
theorem scaleMemoryToCAPDomain_toScaleMemory
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    scaleMemoryToCAPDomain depth
        (capDomainToScaleMemory depth state) = state := by
  apply PiLp.ext
  intro index
  fin_cases index <;> rfl

/-- The real positive chiral chart over complete Hat-cylinder coefficients. -/
def faithfulCAPPositiveEmbeddingLinear
    (depth : ℕ) :
    FaithfulCAPDomain depth →ₗ[ℝ] FaithfulCAPCarrier depth where
  toFun state := WithLp.toLp 2 ![
    state 0 + state 1,
    state 0 + state 1,
    state 0,
    state 1
  ]
  map_add' left right := by
    apply PiLp.ext
    intro index
    fin_cases index <;> simp <;> module
  map_smul' scalar state := by
    apply PiLp.ext
    intro index
    fin_cases index <;> simp [smul_add]

def faithfulCAPPositiveProjection
    (depth : ℕ) (state : FaithfulCAPCarrier depth) :
    FaithfulCAPDomain depth :=
  WithLp.toLp 2 ![state 2, state 3]

@[simp]
theorem faithfulCAPPositiveProjection_leftInverse
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    faithfulCAPPositiveProjection depth
        (faithfulCAPPositiveEmbeddingLinear depth state) = state := by
  apply PiLp.ext
  intro index
  fin_cases index <;> rfl

theorem faithfulCAPPositiveEmbedding_injective
    (depth : ℕ) :
    Function.Injective (faithfulCAPPositiveEmbeddingLinear depth) := by
  intro left right heq
  simpa using congrArg (faithfulCAPPositiveProjection depth) heq

def faithfulCAPPositiveEnergy
    (depth : ℕ) (state : FaithfulCAPCarrier depth) : ℝ :=
  ‖state‖ ^ 2

theorem faithfulCAPPositiveEnergy_nonnegative
    (depth : ℕ) (state : FaithfulCAPCarrier depth) :
    0 ≤ faithfulCAPPositiveEnergy depth state := by
  exact sq_nonneg _

theorem faithfulCAPPositiveEnergy_embedding_eq_zero_iff
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    faithfulCAPPositiveEnergy depth
        (faithfulCAPPositiveEmbeddingLinear depth state) = 0 ↔
      state = 0 := by
  constructor
  · intro henergy
    have hnorm : ‖faithfulCAPPositiveEmbeddingLinear depth state‖ = 0 := by
      have hnonneg := norm_nonneg
        (faithfulCAPPositiveEmbeddingLinear depth state)
      unfold faithfulCAPPositiveEnergy at henergy
      nlinarith
    have hembed : faithfulCAPPositiveEmbeddingLinear depth state = 0 :=
      norm_eq_zero.mp hnorm
    apply faithfulCAPPositiveEmbedding_injective depth
    simpa using hembed
  · rintro rfl
    simp [faithfulCAPPositiveEnergy]

/-- CAP companion substitution `(x,y) ↦ (-y,x+3y)` on faithful ports. -/
def faithfulCAPCompanionSubstitution
    (depth : ℕ) :
    FaithfulCAPDomain depth →ₗ[ℝ] FaithfulCAPDomain depth where
  toFun state := WithLp.toLp 2 ![
    -state 1,
    state 0 + (3 : ℝ) • state 1
  ]
  map_add' left right := by
    apply PiLp.ext
    intro index
    fin_cases index <;> simp <;> module
  map_smul' scalar state := by
    apply PiLp.ext
    intro index
    fin_cases index <;> simp [smul_add] <;> module

def faithfulCAPGaugedGenerator
    (depth : ℕ) :
    FaithfulCAPDomain depth →ₗ[ℝ] FaithfulCAPCarrier depth :=
  (faithfulCAPPositiveEmbeddingLinear depth).comp
    (faithfulCAPCompanionSubstitution depth)

theorem faithfulCAPSubstitution_symmetric
    (depth : ℕ) (left right : FaithfulCAPDomain depth) :
    inner ℝ
        (faithfulCAPGaugedGenerator depth left)
        (faithfulCAPPositiveEmbeddingLinear depth right) =
      inner ℝ
        (faithfulCAPPositiveEmbeddingLinear depth left)
        (faithfulCAPGaugedGenerator depth right) := by
  simp only [faithfulCAPGaugedGenerator, LinearMap.comp_apply,
    faithfulCAPPositiveEmbeddingLinear,
    faithfulCAPCompanionSubstitution]
  rw [PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_four, Fin.sum_univ_four]
  change
    inner ℝ (-left 1 + (left 0 + (3 : ℝ) • left 1))
          (right 0 + right 1) +
        inner ℝ (-left 1 + (left 0 + (3 : ℝ) • left 1))
          (right 0 + right 1) +
        inner ℝ (-left 1) (right 0) +
        inner ℝ (left 0 + (3 : ℝ) • left 1) (right 1) =
      inner ℝ (left 0 + left 1)
          (-right 1 + (right 0 + (3 : ℝ) • right 1)) +
        inner ℝ (left 0 + left 1)
          (-right 1 + (right 0 + (3 : ℝ) • right 1)) +
        inner ℝ (left 0) (-right 1) +
        inner ℝ (left 1) (right 0 + (3 : ℝ) • right 1)
  have h01 : inner ℝ (left 0) (right 1) =
      inner ℝ (right 1) (left 0) := real_inner_comm _ _
  have h10 : inner ℝ (left 1) (right 0) =
      inner ℝ (right 0) (left 1) := real_inner_comm _ _
  simp only [inner_add_left, inner_add_right,
    inner_neg_left, inner_neg_right,
    inner_smul_left, inner_smul_right]
  norm_num
  rw [real_inner_comm (right 1) (left 0),
    real_inner_comm (right 0) (left 1)]
  ring

def hatCylinderPositiveCAPEmbedding
    (depth : ℕ) (state : HatCylinderScaleMemoryState depth) :
    FaithfulCAPCarrier depth :=
  faithfulCAPPositiveEmbeddingLinear depth
    (scaleMemoryToCAPDomain depth
      (analyzeHatCylinderScaleMemory depth state))

theorem hatCylinderPositiveCAPEmbedding_injective
    (depth : ℕ) :
    Function.Injective (hatCylinderPositiveCAPEmbedding depth) := by
  intro left right heq
  have hdomain :
      scaleMemoryToCAPDomain depth
          (analyzeHatCylinderScaleMemory depth left) =
        scaleMemoryToCAPDomain depth
          (analyzeHatCylinderScaleMemory depth right) :=
    faithfulCAPPositiveEmbedding_injective depth heq
  have hanalysis :
      analyzeHatCylinderScaleMemory depth left =
        analyzeHatCylinderScaleMemory depth right := by
    simpa using congrArg (capDomainToScaleMemory depth) hdomain
  simpa using congrArg (synthesizeHatCylinderScaleMemory depth) hanalysis

def faithfulCAPDomainScaleShift
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    FaithfulCAPDomain depth :=
  WithLp.toLp 2 fun index =>
    mellinCAPScaleShift depth.succ (state index)

def faithfulCAPCarrierScaleShift
    (depth : ℕ) (state : FaithfulCAPCarrier depth) :
    FaithfulCAPCarrier depth :=
  WithLp.toLp 2 fun index =>
    mellinCAPScaleShift depth.succ (state index)

theorem faithfulCAPPositiveEmbedding_scaleShift
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    faithfulCAPPositiveEmbeddingLinear depth
        (faithfulCAPDomainScaleShift depth state) =
      faithfulCAPCarrierScaleShift depth
        (faithfulCAPPositiveEmbeddingLinear depth state) := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [faithfulCAPDomainScaleShift,
      faithfulCAPCarrierScaleShift,
      faithfulCAPPositiveEmbeddingLinear]

def faithfulCAPDomainRefine
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    FaithfulCAPDomain depth.succ :=
  WithLp.toLp 2 fun index =>
    mellinCAPPureRefine depth.succ (state index)

def faithfulCAPCarrierRefine
    (depth : ℕ) (state : FaithfulCAPCarrier depth) :
    FaithfulCAPCarrier depth.succ :=
  WithLp.toLp 2 fun index =>
    mellinCAPPureRefine depth.succ (state index)

theorem faithfulCAPPositiveEmbedding_refine
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    faithfulCAPPositiveEmbeddingLinear depth.succ
        (faithfulCAPDomainRefine depth state) =
      faithfulCAPCarrierRefine depth
        (faithfulCAPPositiveEmbeddingLinear depth state) := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [faithfulCAPDomainRefine,
      faithfulCAPCarrierRefine,
      faithfulCAPPositiveEmbeddingLinear]

end

end NativeFaithfulHatCylinderPositiveCAP
end AnalyticEEP
end HatHull
end EEPRH
