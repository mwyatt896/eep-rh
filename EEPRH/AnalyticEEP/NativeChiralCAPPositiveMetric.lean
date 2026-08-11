import EEPRH.AnalyticEEP.NativeCenteredThetaCAPMetricBoundary

/-!
# Chirality converts the CAP Lorentz ledger into a positive metric

The authenticated CAP companion sector preserves the symmetric Lorentz form

`G = [[2,3],[3,2]]`.

The Hat/Spectre chirality involution exchanges the two companion channels:

`J = [[0,1],[1,0]]`.

Their product is

`P = J G = [[3,2],[2,3]]`.

This file proves three exact facts:

1. `J^2 = I`;
2. `P` is positive definite, with energy
   `(5 (x+y)^2 + (x-y)^2) / 2`;
3. the CAP companion substitution `S = [[0,-1],[1,3]]` is self-adjoint for
   `P`, i.e. `S^T P = P S`.

Thus the existing signed CAP conservation law is not the end of the metric
route.  Chirality supplies a canonical fundamental symmetry which converts
the local two-channel CAP sector into a genuine positive Hilbert geometry.
The remaining global theorem is to lift this local metric through the full
theta-gauge domain and prove compatibility with its boundary section.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeChiralCAPPositiveMetric

open scoped BigOperators Matrix
open NativeCenteredThetaCAPMetricBoundary

noncomputable section

/-- Chirality exchanges the two CAP companion channels. -/
def capChiralityInvolution : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

/-- Real companion substitution on the authenticated CAP frequency sector. -/
def capCompanionSubstitutionReal : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 3]

/-- Positive chirality-twisted CAP metric. -/
def chiralCAPPositiveMetric : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3, 2; 2, 3]

/-- Chirality is an involution. -/
@[simp]
theorem capChiralityInvolution_sq :
    capChiralityInvolution * capChiralityInvolution = 1 := by
  funext row column
  fin_cases row <;> fin_cases column <;>
    norm_num [capChiralityInvolution, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- The positive metric is exactly chirality times the Lorentz form. -/
theorem chirality_mul_lorentz_eq_positiveMetric :
    capChiralityInvolution * capLorentzFormReal =
      chiralCAPPositiveMetric := by
  funext row column
  fin_cases row <;> fin_cases column <;>
    norm_num [capChiralityInvolution, capLorentzFormReal,
      chiralCAPPositiveMetric, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Energy in the chirality-twisted positive CAP metric. -/
def chiralCAPPositiveEnergy (state : Fin 2 → ℝ) : ℝ :=
  dotProduct state
    (chiralCAPPositiveMetric.mulVec state)

/-- Exact sum-of-squares normal form of the positive CAP energy. -/
theorem chiralCAPPositiveEnergy_eq_sum_squares
    (state : Fin 2 → ℝ) :
    chiralCAPPositiveEnergy state =
      (5 * (state 0 + state 1) ^ 2 +
        (state 0 - state 1) ^ 2) / 2 := by
  simp [chiralCAPPositiveEnergy, chiralCAPPositiveMetric,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- The chirality-twisted energy is nonnegative. -/
theorem chiralCAPPositiveEnergy_nonnegative
    (state : Fin 2 → ℝ) :
    0 ≤ chiralCAPPositiveEnergy state := by
  rw [chiralCAPPositiveEnergy_eq_sum_squares]
  positivity

/-- The chirality-twisted metric is positive definite. -/
theorem chiralCAPPositiveEnergy_pos
    {state : Fin 2 → ℝ}
    (hstate : state ≠ 0) :
    0 < chiralCAPPositiveEnergy state := by
  rw [chiralCAPPositiveEnergy_eq_sum_squares]
  by_contra hnot
  have hle :
      (5 * (state 0 + state 1) ^ 2 +
        (state 0 - state 1) ^ 2) / 2 ≤ 0 :=
    le_of_not_gt hnot
  have hplusSq : 0 ≤ (state 0 + state 1) ^ 2 :=
    sq_nonneg _
  have hminusSq : 0 ≤ (state 0 - state 1) ^ 2 :=
    sq_nonneg _
  have hplus : state 0 + state 1 = 0 := by
    nlinarith
  have hminus : state 0 - state 1 = 0 := by
    nlinarith
  apply hstate
  funext index
  fin_cases index <;> simp <;> linarith

/-- The positive CAP metric is symmetric. -/
theorem chiralCAPPositiveMetric_symmetric :
    chiralCAPPositiveMetric.transpose =
      chiralCAPPositiveMetric := by
  funext row column
  fin_cases row <;> fin_cases column <;>
    rfl

/--
The occurrence-derived CAP companion substitution is self-adjoint for the
chirality-twisted positive metric.
-/
theorem capCompanionSubstitution_selfAdjoint_positiveMetric :
    capCompanionSubstitutionReal.transpose *
        chiralCAPPositiveMetric =
      chiralCAPPositiveMetric *
        capCompanionSubstitutionReal := by
  funext row column
  fin_cases row <;> fin_cases column <;>
    norm_num [capCompanionSubstitutionReal,
      chiralCAPPositiveMetric, Matrix.mul_apply,
      Fin.sum_univ_two]

/-! ## Explicit rank-four Euclidean realization -/

/--
An integral embedding of the two CAP companion coordinates into four
Euclidean channels.  For `(x,y)` it returns `(x+y,x+y,x,y)`.

Its Gram matrix is exactly `P`.  The four channels give a concrete positive
carrier without introducing square roots or a coordinate-dependent Cholesky
factor.
-/
def capPositiveEmbedding
    (state : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![
    state 0 + state 1,
    state 0 + state 1,
    state 0,
    state 1
  ]

/-- The rank-four Euclidean energy is exactly the chiral CAP energy. -/
theorem dotProduct_capPositiveEmbedding
    (left right : Fin 2 → ℝ) :
    dotProduct (capPositiveEmbedding left)
        (capPositiveEmbedding right) =
      dotProduct left
        (chiralCAPPositiveMetric.mulVec right) := by
  simp [capPositiveEmbedding, chiralCAPPositiveMetric,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Fin.sum_univ_four]
  ring

/-- In particular, the embedded Euclidean squared norm is the CAP energy. -/
theorem normSq_capPositiveEmbedding
    (state : Fin 2 → ℝ) :
    dotProduct (capPositiveEmbedding state)
        (capPositiveEmbedding state) =
      chiralCAPPositiveEnergy state := by
  rw [dotProduct_capPositiveEmbedding]
  rfl

/-- The rank-four positive embedding loses no CAP coordinate. -/
theorem capPositiveEmbedding_injective :
    Function.Injective capPositiveEmbedding := by
  intro left right heq
  funext index
  fin_cases index
  · have hcoordinate := congrFun heq 2
    simpa [capPositiveEmbedding] using hcoordinate
  · have hcoordinate := congrFun heq 3
    simpa [capPositiveEmbedding] using hcoordinate

/--
The CAP companion substitution is symmetric after the explicit rank-four
positive embedding.  This is the local Hilbert-space realization required by
the centered theta/CAP program.
-/
theorem embeddedCAPSubstitution_symmetric
    (left right : Fin 2 → ℝ) :
    dotProduct
        (capPositiveEmbedding
          (capCompanionSubstitutionReal.mulVec left))
        (capPositiveEmbedding right) =
      dotProduct
        (capPositiveEmbedding left)
        (capPositiveEmbedding
          (capCompanionSubstitutionReal.mulVec right)) := by
  simp [capPositiveEmbedding, capCompanionSubstitutionReal,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Fin.sum_univ_four]
  ring

/-! ## Complex Hilbert extension used by the centered pencil -/

/-- Complex scalar extension of the CAP companion substitution. -/
def capCompanionSubstitutionComplex :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1; 1, 3]

/-- Complex scalar extension of the rank-four positive embedding. -/
def capPositiveEmbeddingComplex
    (state : Fin 2 → ℂ) : Fin 4 → ℂ :=
  ![
    state 0 + state 1,
    state 0 + state 1,
    state 0,
    state 1
  ]

/-- The complex rank-four embedding is injective. -/
theorem capPositiveEmbeddingComplex_injective :
    Function.Injective capPositiveEmbeddingComplex := by
  intro left right heq
  funext index
  fin_cases index
  · have hcoordinate := congrFun heq 2
    simpa [capPositiveEmbeddingComplex] using hcoordinate
  · have hcoordinate := congrFun heq 3
    simpa [capPositiveEmbeddingComplex] using hcoordinate

/-- Two-coordinate complex CAP domain. -/
abbrev CAPCompanionHilbert :=
  EuclideanSpace ℂ (Fin 2)

/-- Four-channel positive complex CAP carrier. -/
abbrev CAPPositiveHilbert :=
  EuclideanSpace ℂ (Fin 4)

/-- The chiral CAP embedding as a complex-linear Hilbert-space map. -/
def capPositiveEmbeddingLinear :
    CAPCompanionHilbert →ₗ[ℂ] CAPPositiveHilbert where
  toFun := fun state =>
    WithLp.toLp 2
      (capPositiveEmbeddingComplex
        (WithLp.ofLp state))
  map_add' := by
    intro left right
    apply PiLp.ext
    intro index
    fin_cases index <;>
      simp [capPositiveEmbeddingComplex] <;>
      module
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro index
    fin_cases index <;>
      simp [capPositiveEmbeddingComplex, mul_add]

/-- CAP companion substitution as a complex-linear Hilbert-space map. -/
def capCompanionSubstitutionLinear :
    CAPCompanionHilbert →ₗ[ℂ] CAPCompanionHilbert where
  toFun := fun state =>
    WithLp.toLp 2
      (capCompanionSubstitutionComplex.mulVec
        (WithLp.ofLp state))
  map_add' := by
    intro left right
    apply PiLp.ext
    intro index
    fin_cases index <;>
      simp [capCompanionSubstitutionComplex,
        Matrix.mulVec]
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro index
    fin_cases index <;>
      simp [capCompanionSubstitutionComplex,
        Matrix.mulVec,
        mul_add]

/-- Companion substitution followed by the positive chiral embedding. -/
def capPositiveGaugedGeneratorLinear :
    CAPCompanionHilbert →ₗ[ℂ] CAPPositiveHilbert :=
  capPositiveEmbeddingLinear.comp
    capCompanionSubstitutionLinear

/--
The complexified CAP substitution is symmetric in the standard positive
rank-four Hilbert inner product after applying the chiral embedding.
-/
theorem embeddedCAPSubstitutionComplex_symmetric
    (left right : CAPCompanionHilbert) :
    inner ℂ
        (capPositiveGaugedGeneratorLinear left)
        (capPositiveEmbeddingLinear right) =
      inner ℂ
        (capPositiveEmbeddingLinear left)
        (capPositiveGaugedGeneratorLinear right) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp [capPositiveGaugedGeneratorLinear,
    capPositiveEmbeddingLinear,
    capCompanionSubstitutionLinear,
    capPositiveEmbeddingComplex,
    capCompanionSubstitutionComplex,
    Fin.sum_univ_four, RCLike.inner_apply,
    map_add, map_neg]
  simp only [Matrix.vecHead, Matrix.vecTail]
  have hleftSucc :
      (WithLp.ofLp left ∘ Fin.succ) 0 =
        WithLp.ofLp left 1 := rfl
  have hrightSucc :
      (WithLp.ofLp right ∘ Fin.succ) 0 =
        WithLp.ofLp right 1 := rfl
  rw [hleftSucc, hrightSucc]
  have hstarThree :
      starRingEnd ℂ (3 : ℂ) = 3 := by
    apply Complex.ext <;> norm_num
  rw [hstarThree]
  ring_nf

/-- The local chiral CAP generalized operator pair is positive and symmetric. -/
theorem chiralCAPPositivePencil_symmetric :
    NativeCenteredThetaGaugePencil.IsSymmetricCenteredPencil
      capPositiveEmbeddingLinear
      capPositiveGaugedGeneratorLinear := by
  intro left right
  exact embeddedCAPSubstitutionComplex_symmetric left right

end

end NativeChiralCAPPositiveMetric
end AnalyticEEP
end HatHull
end EEPRH
