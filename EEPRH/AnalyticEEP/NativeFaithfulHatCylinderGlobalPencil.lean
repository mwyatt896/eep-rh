import EEPRH.AnalyticEEP.NativeFaithfulHatCylinderPositiveCAP

/-!
# The faithful finite Hat/CAP global pencil

This file combines the authenticated CAP companion connection with the
native symmetric two-sided Hat scale adjacency on the occurrence-faithful
positive carrier.  All maps are defined before any Euler parameter or Xi
zero.  The generator is symmetric and commutes with legal refinement.

The operator constructed here is the exact finite/discrete global pencil.
Its scale part is bounded; the separate continuous logarithmic generator is
handled by the continuous theta completion.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeFaithfulHatCylinderGlobalPencil

open scoped RealInnerProductSpace
open NativeSpectralHatCoupling
open NativeEulerMellinCellwiseEmbedding
open NativeFaithfulHatCylinderScaleFlow
open NativeFaithfulHatCylinderPositiveCAP

noncomputable section

/-- Symmetric scale adjacency on both native spectral Hat channels. -/
def coupledHatScaleAdjacencyAction
    (state : SpectralHatHilbert) : SpectralHatHilbert :=
  spectralHatMk
    (nativeScaleAdjacency (spectralHatRe state))
    (nativeScaleAdjacency (spectralHatIm state))

def coupledHatScaleAdjacencyLinear :
    SpectralHatHilbert →ₗ[ℝ] SpectralHatHilbert where
  toFun := coupledHatScaleAdjacencyAction
  map_add' left right := by
    apply spectralHat_ext
    · exact nativeScaleAdjacency.map_add
        (spectralHatRe left) (spectralHatRe right)
    · exact nativeScaleAdjacency.map_add
        (spectralHatIm left) (spectralHatIm right)
  map_smul' scalar state := by
    apply spectralHat_ext
    · exact nativeScaleAdjacency.map_smul
        scalar (spectralHatRe state)
    · exact nativeScaleAdjacency.map_smul
        scalar (spectralHatIm state)

theorem coupledHatScaleAdjacency_symmetric
    (left right : SpectralHatHilbert) :
    inner ℝ (coupledHatScaleAdjacencyAction left) right =
      inner ℝ left (coupledHatScaleAdjacencyAction right) := by
  rw [PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  exact congrArg₂ (· + ·)
    (nativeScaleAdjacency_isSymmetric
      (spectralHatRe left) (spectralHatRe right))
    (nativeScaleAdjacency_isSymmetric
      (spectralHatIm left) (spectralHatIm right))

/-- Apply the symmetric Hat adjacency at every authenticated cylinder. -/
def mellinCAPScaleAdjacencyLinear
    (depth : ℕ) :
    MellinCAPHilbert depth →ₗ[ℝ] MellinCAPHilbert depth where
  toFun state := WithLp.toLp 2 fun patch =>
    coupledHatScaleAdjacencyAction (state patch)
  map_add' left right := by
    apply PiLp.ext
    intro patch
    exact coupledHatScaleAdjacencyLinear.map_add
      (left patch) (right patch)
  map_smul' scalar state := by
    apply PiLp.ext
    intro patch
    exact coupledHatScaleAdjacencyLinear.map_smul
      scalar (state patch)

@[simp]
theorem mellinCAPScaleAdjacencyLinear_apply
    (depth : ℕ) (state : MellinCAPHilbert depth)
    (patch : hierarchySystem.LegalPatch depth.succ) :
    mellinCAPScaleAdjacencyLinear depth state patch =
      coupledHatScaleAdjacencyAction (state patch) := rfl

theorem mellinCAPScaleAdjacency_symmetric
    (depth : ℕ) (left right : MellinCAPHilbert depth) :
    inner ℝ (mellinCAPScaleAdjacencyLinear depth left) right =
      inner ℝ left (mellinCAPScaleAdjacencyLinear depth right) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro patch _
  exact coupledHatScaleAdjacency_symmetric (left patch) (right patch)

/-- Diagonal scale adjacency on the two faithful CAP-domain ports. -/
def faithfulCAPDomainDiagonalAdjacency
    (depth : ℕ) :
    FaithfulCAPDomain depth →ₗ[ℝ] FaithfulCAPDomain depth where
  toFun state := WithLp.toLp 2 ![
    mellinCAPScaleAdjacencyLinear depth.succ (state 0),
    mellinCAPScaleAdjacencyLinear depth.succ (state 1)
  ]
  map_add' left right := by
    apply PiLp.ext
    intro index
    fin_cases index <;> simp
  map_smul' scalar state := by
    apply PiLp.ext
    intro index
    fin_cases index <;> simp

def faithfulCAPPositiveScaleGenerator
    (depth : ℕ) :
    FaithfulCAPDomain depth →ₗ[ℝ] FaithfulCAPCarrier depth :=
  (faithfulCAPPositiveEmbeddingLinear depth).comp
    (faithfulCAPDomainDiagonalAdjacency depth)

/-- Parameter-independent faithful global generator. -/
def faithfulCAPGlobalGenerator
    (depth : ℕ) :
    FaithfulCAPDomain depth →ₗ[ℝ] FaithfulCAPCarrier depth :=
  faithfulCAPPositiveScaleGenerator depth +
    faithfulCAPGaugedGenerator depth

/-- The positive chiral chart induces an explicit positive bilinear metric
on its two-port domain. -/
theorem inner_faithfulCAPPositiveEmbedding
    (depth : ℕ) (left right : FaithfulCAPDomain depth) :
    inner ℝ
        (faithfulCAPPositiveEmbeddingLinear depth left)
        (faithfulCAPPositiveEmbeddingLinear depth right) =
      3 * inner ℝ (left 0) (right 0) +
        2 * inner ℝ (left 0) (right 1) +
        2 * inner ℝ (left 1) (right 0) +
        3 * inner ℝ (left 1) (right 1) := by
  simp only [faithfulCAPPositiveEmbeddingLinear]
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  change
    inner ℝ (left 0 + left 1) (right 0 + right 1) +
          inner ℝ (left 0 + left 1) (right 0 + right 1) +
        inner ℝ (left 0) (right 0) +
      inner ℝ (left 1) (right 1) =
    3 * inner ℝ (left 0) (right 0) +
      2 * inner ℝ (left 0) (right 1) +
      2 * inner ℝ (left 1) (right 0) +
      3 * inner ℝ (left 1) (right 1)
  simp only [inner_add_left, inner_add_right]
  ring

theorem faithfulCAPPositiveScaleGenerator_symmetric
    (depth : ℕ) (left right : FaithfulCAPDomain depth) :
    inner ℝ
        (faithfulCAPPositiveScaleGenerator depth left)
        (faithfulCAPPositiveEmbeddingLinear depth right) =
      inner ℝ
        (faithfulCAPPositiveEmbeddingLinear depth left)
        (faithfulCAPPositiveScaleGenerator depth right) := by
  rw [show faithfulCAPPositiveScaleGenerator depth left =
      faithfulCAPPositiveEmbeddingLinear depth
        (faithfulCAPDomainDiagonalAdjacency depth left) from rfl,
    show faithfulCAPPositiveScaleGenerator depth right =
      faithfulCAPPositiveEmbeddingLinear depth
        (faithfulCAPDomainDiagonalAdjacency depth right) from rfl,
    inner_faithfulCAPPositiveEmbedding,
    inner_faithfulCAPPositiveEmbedding]
  have h00 := mellinCAPScaleAdjacency_symmetric depth.succ
    (left 0) (right 0)
  have h01 := mellinCAPScaleAdjacency_symmetric depth.succ
    (left 0) (right 1)
  have h10 := mellinCAPScaleAdjacency_symmetric depth.succ
    (left 1) (right 0)
  have h11 := mellinCAPScaleAdjacency_symmetric depth.succ
    (left 1) (right 1)
  change
    3 * inner ℝ (mellinCAPScaleAdjacencyLinear depth.succ (left 0)) (right 0) +
        2 * inner ℝ (mellinCAPScaleAdjacencyLinear depth.succ (left 0)) (right 1) +
        2 * inner ℝ (mellinCAPScaleAdjacencyLinear depth.succ (left 1)) (right 0) +
        3 * inner ℝ (mellinCAPScaleAdjacencyLinear depth.succ (left 1)) (right 1) =
      3 * inner ℝ (left 0) (mellinCAPScaleAdjacencyLinear depth.succ (right 0)) +
        2 * inner ℝ (left 0) (mellinCAPScaleAdjacencyLinear depth.succ (right 1)) +
        2 * inner ℝ (left 1) (mellinCAPScaleAdjacencyLinear depth.succ (right 0)) +
        3 * inner ℝ (left 1) (mellinCAPScaleAdjacencyLinear depth.succ (right 1))
  rw [h00, h01, h10, h11]

theorem faithfulCAPGlobalGenerator_symmetric
    (depth : ℕ) (left right : FaithfulCAPDomain depth) :
    inner ℝ (faithfulCAPGlobalGenerator depth left)
        (faithfulCAPPositiveEmbeddingLinear depth right) =
      inner ℝ (faithfulCAPPositiveEmbeddingLinear depth left)
        (faithfulCAPGlobalGenerator depth right) := by
  simp only [faithfulCAPGlobalGenerator, LinearMap.add_apply,
    inner_add_left, inner_add_right]
  exact congrArg₂ (· + ·)
    (faithfulCAPPositiveScaleGenerator_symmetric depth left right)
    (faithfulCAPSubstitution_symmetric depth left right)

/-- Scale adjacency and legal PF refinement act on independent coordinates
and therefore commute exactly. -/
theorem mellinCAPScaleAdjacency_refine
    (depth : ℕ) (state : MellinCAPHilbert depth) :
    mellinCAPScaleAdjacencyLinear depth.succ
        (mellinCAPPureRefine depth state) =
      mellinCAPPureRefine depth
        (mellinCAPScaleAdjacencyLinear depth state) := by
  apply PiLp.ext
  intro next
  simp only [mellinCAPPureRefine_apply,
    mellinCAPScaleAdjacencyLinear_apply]
  apply spectralHat_ext <;>
    simp [coupledHatScaleAdjacencyAction]

theorem faithfulCAPDomainDiagonalAdjacency_refine
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    faithfulCAPDomainDiagonalAdjacency depth.succ
        (faithfulCAPDomainRefine depth state) =
      faithfulCAPDomainRefine depth
        (faithfulCAPDomainDiagonalAdjacency depth state) := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [faithfulCAPDomainDiagonalAdjacency,
      faithfulCAPDomainRefine,
      mellinCAPScaleAdjacency_refine]

theorem faithfulCAPCompanionSubstitution_refine
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    faithfulCAPCompanionSubstitution depth.succ
        (faithfulCAPDomainRefine depth state) =
      faithfulCAPDomainRefine depth
        (faithfulCAPCompanionSubstitution depth state) := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [faithfulCAPCompanionSubstitution,
      faithfulCAPDomainRefine]

/-- The full faithful global generator is natural under Hat refinement. -/
theorem faithfulCAPGlobalGenerator_refine
    (depth : ℕ) (state : FaithfulCAPDomain depth) :
    faithfulCAPGlobalGenerator depth.succ
        (faithfulCAPDomainRefine depth state) =
      faithfulCAPCarrierRefine depth
        (faithfulCAPGlobalGenerator depth state) := by
  unfold faithfulCAPGlobalGenerator
    faithfulCAPPositiveScaleGenerator
    faithfulCAPGaugedGenerator
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  rw [faithfulCAPDomainDiagonalAdjacency_refine,
    faithfulCAPCompanionSubstitution_refine]
  rw [faithfulCAPPositiveEmbedding_refine,
    faithfulCAPPositiveEmbedding_refine]
  apply PiLp.ext
  intro index
  simp [faithfulCAPCarrierRefine]

end

end NativeFaithfulHatCylinderGlobalPencil
end AnalyticEEP
end HatHull
end EEPRH
