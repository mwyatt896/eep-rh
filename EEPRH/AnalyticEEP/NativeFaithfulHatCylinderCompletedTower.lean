import EEPRH.AnalyticEEP.NativeFaithfulHatCylinderGlobalPencil

/-!
# Coherent completion of the faithful Hat/CAP cylinder tower

The finite positive carriers and generators commute exactly with legal Hat
refinement.  This file packages that statement as a single coherent tower.
It is the algebraic direct-limit core: every level is retained together with
the proof that the next level is its authenticated refinement.

No Euler parameter, Xi value, zero predicate, or admission law occurs in the
definition of the completed tower or its generator.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeFaithfulHatCylinderCompletedTower

open scoped RealInnerProductSpace
open NativeFaithfulHatCylinderPositiveCAP
open NativeFaithfulHatCylinderGlobalPencil

noncomputable section

/-- A scale-memory current coherently represented at every finite Hat depth. -/
structure FaithfulCAPDomainTower where
  state : ∀ depth : ℕ, FaithfulCAPDomain depth
  coherent : ∀ depth : ℕ,
    faithfulCAPDomainRefine depth (state depth) = state depth.succ

/-- Its four-channel positive chiral realization at every finite depth. -/
structure FaithfulCAPCarrierTower where
  state : ∀ depth : ℕ, FaithfulCAPCarrier depth
  coherent : ∀ depth : ℕ,
    faithfulCAPCarrierRefine depth (state depth) = state depth.succ

namespace FaithfulCAPDomainTower

@[ext]
theorem ext
    {left right : FaithfulCAPDomainTower}
    (hstate : ∀ depth, left.state depth = right.state depth) :
    left = right := by
  cases left with
  | mk leftState leftCoherent =>
    cases right with
    | mk rightState rightCoherent =>
      simp only [mk.injEq]
      funext depth
      exact hstate depth

end FaithfulCAPDomainTower

namespace FaithfulCAPCarrierTower

@[ext]
theorem ext
    {left right : FaithfulCAPCarrierTower}
    (hstate : ∀ depth, left.state depth = right.state depth) :
    left = right := by
  cases left with
  | mk leftState leftCoherent =>
    cases right with
    | mk rightState rightCoherent =>
      simp only [mk.injEq]
      funext depth
      exact hstate depth

end FaithfulCAPCarrierTower

/-! ## Canonical completion from one finite Hat/CAP seed -/

/-- Repeated authenticated Hat refinement of one depth-zero CAP current. -/
def faithfulCAPDomainIterate
    (seed : FaithfulCAPDomain 0) :
    (depth : ℕ) → FaithfulCAPDomain depth
  | 0 => seed
  | depth + 1 =>
      faithfulCAPDomainRefine depth
        (faithfulCAPDomainIterate seed depth)

@[simp]
theorem faithfulCAPDomainIterate_zero
    (seed : FaithfulCAPDomain 0) :
    faithfulCAPDomainIterate seed 0 = seed := rfl

@[simp]
theorem faithfulCAPDomainIterate_succ
    (seed : FaithfulCAPDomain 0) (depth : ℕ) :
    faithfulCAPDomainIterate seed depth.succ =
      faithfulCAPDomainRefine depth
        (faithfulCAPDomainIterate seed depth) := rfl

/-- Every finite seed has a canonical coherent completion obtained only by
the already authenticated Hat refinement rule. -/
def faithfulCAPDomainTowerOf
    (seed : FaithfulCAPDomain 0) : FaithfulCAPDomainTower where
  state := faithfulCAPDomainIterate seed
  coherent depth := rfl

@[simp]
theorem faithfulCAPDomainTowerOf_state_zero
    (seed : FaithfulCAPDomain 0) :
    (faithfulCAPDomainTowerOf seed).state 0 = seed := rfl

/-- Positive chiral synthesis on the entire coherent tower. -/
def faithfulCAPPositiveEmbeddingTower
    (tower : FaithfulCAPDomainTower) : FaithfulCAPCarrierTower where
  state depth := faithfulCAPPositiveEmbeddingLinear depth (tower.state depth)
  coherent depth := by
    rw [← faithfulCAPPositiveEmbedding_refine]
    rw [tower.coherent]

/-- Faithfulness survives passage from every finite cylinder level to the
coherent completed tower. -/
theorem faithfulCAPPositiveEmbeddingTower_injective :
    Function.Injective faithfulCAPPositiveEmbeddingTower := by
  intro left right heq
  apply FaithfulCAPDomainTower.ext
  intro depth
  apply faithfulCAPPositiveEmbedding_injective depth
  have hlevel := congrArg (fun tower => tower.state depth) heq
  exact hlevel

/-- The refinement-compatible global generator on the coherent tower. -/
def faithfulCAPGlobalGeneratorTower
    (tower : FaithfulCAPDomainTower) : FaithfulCAPCarrierTower where
  state depth := faithfulCAPGlobalGenerator depth (tower.state depth)
  coherent depth := by
    rw [← faithfulCAPGlobalGenerator_refine]
    rw [tower.coherent]

/-- At every finite observation depth the completed tower inherits the
positive Green symmetry of the same parameter-independent generator. -/
theorem faithfulCAPGlobalGeneratorTower_symmetric_at
    (left right : FaithfulCAPDomainTower)
    (depth : ℕ) :
    inner ℝ
        ((faithfulCAPGlobalGeneratorTower left).state depth)
        ((faithfulCAPPositiveEmbeddingTower right).state depth) =
      inner ℝ
        ((faithfulCAPPositiveEmbeddingTower left).state depth)
        ((faithfulCAPGlobalGeneratorTower right).state depth) := by
  exact faithfulCAPGlobalGenerator_symmetric depth
    (left.state depth) (right.state depth)

/-- The completed positive chart and global generator are both built solely
from the same coherent Hat refinement law. -/
theorem faithfulCompletedTower_package
    (tower : FaithfulCAPDomainTower) :
    (∀ depth,
      faithfulCAPCarrierRefine depth
          ((faithfulCAPPositiveEmbeddingTower tower).state depth) =
        (faithfulCAPPositiveEmbeddingTower tower).state depth.succ) ∧
      (∀ depth,
        faithfulCAPCarrierRefine depth
            ((faithfulCAPGlobalGeneratorTower tower).state depth) =
          (faithfulCAPGlobalGeneratorTower tower).state depth.succ) := by
  exact ⟨(faithfulCAPPositiveEmbeddingTower tower).coherent,
    (faithfulCAPGlobalGeneratorTower tower).coherent⟩

end

end NativeFaithfulHatCylinderCompletedTower
end AnalyticEEP
end HatHull
end EEPRH
