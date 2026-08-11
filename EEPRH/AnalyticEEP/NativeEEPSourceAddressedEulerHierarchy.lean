import EEPRH.AnalyticEEP.NativeEEPSourceAddressedTwoCarrierIntertwiner

/-!
# The hierarchy-native source-addressed Euler current

Starting with the source-faithful ten-occurrence Euler seed, this file applies
only the authenticated PF Hat refinement isometries.  The result is a current
at every finite hierarchy depth, with exact successor coherence and constant
positive energy.  No zero, passivity, or critical-line condition enters the
construction.

The value-level Fold seed remains the complementary evaluation face supplied
by `SourceAddressedEulerTwoCarrierSeed`; the tower below is its positive
Hilbert/Green face.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPSourceAddressedEulerHierarchy

open NativeEEPSourceAddressedTwoCarrierIntertwiner
open NativeEulerDeterminantProfile
open NativeEulerCAPRoleSeparatedOccurrenceCandidate
open NativeEulerMellinCellwiseEmbedding

noncomputable section

/-- The canonical source-addressed Euler current at hierarchy level `depth`.
Level zero is the ten-occurrence seed; every successor is genuine PF Hat
refinement. -/
def finiteSourceAddressedEulerCurrent
    (cutoff : ℕ) (point : SpectralPoint) :
    (depth : ℕ) → MellinCAPHilbert (depth + 1)
  | 0 => hilbertEulerSeed cutoff point
  | depth + 1 =>
      mellinCAPPureRefineIsometry (depth + 1)
        (finiteSourceAddressedEulerCurrent cutoff point depth)

/-- The hierarchy current starts at the exact role-separated source seed. -/
@[simp]
theorem finiteSourceAddressedEulerCurrent_zero
    (cutoff : ℕ) (point : SpectralPoint) :
    finiteSourceAddressedEulerCurrent cutoff point 0 =
      roleSeparatedEulerSourceSeed cutoff point :=
  rfl

/-- Successor coherence is authenticated Hat PF refinement, definitionally. -/
@[simp]
theorem finiteSourceAddressedEulerCurrent_succ
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    finiteSourceAddressedEulerCurrent cutoff point (depth + 1) =
      mellinCAPPureRefineIsometry (depth + 1)
        (finiteSourceAddressedEulerCurrent cutoff point depth) :=
  rfl

/-- The positive Hilbert energy of the canonical current is independent of
hierarchy depth. -/
theorem norm_finiteSourceAddressedEulerCurrent
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    ‖finiteSourceAddressedEulerCurrent cutoff point depth‖ =
      ‖roleSeparatedEulerSourceSeed cutoff point‖ := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      rw [finiteSourceAddressedEulerCurrent_succ,
        (mellinCAPPureRefineIsometry (depth + 1)).norm_map,
        ih]

/-- Squared-energy form used by the finite Green ledger. -/
theorem norm_sq_finiteSourceAddressedEulerCurrent
    (cutoff : ℕ) (point : SpectralPoint) (depth : ℕ) :
    ‖finiteSourceAddressedEulerCurrent cutoff point depth‖ ^ 2 =
      ‖roleSeparatedEulerSourceSeed cutoff point‖ ^ 2 := by
  rw [norm_finiteSourceAddressedEulerCurrent]

/-- Exact hierarchy-native package: a value/Fold face at the source fibre and
an isometric positive current at every refinement depth. -/
structure HierarchyNativeSourceAddressedEulerCurrent
    (cutoff : ℕ) (point : SpectralPoint) where
  source : SourceAddressedEulerTwoCarrierSeed cutoff point
  positiveCurrent : ∀ depth : ℕ, MellinCAPHilbert (depth + 1)
  startsAtSource :
    positiveCurrent 0 = hilbertEulerSeed cutoff point
  refines :
    ∀ depth : ℕ,
      positiveCurrent (depth + 1) =
        mellinCAPPureRefineIsometry (depth + 1)
          (positiveCurrent depth)

/-- Canonical inhabitant for every parameter, prior to any spectral
specialization. -/
def canonicalHierarchyNativeSourceAddressedEulerCurrent
    (cutoff : ℕ) (point : SpectralPoint) :
    HierarchyNativeSourceAddressedEulerCurrent cutoff point where
  source := canonicalSourceAddressedEulerTwoCarrierSeed cutoff point
  positiveCurrent := finiteSourceAddressedEulerCurrent cutoff point
  startsAtSource := rfl
  refines := fun _ => rfl

end

end NativeEEPSourceAddressedEulerHierarchy
end AnalyticEEP
end HatHull
end EEPRH
