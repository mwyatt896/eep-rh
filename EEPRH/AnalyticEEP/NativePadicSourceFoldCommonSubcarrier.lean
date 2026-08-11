import EEPRH.AnalyticEEP.NativePadicSourceFoldObstruction

/-!
# The exact common Fold boundary

The canonical ternary `3`-adic Hat carrier and the independent binary
source-series carrier do not agree globally.  This file sharpens that result
in two directions.

First, it completely classifies the first visible scalar slot.  Reducing a
ternary digit to a binary source coefficient preserves multiplication for
all pairs except `2 * 2`.  Consequently `{0,1}` is an exact nontrivial
Fold-closed common subcarrier at that slot.

Second, it proves a representation-independent restricted-domain theorem:
no branch domain containing the canonical cell `2` can support the proposed
route-forgetting Fold law.  Adding a closure hypothesis cannot repair the
problem; the contradiction is already forced by applying the law to `2`
with itself.

The positive theorem is intentionally finite-slot.  It does not claim an
all-depth radix conversion from `Z₃` to `F₂[[t]]`; the negative theorem proves
that no such global multiplicative conversion can include `2`.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open EulerPatchSystem

noncomputable section

namespace PadicSourceCommon

/-- Native multiplication of one canonical ternary hierarchy digit. -/
def firstTritFold (left right : Trit) : Trit :=
  ⟨left.1 * right.1 % 3, Nat.mod_lt _ (by decide)⟩

/-- Forget one canonical ternary hierarchy digit to a binary source bit. -/
def firstSlotRoute (value : Trit) : Fin 2 :=
  ⟨value.1 % 2, Nat.mod_lt _ (by decide)⟩

/-- Native multiplication of one binary source bit. -/
def firstBitFold (left right : Fin 2) : Fin 2 :=
  ⟨left.1 * right.1 % 2, Nat.mod_lt _ (by decide)⟩

/--
The complete first-slot multiplication table: route forgetting fails exactly
on the pair `(2,2)`.
-/
theorem firstSlotRoute_mul_iff
    (left right : Trit) :
    firstSlotRoute (firstTritFold left right) =
        firstBitFold (firstSlotRoute left) (firstSlotRoute right) ↔
      ¬ (left.1 = 2 ∧ right.1 = 2) := by
  fin_cases left <;> fin_cases right <;> decide

/-- The Boolean ternary residues form the exact carry-free scalar subset. -/
def BooleanResidue (value : Trit) : Prop :=
  value.1 < 2

theorem booleanResidue_zero :
    BooleanResidue (0 : Trit) := by
  simp [BooleanResidue]

theorem booleanResidue_one :
    BooleanResidue (1 : Trit) := by
  simp [BooleanResidue]

/-- The carry-free scalar subset is closed under canonical ternary Fold. -/
theorem booleanResidue_mul_closed
    {left right : Trit}
    (hleft : BooleanResidue left)
    (hright : BooleanResidue right) :
    BooleanResidue (firstTritFold left right) := by
  unfold BooleanResidue at hleft hright ⊢
  fin_cases left <;> fin_cases right <;>
    simp [firstTritFold] at hleft hright ⊢

/-- Route forgetting is multiplicative on the Boolean scalar subcarrier. -/
theorem firstSlotRoute_mul_boolean
    {left right : Trit}
    (hleft : BooleanResidue left)
    (_hright : BooleanResidue right) :
    firstSlotRoute (firstTritFold left right) =
      firstBitFold (firstSlotRoute left) (firstSlotRoute right) := by
  rw [firstSlotRoute_mul_iff]
  unfold BooleanResidue at hleft
  omega

/-- `2` is excluded from the carry-free common scalar carrier. -/
theorem two_not_booleanResidue :
    ¬ BooleanResidue (2 : Trit) := by
  simp [BooleanResidue]

/--
A restricted branch domain on which route forgetting is claimed to commute
with the two independently defined Fold laws.

Closure is recorded explicitly because it is what a reusable subcarrier
requires, although the obstruction below needs only the local law at `2`.
-/
structure RestrictedFoldDomain where
  carrier : Set padicHierarchySystem.Branch
  fold_mem :
    ∀ {left right},
      left ∈ carrier →
      right ∈ carrier →
      hierarchyPadicArithmetic.foldBranch left right ∈ carrier
  map_fold :
    ∀ {left right},
      left ∈ carrier →
      right ∈ carrier →
      padicBranchToSourceBranch
          (hierarchyPadicArithmetic.foldBranch left right) =
        hierarchySeriesArithmetic.foldBranch
          (padicBranchToSourceBranch left)
          (padicBranchToSourceBranch right)

/-- The canonical hierarchy branch carrying the integral scalar `2`. -/
def twoCanonicalBranch : padicHierarchySystem.Branch :=
  NativeEuler.integralBranch (NativeEuler.naturalCell 2)

private theorem decode_first_two :
    decodePrefix 1
        ((padicBranchToSourceBranch twoCanonicalBranch).patch 1) 0 = 0 := by
  simp [twoCanonicalBranch, NativeEuler.integralBranch,
    NativeEuler.integralState, NativeEuler.naturalCell,
    NativeEuler.integralScalar, padicBranchToSourceBranch,
    padicPatchToSourcePatch, forgetPadicHierarchyPatch,
    padicStateToHierarchyBranch, encodePrecision, encodePrecisionPath,
    padicHierarchyDepth,
    decodePrefix, stepCoefficient, scalarDigit, scalarDigits,
    precisionCoordinate, hatTritStep,
    EulerPatchSystem.legalProject,
    hierarchySystem, restrictPrefix, map_ofNat]
  rw [finProdFinEquiv_symm_apply]
  decide

private theorem decode_first_two_padic_fold :
    decodePrefix 1
        ((padicBranchToSourceBranch
          (hierarchyPadicArithmetic.foldBranch
            twoCanonicalBranch twoCanonicalBranch)).patch 1) 0 =
      1 := by
  have hbranch :
      hierarchyPadicArithmetic.foldBranch
          twoCanonicalBranch twoCanonicalBranch =
        NativeEuler.integralBranch
          (NativeEuler.integralFold
            (NativeEuler.naturalCell 2)
            (NativeEuler.naturalCell 2)) := by
    exact
      (NativeEuler.integralBranch_fold
        (NativeEuler.naturalCell 2)
        (NativeEuler.naturalCell 2)).symm
  rw [hbranch]
  simp [NativeEuler.integralFold,
    NativeEuler.integralBranch, NativeEuler.integralState,
    NativeEuler.naturalCell, NativeEuler.integralScalar,
    padicBranchToSourceBranch, padicPatchToSourcePatch,
    forgetPadicHierarchyPatch, padicStateToHierarchyBranch,
    encodePrecision, encodePrecisionPath, padicHierarchyDepth, decodePrefix,
    stepCoefficient, scalarDigit, scalarDigits,
    precisionCoordinate, hatTritStep,
    EulerPatchSystem.legalProject,
    hierarchySystem, restrictPrefix, map_ofNat]
  rw [finProdFinEquiv_symm_apply]
  decide

private theorem decode_first_two_source_fold :
    decodePrefix 1
        ((hierarchySeriesArithmetic.foldBranch
          (padicBranchToSourceBranch twoCanonicalBranch)
          (padicBranchToSourceBranch twoCanonicalBranch)).patch 1) 0 =
      0 := by
  change
    hierarchySeriesArithmetic.value 1
        (hierarchySeriesArithmetic.fold 1
          ((padicBranchToSourceBranch twoCanonicalBranch).patch 1)
          ((padicBranchToSourceBranch twoCanonicalBranch).patch 1)) 0 =
      0
  rw [hierarchySeriesArithmetic.value_fold]
  simp [decode_first_two, hierarchySeriesArithmetic, seriesMul]

/--
Every reusable restricted intertwining domain excludes the canonical cell
`2`.  Thus no natural domain containing `2` and closed under canonical Fold
can make route forgetting multiplicative.
-/
theorem RestrictedFoldDomain.two_not_mem
    (domain : RestrictedFoldDomain) :
    twoCanonicalBranch ∉ domain.carrier := by
  intro htwo
  have hfold := domain.map_fold htwo htwo
  have hcoefficient :=
    congrArg
      (fun branch =>
        decodePrefix 1 (branch.patch 1) 0)
      hfold
  change
    decodePrefix 1
        ((padicBranchToSourceBranch
          (hierarchyPadicArithmetic.foldBranch
            twoCanonicalBranch twoCanonicalBranch)).patch 1) 0 =
      decodePrefix 1
        ((hierarchySeriesArithmetic.foldBranch
          (padicBranchToSourceBranch twoCanonicalBranch)
          (padicBranchToSourceBranch twoCanonicalBranch)).patch 1) 0
    at hcoefficient
  rw [decode_first_two_padic_fold,
    decode_first_two_source_fold] at hcoefficient
  exact one_ne_zero hcoefficient

/--
Equivalently, there is no restricted Fold domain containing `2`.
-/
theorem no_restrictedFoldDomain_containing_two :
    ¬ ∃ domain : RestrictedFoldDomain,
        twoCanonicalBranch ∈ domain.carrier := by
  rintro ⟨domain, htwo⟩
  exact domain.two_not_mem htwo

end PadicSourceCommon

end

end AnalyticEEP
end HatHull
end EEPRH
