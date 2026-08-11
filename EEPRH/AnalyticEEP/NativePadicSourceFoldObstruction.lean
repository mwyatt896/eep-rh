import EEPRH.AnalyticEEP.NativeUnifiedAnalyticEEP

/-!
# The p-adic/source Fold obstruction

The canonical quadratic `3`-adic carrier and the independent binary
source-series carrier both live on legal Hat hierarchy branches.  Their
forgetful carriers are coherent, but their Fold laws cannot be identified.

The obstruction already appears in the first visible hierarchy slot:

* the least ternary digit of `2` occupies Hat child slot `2`, which the
  source-series decoder reads as `0 : ZMod 2`;
* the least ternary digit of `2 * 2 = 4` is `1`, which the source decoder
  reads as `1 : ZMod 2`;
* binary source-series multiplication sends `0 * 0` to `0`.

Thus no global `PadicSourceFoldIntertwiner` can exist.  This is an exact
typed incompatibility theorem, not a failed numerical experiment.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

open EulerPatchSystem

noncomputable section

private def twoIntegral : NativeEuler.IntegralCarrier :=
  NativeEuler.naturalCell 2

private def twoBranch : padicHierarchySystem.Branch :=
  NativeEuler.integralBranch twoIntegral

/-- The first source-visible binary coefficient of the canonical cell `2`
is zero: Hat slot `2` reduces to `0 : ZMod 2`. -/
theorem decode_first_padic_two :
    decodePrefix 1
        ((padicBranchToSourceBranch twoBranch).patch 1) 0 = 0 := by
  simp [twoBranch, twoIntegral, NativeEuler.integralBranch,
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

/-- The first source-visible coefficient after canonical p-adic Fold of
`2` with itself is one, since the least ternary digit of `4` is `1`. -/
theorem decode_first_padic_two_fold :
    decodePrefix 1
        ((padicBranchToSourceBranch
          (hierarchyPadicArithmetic.foldBranch twoBranch twoBranch)).patch 1) 0 =
      1 := by
  have hbranch :
      hierarchyPadicArithmetic.foldBranch twoBranch twoBranch =
        NativeEuler.integralBranch
          (NativeEuler.integralFold twoIntegral twoIntegral) := by
    exact (NativeEuler.integralBranch_fold twoIntegral twoIntegral).symm
  rw [hbranch]
  simp [twoIntegral, NativeEuler.integralFold,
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

/-- The independent binary source-series Fold sees `0 * 0 = 0` in that
same first coefficient. -/
theorem decode_first_source_two_fold :
    decodePrefix 1
        ((hierarchySeriesArithmetic.foldBranch
          (padicBranchToSourceBranch twoBranch)
          (padicBranchToSourceBranch twoBranch)).patch 1) 0 =
      0 := by
  change
    hierarchySeriesArithmetic.value 1
        (hierarchySeriesArithmetic.fold 1
          ((padicBranchToSourceBranch twoBranch).patch 1)
          ((padicBranchToSourceBranch twoBranch).patch 1)) 0 =
      0
  rw [hierarchySeriesArithmetic.value_fold]
  simp [decode_first_padic_two, hierarchySeriesArithmetic, seriesMul]

/--
No identification of canonical `3`-adic Fold with the binary source-series
Fold survives the route-forgetting map.
-/
theorem no_padicSourceFoldIntertwiner :
    ¬ PadicSourceFoldIntertwiner := by
  intro hintertwiner
  have hfold :=
    hintertwiner.map_fold twoBranch twoBranch
  have hcoefficient :=
    congrArg
      (fun branch =>
        decodePrefix 1 (branch.patch 1) 0)
      hfold
  rw [decode_first_padic_two_fold] at hcoefficient
  rw [decode_first_source_two_fold] at hcoefficient
  exact one_ne_zero hcoefficient

end

end AnalyticEEP
end HatHull
end EEPRH
