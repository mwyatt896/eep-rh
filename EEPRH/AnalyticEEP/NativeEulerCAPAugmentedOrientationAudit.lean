import EEPRH.AnalyticEEP.NativeEulerCAPAugmentedColligationBoundary
import EEPRH.AnalyticEEP.NativeEulerCAPBoundaryGreenIdentity

/-!
# Orientation audit for the augmented Euler--CAP boundary reservoir

The exterior-facing multiplicative boundary port has equal Dirichlet and
Neumann traces, hence nonnegative signed Green flux.  Such a port cannot
balance a nonzero strict-right weighted Mellin channel: its input-minus-visible
energy is already negative, while both detail energy and exterior flux are
nonnegative.

Therefore an all-plane augmented colligation must use the source-facing
orientation (or an equivalent signed source block).  Reversing orientation
removes this sign obstruction, but does not by itself prove the required
magnitude identity.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPAugmentedOrientationAudit

open scoped RealInnerProductSpace
open NativeCriticalStripDependency
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPBoundaryGreenIdentity
open NativeSpectralHatCoupling
open NativeXiMellinSelectionBoundary

noncomputable section

/-- A nonnegative-flux port cannot balance strict-right amplification. -/
theorem no_augmentedBalance_of_strictRight_of_nonnegativeFlux
    (point : SpectralPoint)
    (hpoint : (1 / 2 : ℝ) < point.1)
    (state detail : SpectralHatHilbert)
    (hstate : state ≠ 0)
    (port : SignedBoundaryPort SpectralHatHilbert)
    (hflux : 0 ≤ signedGreenFlux port) :
    ¬ HasAugmentedLosslessBalance
        state
        (spectralForwardHierarchyTransfer point state)
        detail
        port := by
  intro hbalance
  have hgreen :=
    (hasAugmentedLosslessBalance_iff_signedGreen
      state (spectralForwardHierarchyTransfer point state)
      detail port).mp hbalance
  have hnegative :
      weightedMellinEnergyDefect point state < 0 :=
    weightedMellinEnergyDefect_neg_of_strictRight
      point hpoint hstate
  have hdetail : 0 ≤ ‖detail‖ ^ 2 := sq_nonneg _
  unfold weightedMellinEnergyDefect at hnegative
  nlinarith

/--
In particular, the exterior-facing multiplicative Euler port cannot be the
all-plane reservoir on a strict-right nonzero mode.
-/
theorem no_exteriorMultiplicativeBalance_of_strictRight
    (cutoff : ℕ) (s : ℂ)
    (point : SpectralPoint)
    (hpoint : (1 / 2 : ℝ) < point.1)
    (state detail : SpectralHatHilbert)
    (hstate : state ≠ 0) :
    ¬ HasAugmentedLosslessBalance
        state
        (spectralForwardHierarchyTransfer point state)
        detail
        (tangentOuterBoundaryPort
          (multiplicativeEulerBoundaryTangent cutoff s)) := by
  exact no_augmentedBalance_of_strictRight_of_nonnegativeFlux
    point hpoint state detail hstate _
      (signedGreenFlux_multiplicative_nonnegative cutoff s)

/-- Reversal removes the sign obstruction, without asserting conservation. -/
theorem sourceFacingMultiplicativeFlux_has_required_sign
    (cutoff : ℕ) (s : ℂ) :
    signedGreenFlux
        (tangentSourceBoundaryPort
          (multiplicativeEulerBoundaryTangent cutoff s)) ≤ 0 :=
  signedGreenFlux_multiplicative_source_nonpositive cutoff s

end

end NativeEulerCAPAugmentedOrientationAudit
end AnalyticEEP
end HatHull
end EEPRH
