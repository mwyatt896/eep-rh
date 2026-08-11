import EEPRH.AnalyticEEP.NativeCanonicalEulerPolarizedCAPCompletion
import EEPRH.AnalyticEEP.NativeEulerMellinScaleMemoryXiFactorization
import EEPRH.AnalyticEEP.NativeFullScaleEulerThetaPencil
import EEPRH.AnalyticEEP.NativeRiemannReduction

/-!
# Xi boundary audit for the completed polarized CAP current

The scalar Euler/Xi seam and the full polarized CAP boundary are now placed
in one formal interface.  The scalar seam closes at every native Xi zero.
The full-carrier term that remains is exactly the completed
translation--Mellin correlation.

This file deliberately does not identify the two terms by declaration.  It
proves that closing the remaining full-carrier boundary in both logarithmic
directions yields the native critical-line law and hence Mathlib's exact RH.
Thus the interface is sufficient, explicit, and free of a hidden RH premise.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerPolarizedCAPXiBoundary

open NativeCanonicalEulerPolarizedCAPCompletion
open NativeCanonicalEulerPolarizedCAPProjection
open NativeCenteredThetaGaugePencil
open NativeCompletedXiEEP
open NativeEulerMellinScaleMemoryXiFactorization
open NativeFullScaleEulerThetaPencil
open NativeHedenmalmThetaGaugeCandidate
open NativeRiemannReduction

noncomputable section

/-- Finite combined diagnostic: the full polarized boundary plus the squared
norm of the already authenticated scalar Euler/Xi seam. -/
def finiteCanonicalEulerPolarizedXiResidual
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (radius a sigma tau : ℝ) (alpha : ℂ)
    (analyticDepth : ℕ) : ℝ :=
  canonicalFiniteEulerPolarizedCAPBoundary
      depth role radius a alpha +
    ‖finiteCanonicalEulerXiSeam sigma tau analyticDepth‖ ^ 2

/-- At a native Xi zero, the authenticated scalar seam disappears, leaving
exactly the full-carrier polarized boundary.  Scalar seam closure therefore
does not silently discard the remaining CAP correlation. -/
theorem finiteCanonicalEulerPolarizedXiResidual_of_nativeXiZero
    (depth : ℕ) (role : NativeEEPRoleLabelledHyperseam.EEPPortRole)
    (radius a : ℝ) {sigma tau : ℝ} (alpha : ℂ)
    (analyticDepth : ℕ)
    (hzero : nativeXiEEP sigma tau = 0) :
    finiteCanonicalEulerPolarizedXiResidual
        depth role radius a sigma tau alpha analyticDepth =
      canonicalFiniteEulerPolarizedCAPBoundary
        depth role radius a alpha := by
  unfold finiteCanonicalEulerPolarizedXiResidual
  rw [finiteCanonicalEulerXiSeam_eq_zero_of_nativeXiEEP_eq_zero
    hzero analyticDepth]
  simp

/-- The exact completed closure statement required by the two-direction
polarized CAP route.  It refers only to the canonical state already produced
at a native Xi zero. -/
def EveryNativeXiZeroHasTwoSidedCompletedPolarizedCAPClosure : Prop :=
  ∀ sigma tau : ℝ, ∀ hzero : nativeXiEEP sigma tau = 0,
    let alpha := centeredSpectralParameter sigma tau
    let hcentered :=
      centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero
    completedCanonicalEulerPolarizedCAPBoundary
        0 1 alpha hcentered = 0 ∧
      completedCanonicalEulerPolarizedCAPBoundary
        0 (-1) alpha hcentered = 0

/-- Two-sided full-carrier CAP closure at every native Xi zero forces the
native critical-line law. -/
theorem nativeXiCriticalLine_of_twoSidedCompletedPolarizedCAPClosure
    (hclosure :
      EveryNativeXiZeroHasTwoSidedCompletedPolarizedCAPClosure) :
    NativeXiCriticalLineLaw := by
  intro sigma tau hzero
  let alpha := centeredSpectralParameter sigma tau
  have hcentered : centeredXiEEP alpha = 0 := by
    exact centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero
  have hclosed := hclosure sigma tau hzero
  dsimp only at hclosed
  apply (centeredSpectralParameter_im_eq_zero_iff sigma tau).mp
  exact centeredParameter_im_eq_zero_of_twoSided_completedBoundary
    0 alpha hcentered hclosed.1 hclosed.2

/-- Closed conditional endpoint into Mathlib's exact Riemann hypothesis.
No inhabitant of the two-sided closure predicate is inserted. -/
theorem riemannHypothesis_of_twoSidedCompletedPolarizedCAPClosure
    (hclosure :
      EveryNativeXiZeroHasTwoSidedCompletedPolarizedCAPClosure) :
    RiemannHypothesis :=
  riemannHypothesis_of_nativeXiCriticalLine
    (nativeXiCriticalLine_of_twoSidedCompletedPolarizedCAPClosure hclosure)

end

end NativeCanonicalEulerPolarizedCAPXiBoundary
end AnalyticEEP
end HatHull
end EEPRH
