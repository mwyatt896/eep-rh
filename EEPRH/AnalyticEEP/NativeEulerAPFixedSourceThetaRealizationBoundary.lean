import EEPRH.AnalyticEEP.NativeEulerAPInfiniteFixedSourceWeylResponse
import EEPRH.AnalyticEEP.NativeEulerAPThetaCountertermSpectralBoundary
import EEPRH.EEPXiCompletion

/-!
# Exact fixed-source theta realization boundary

The fixed, parameter-independent, self-adjoint source colligation and its
infinite Weyl response are now constructed.  This file states the remaining
identification with the independently constructed theta/CAP counterterm with
the correct quantifier order:

`∃ fixed source, ∃ real anchor, ∀ Euler parameters, ...`.

Thus neither the source nor the operator may depend on the proposed zero.
The file then proves that such an identification would force the Weyl
spectral parameter to be real at every counterterm zero, exclude all
strict-right Xi zeros, and—using the already proved Xi reflection—imply
Mathlib's exact `RiemannHypothesis`.

No inhabitant of the realization predicate is asserted here.  Constructing
one from primitive Hat/CAP theta incidence is exactly the remaining
operator-identification theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPFixedSourceThetaRealizationBoundary

open NativeEulerAPInfinitePrimeLogOperator
open NativeEulerAPInfiniteFixedSourceWeylResponse
open NativeEulerAPThetaRelativeDeterminantCompletion
open NativeEulerAPThetaCountertermSpectralBoundary

noncomputable section

/-- One fixed self-adjoint source colligation realizes the native theta
counterterm on the full strict centered right half-plane.  The source and
anchor are quantified before the Euler parameter, ruling out a
parameter-dependent encoding. -/
def FixedSourceThetaCountertermRealization : Prop :=
  ∃ source : InfinitePrimeLogHilbert,
  ∃ anchor : ℝ,
  ∀ s : ℂ,
    (1 : ℝ) / 2 < s.re →
      infiniteFixedSourceWeylDenominator
          source anchor (centeredAlphaOfEulerParameter s) =
        nativeThetaCAPCounterterm s

/-- A genuine fixed-source realization makes the theta counterterm nonzero
throughout the strict centered right half-plane. -/
theorem strictRightThetaCountertermZeroFree_of_fixedSourceRealization
    (hrealization : FixedSourceThetaCountertermRealization) :
    StrictRightThetaCountertermZeroFree := by
  rcases hrealization with ⟨source, anchor, hresponse⟩
  intro s hs hzero
  have him : (centeredAlphaOfEulerParameter s).im ≠ 0 := by
    rw [centeredAlphaOfEulerParameter_im]
    linarith
  have hweyl :=
    infiniteFixedSourceWeylDenominator_ne_zero_of_im_ne_zero
      source anchor (centeredAlphaOfEulerParameter s) him
  apply hweyl
  rw [hresponse s hs, hzero]

/-- Hence the same realization excludes strict-right zeros of the completed
Euler function. -/
theorem strictRightEEPXiZeroFree_of_fixedSourceRealization
    (hrealization : FixedSourceThetaCountertermRealization) :
    StrictRightEEPXiZeroFree :=
  strictRightThetaCountertermZeroFree_iff_eepXi.mp
    (strictRightThetaCountertermZeroFree_of_fixedSourceRealization
      hrealization)

/-- Strict-right zero-freeness plus the already proved completed-Euler
reflection places every zero on the critical line. -/
theorem eepXi_critical_of_strictRightZeroFree
    (hzeroFree : StrictRightEEPXiZeroFree) :
    ∀ s : ℂ,
      EEPRH.Hat.eepXi s = 0 →
        s.re = (1 / 2 : ℝ) := by
  intro s hzero
  by_contra hne
  rcases lt_or_gt_of_ne hne with hleft | hright
  · have hreflectRight :
        (1 : ℝ) / 2 < (1 - s).re := by
      simp
      linarith
    have hreflectZero : EEPRH.Hat.eepXi (1 - s) = 0 := by
      rw [EEPRH.Hat.eepXi_one_sub]
      exact hzero
    exact hzeroFree (1 - s) hreflectRight hreflectZero
  · exact hzeroFree s hright hzero

/-- Closed conditional theorem: constructing the fixed theta/CAP source
realization from primitive incidence is sufficient for Mathlib's exact RH
statement.  The sole premise is deliberately the named realization object. -/
theorem riemannHypothesis_of_fixedSourceThetaCountertermRealization
    (hrealization : FixedSourceThetaCountertermRealization) :
    RiemannHypothesis := by
  apply EEPRH.Hat.riemannHypothesis_of_eepXi_critical
  exact eepXi_critical_of_strictRightZeroFree
    (strictRightEEPXiZeroFree_of_fixedSourceRealization hrealization)

end

end NativeEulerAPFixedSourceThetaRealizationBoundary
end AnalyticEEP
end HatHull
end EEPRH
