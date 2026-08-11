import EEPRH.AnalyticEEP.NativeEulerAPPrimeLogGenerator

/-!
# Spectral boundary of the theta-completed relative determinant

The prime `det₂` is independently proved nonzero on the strict centered
right half-plane.  Consequently multiplying the completed theta/Euler
function by that determinant does not change its zero set there.

This file records that fact in the exact form needed by any later operator
realization.  It also shows that a real-spectral-parameter law for the
counterterm would already exclude every strict-right zero.  Thus a future
self-adjoint Schur-complement construction must derive that law from its
operator domain; it cannot be supplied as an innocuous realization field.

No Xi-zero location, passivity, endpoint admission, critical-line law, or RH
premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPThetaCountertermSpectralBoundary

open NativeEulerAPRelativeDeterminantSourceBlock
open NativeEulerAPThetaRelativeDeterminantCompletion
open NativeHedenmalmThetaGaugeCandidate

noncomputable section

/-- On the Hilbert--Schmidt half-plane the theta counterterm vanishes exactly
when the completed Euler function vanishes. -/
theorem nativeThetaCAPCounterterm_eq_zero_iff
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
    nativeThetaCAPCounterterm s = 0 ↔
      EEPRH.Hat.eepXi s = 0 := by
  rw [counterterm_eq_eepXi_mul_nativePrimeDet₂]
  exact mul_eq_zero_iff_right (nativePrimeDet₂_ne_zero hs)

/-- The corresponding nonvanishing statements are also equivalent. -/
theorem nativeThetaCAPCounterterm_ne_zero_iff
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
    nativeThetaCAPCounterterm s ≠ 0 ↔
      EEPRH.Hat.eepXi s ≠ 0 := by
  exact not_congr (nativeThetaCAPCounterterm_eq_zero_iff hs)

/-- Zero-freeness of the scalar counterterm on the strict centered right
half-plane.  This is deliberately a named proposition rather than an
asserted theorem. -/
def StrictRightThetaCountertermZeroFree : Prop :=
  ∀ s : ℂ,
    (1 : ℝ) / 2 < s.re →
      nativeThetaCAPCounterterm s ≠ 0

/-- The ordinary completed Euler zero-free statement on the same domain. -/
def StrictRightEEPXiZeroFree : Prop :=
  ∀ s : ℂ,
    (1 : ℝ) / 2 < s.re →
      EEPRH.Hat.eepXi s ≠ 0

/-- The regularized prime determinant does not weaken the zero-location
obligation: counterterm zero-freeness and completed-Euler zero-freeness are
exactly the same statement on its domain. -/
theorem strictRightThetaCountertermZeroFree_iff_eepXi :
    StrictRightThetaCountertermZeroFree ↔
      StrictRightEEPXiZeroFree := by
  constructor
  · intro hcounterterm s hs hzero
    exact hcounterterm s hs
      ((nativeThetaCAPCounterterm_eq_zero_iff hs).2 hzero)
  · intro hxi s hs hzero
    exact hxi s hs
      ((nativeThetaCAPCounterterm_eq_zero_iff hs).1 hzero)

/-- Centering turns the real part displacement from `1/2` into the negative
imaginary part of the centered parameter. -/
theorem centeredAlphaOfEulerParameter_im (s : ℂ) :
    (centeredAlphaOfEulerParameter s).im =
      (1 / 2 : ℝ) - s.re := by
  unfold centeredAlphaOfEulerParameter
  simp

/-- The restricted real-spectral law that an independently constructed
self-adjoint counterterm realization would have to supply. -/
def StrictRightThetaCountertermRealSpectralLaw : Prop :=
  ∀ s : ℂ,
    (1 : ℝ) / 2 < s.re →
    nativeThetaCAPCounterterm s = 0 →
      (centeredAlphaOfEulerParameter s).im = 0

/-- A real-spectral-parameter theorem for the counterterm immediately rules
out every strict-right zero.  The contradiction is geometric centering:
strict-right parameters have strictly negative centered imaginary part. -/
theorem strictRightZeroFree_of_countertermRealSpectralLaw
    (hreal : StrictRightThetaCountertermRealSpectralLaw) :
    StrictRightThetaCountertermZeroFree := by
  intro s hs hzero
  have him := hreal s hs hzero
  rw [centeredAlphaOfEulerParameter_im] at him
  linarith

/-- Consequently such a real-spectral law supplies strict-right zero-freeness
for the completed Euler function.  This is the exact operator-level burden;
the scalar relative-determinant factorization alone does not inhabit it. -/
theorem strictRightEEPXiZeroFree_of_countertermRealSpectralLaw
    (hreal : StrictRightThetaCountertermRealSpectralLaw) :
    StrictRightEEPXiZeroFree :=
  strictRightThetaCountertermZeroFree_iff_eepXi.mp
    (strictRightZeroFree_of_countertermRealSpectralLaw hreal)

end

end NativeEulerAPThetaCountertermSpectralBoundary
end AnalyticEEP
end HatHull
end EEPRH
