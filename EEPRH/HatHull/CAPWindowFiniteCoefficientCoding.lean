import EEPRH.HatHull.CAPWindowFiniteCoding
import EEPRH.HatHull.CAPWindowContactScaffold

/-!
# Integral coefficient coding for finite CAP window words

`CAPWindowFiniteCoding` packages a typed finite hierarchy word directly in
the internal Euclidean plane.  Every digit in that word is, however, the
star projection of an exact element of the rank-four CAP module.

This file retains that integral representative.  It proves that the
recursive coefficient

`d₀ + η d₁ + ... + ηⁿ⁻¹ dₙ₋₁`

projects exactly to the existing finite window code.  Specific finite words
can consequently be simplified in the discrete coefficient ring before any
real-coordinate calculation is attempted.
-/

namespace EEPRH
namespace HatHull
namespace CAPWindowFiniteCoefficientCoding

open CAPCutAndProjectDensity
open CAPInternalHierarchyPhase
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPWindowFiniteCoding
open CAPReturnFourierModule
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-- Exact rank-four coefficient represented by a typed finite CAP word. -/
def windowWordCoefficient :
    {depth : ℕ} →
      {initial terminal : CAPWindowClass} →
      CAPWindowFiniteWord depth initial terminal →
      CAPCoeff
  | _, _, _, .nil _ => 0
  | _, _, _, .cons edge _ _ tail =>
      edgeCoefficientTranslation edge +
        capInflate (windowWordCoefficient tail)

/--
The internal projection of the integral coefficient is definitionally the
existing finite-word star code.
-/
theorem capInternalProjection_windowWordCoefficient
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word : CAPWindowFiniteWord depth initial terminal) :
    capInternalProjection (windowWordCoefficient word) =
      windowWordCode word := by
  induction word with
  | nil component =>
      simp [windowWordCoefficient, windowWordCode]
  | cons edge target_eq source_eq tail inductionHypothesis =>
      simp only [windowWordCoefficient, windowWordCode, map_add,
        capInternalProjection_edgeCoefficientTranslation,
        capInternalProjection_inflate, inductionHypothesis]

/-- Closed affine form with the integral word coefficient exposed. -/
theorem windowWordAffine_eq_integralCode
    {depth : ℕ}
    {initial terminal : CAPWindowClass}
    (word : CAPWindowFiniteWord depth initial terminal)
    (point : CAPProjectionPlane) :
    windowWordAffine word point =
      capInternalProjection (windowWordCoefficient word) +
        ((etaConjReal : ℝ) ^ depth) • point := by
  rw [capInternalProjection_windowWordCoefficient]
  exact windowWordAffine_eq_code word point

end
end CAPWindowFiniteCoefficientCoding
end HatHull
end EEPRH
