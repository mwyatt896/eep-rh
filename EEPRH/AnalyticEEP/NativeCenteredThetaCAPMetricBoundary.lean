import EEPRH.AnalyticEEP.NativeHedenmalmThetaGaugeCandidate
import EEPRH.HatHull.CAPAPFaceSubstitution

/-!
# Metric boundary for the centered theta/CAP pencil

The authenticated CAP occurrence substitution already preserves two exact
forms: an alternating flux form and a symmetric companion form.  The latter
is the natural candidate for a lossless centered operator pencil, but it is a
Lorentz form, not a Hilbert inner product.

This file makes the signature obstruction explicit over `ℝ`.  The two native
CAP directions `(1,1)` and `(1,-1)` have opposite signed energies.  Therefore
the published CAP conservation law supplies a Krein-space metric, but cannot
be inserted as the positive metric field of `CenteredThetaCAPPencil`.

This is not a numerical test.  It is an exact two-vector certificate derived
from the same matrix `[2 3; 3 2]` whose determinant `-5` is proved in the CAP
source module.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCenteredThetaCAPMetricBoundary

open scoped BigOperators Matrix

noncomputable section

/-- Real scalar extension of the authenticated CAP Lorentz matrix. -/
def capLorentzFormReal : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 : ℝ), 3; 3, 2]

/-- Quadratic energy associated with the CAP Lorentz form. -/
def capLorentzEnergy (state : Fin 2 → ℝ) : ℝ :=
  dotProduct state
    (capLorentzFormReal.mulVec state)

/-- Positive CAP light-cone direction. -/
def positiveCAPDirection : Fin 2 → ℝ :=
  ![1, 1]

/-- Negative CAP light-cone direction. -/
def negativeCAPDirection : Fin 2 → ℝ :=
  ![1, -1]

/-- The diagonal CAP direction has strictly positive signed energy. -/
@[simp]
theorem capLorentzEnergy_positiveDirection :
    capLorentzEnergy positiveCAPDirection = 10 := by
  norm_num [capLorentzEnergy, positiveCAPDirection,
    capLorentzFormReal, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two]

/-- The anti-diagonal CAP direction has strictly negative signed energy. -/
@[simp]
theorem capLorentzEnergy_negativeDirection :
    capLorentzEnergy negativeCAPDirection = -2 := by
  norm_num [capLorentzEnergy, negativeCAPDirection,
    capLorentzFormReal, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two]

/-- The native lossless CAP form is not positive semidefinite. -/
theorem capLorentzForm_not_positiveSemidefinite :
    ¬ ∀ state : Fin 2 → ℝ,
      0 ≤ capLorentzEnergy state := by
  intro hpositive
  have := hpositive negativeCAPDirection
  norm_num at this

/-- Nor can the native signed energy be the square of a Hilbert norm. -/
theorem no_norm_realizes_capLorentzEnergy :
    ¬ ∃ normCandidate : (Fin 2 → ℝ) → ℝ,
      (∀ state, 0 ≤ normCandidate state) ∧
      (∀ state,
        normCandidate state ^ 2 =
          capLorentzEnergy state) := by
  rintro ⟨normCandidate, hnonnegative, hsquare⟩
  have hsquareNegative := hsquare negativeCAPDirection
  rw [capLorentzEnergy_negativeDirection] at hsquareNegative
  have hnonnegativeSquare :
      0 ≤ normCandidate negativeCAPDirection ^ 2 :=
    sq_nonneg _
  linarith

end

end NativeCenteredThetaCAPMetricBoundary
end AnalyticEEP
end HatHull
end EEPRH
