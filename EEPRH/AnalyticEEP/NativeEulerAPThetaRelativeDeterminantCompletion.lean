import EEPRH.AnalyticEEP.NativeEulerAPRelativeDeterminantSourceBlock
import EEPRH.AnalyticEEP.NativeCenteredThetaXiNormalization

/-!
# Theta-completed relative determinant

The primitive prime transfer has a canonical `det₂` on the strict centered
right half-plane, but its removed linear trace diverges.  Independently, the
authenticated centered-theta channel has a globally convergent bilateral
Mellin transform.  Its equality with the completed Euler function was proved
from Gaussian Poisson reciprocity, differentiation under the integral, the
ordinary Euler-half-plane calculation, and analytic uniqueness; it uses no
zero-location or passivity hypothesis.

This file couples those two already proved channels.  The theta/CAP
counterterm is the primitive theta transform multiplied by the nonvanishing
prime `det₂`.  Dividing by the same oriented determinant therefore recovers
the theta transform, hence `eepXi`, throughout the domain where the prime
Hilbert--Schmidt determinant is defined.

This is a global scalar relative-determinant factorization.  It does not call
that scalar identity a self-adjoint spectral realization: an operator-level
proof must still construct the same counterterm as the Schur complement of a
fixed positive/source-aware CAP colligation.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPThetaRelativeDeterminantCompletion

open NativeCenteredThetaXiNormalization
open NativeEulerAPRelativeDeterminantSourceBlock
open NativeHedenmalmThetaGaugeCandidate

noncomputable section

/-- Convert an ordinary Euler parameter into the centered theta coordinate.
This is only a change of parameter; no spectral assertion occurs here. -/
def centeredAlphaOfEulerParameter (s : ℂ) : ℂ :=
  -Complex.I * (s - (1 / 2 : ℂ))

/-- Centering followed by uncentering is exactly the identity. -/
theorem centeredS_centeredAlphaOfEulerParameter (s : ℂ) :
    centeredS (centeredAlphaOfEulerParameter s) = s := by
  unfold centeredS centeredAlphaOfEulerParameter
  have hcancel :
      Complex.I * (-Complex.I * (s - (1 / 2 : ℂ))) =
        s - (1 / 2 : ℂ) := by
    calc
      Complex.I * (-Complex.I * (s - (1 / 2 : ℂ))) =
          -(Complex.I * Complex.I) * (s - (1 / 2 : ℂ)) := by ring
      _ = s - (1 / 2 : ℂ) := by
        rw [Complex.I_mul_I]
        ring
  rw [hcancel]
  ring

/-- The independently constructed global centered-theta readout, expressed
in the ordinary Euler parameter. -/
def uncenteredNativeThetaReadout (s : ℂ) : ℂ :=
  normalizedCenteredThetaMellinTransform
    (centeredAlphaOfEulerParameter s)

/-- The theta readout is globally the completed Euler function. -/
theorem uncenteredNativeThetaReadout_eq_eepXi (s : ℂ) :
    uncenteredNativeThetaReadout s = EEPRH.Hat.eepXi s := by
  unfold uncenteredNativeThetaReadout
  rw [normalizedCenteredThetaMellinTransform_eq_centeredXiEEP_apply]
  unfold centeredXiEEP
  change EEPRH.Hat.eepXi
      (centeredS (centeredAlphaOfEulerParameter s)) =
    EEPRH.Hat.eepXi s
  rw [centeredS_centeredAlphaOfEulerParameter]

/-- Cross-role counterterm coupling the independent theta channel to the
oriented prime `det₂`.  Unlike the divergent linear prime trace, this object
is defined through the globally convergent theta current. -/
def nativeThetaCAPCounterterm (s : ℂ) : ℂ :=
  uncenteredNativeThetaReadout s * nativePrimeDet₂ s

/-- The global theta-completed relative determinant response. -/
def nativeThetaCAPRelativeResponse (s : ℂ) : ℂ :=
  nativeThetaCAPCounterterm s * (nativePrimeDet₂ s)⁻¹

/-- The relative response cancels the nonvanishing regularized prime block
throughout the strict centered right half-plane. -/
theorem nativeThetaCAPRelativeResponse_eq_theta
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
    nativeThetaCAPRelativeResponse s =
      uncenteredNativeThetaReadout s := by
  unfold nativeThetaCAPRelativeResponse nativeThetaCAPCounterterm
  rw [mul_assoc, mul_inv_cancel₀ (nativePrimeDet₂_ne_zero hs), mul_one]

/-- Consequently the completed relative determinant is exactly `eepXi` on
the full domain of the prime Hilbert--Schmidt determinant.  No Xi-zero or
critical-line premise is used. -/
theorem nativeThetaCAPRelativeResponse_eq_eepXi
    {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
    nativeThetaCAPRelativeResponse s = EEPRH.Hat.eepXi s := by
  rw [nativeThetaCAPRelativeResponse_eq_theta hs,
    uncenteredNativeThetaReadout_eq_eepXi]

/-- The counterterm is uniquely determined by the independently constructed
theta readout and the oriented regularized prime determinant. -/
theorem counterterm_eq_eepXi_mul_nativePrimeDet₂ (s : ℂ) :
    nativeThetaCAPCounterterm s =
      EEPRH.Hat.eepXi s * nativePrimeDet₂ s := by
  rw [nativeThetaCAPCounterterm,
    uncenteredNativeThetaReadout_eq_eepXi]

end

end NativeEulerAPThetaRelativeDeterminantCompletion
end AnalyticEEP
end HatHull
end EEPRH
