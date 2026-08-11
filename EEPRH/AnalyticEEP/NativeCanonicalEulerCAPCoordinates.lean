import EEPRH.AnalyticEEP.NativeEulerCAPTileFirst
import EEPRH.AnalyticEEP.NativeSpectralEulerHalfPlane
import EEPRH.AnalyticEEP.PFMeasure

/-!
# Lightweight closed-CAP coordinates for the canonical Euler carrier

This file contains only the finite coordinate chart needed to place the
canonical two-channel Euler source into the authenticated closed CAP cycles.
It deliberately does not import the older intrinsic-current, Xi-energy, or
global analytic-completion stacks.

The chart is faithful at the root.  Subsequent files generate every finite
layer by iterating the authenticated CAP substitution on these coordinates.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCAPCoordinates

open scoped QuadraticAlgebra
open NativeEulerCAPTileFirst
open NativeSpectralEulerHalfPlane

noncomputable section

/-- Embed a phase amplitude as the scalar part of a CAP coefficient. -/
def phaseCAPCoefficient
    (value : PhaseScalar) : AP.XiCoeff PhaseScalar :=
  algebraMap PhaseScalar (AP.XiCoeff PhaseScalar) value

@[simp]
theorem phaseCAPCoefficient_re (value : PhaseScalar) :
    (phaseCAPCoefficient value).re = value :=
  rfl

@[simp]
theorem phaseCAPCoefficient_im (value : PhaseScalar) :
    (phaseCAPCoefficient value).im = 0 :=
  rfl

/-- Embed a real Hat scale in the native phase field. -/
def phaseRealScale (value : ℝ) : PhaseScalar :=
  realToPhaseHom value

/-- The contracting conjugate of the Hat inflation unit. -/
def etaConjReal : ℝ :=
  (3 - Real.sqrt 5) / 2

theorem etaReal_ne_etaConjReal :
    etaReal ≠ etaConjReal := by
  rw [etaReal, etaConjReal]
  have hsqrtPos : 0 < Real.sqrt 5 :=
    Real.sqrt_pos.2 (by norm_num)
  nlinarith

theorem etaReal_mul_etaConjReal :
    etaReal * etaConjReal = 1 := by
  have hsqrt : (Real.sqrt 5) ^ 2 = 5 := by
    norm_num
  rw [etaReal, etaConjReal]
  nlinarith

/-- Convert reciprocal expanding/contracting amplitudes to closed CAP
companion coordinates. -/
def reciprocalToClosedCAPCoordinates
    (reciprocal : Fin 2 → PhaseScalar) :
    Fin 2 → AP.XiCoeff PhaseScalar :=
  let companionSecond : PhaseScalar :=
    phaseRealScale (etaReal - etaConjReal)⁻¹ *
      (reciprocal 0 - reciprocal 1)
  let companionFirst : PhaseScalar :=
    reciprocal 0 - phaseRealScale etaReal * companionSecond
  let secondCAP := phaseCAPCoefficient companionSecond
  ![
    secondCAP,
    phaseCAPCoefficient companionFirst + AP.xi * secondCAP
  ]

/-- Decode the two reciprocal amplitudes from closed CAP coordinates. -/
def closedCAPCoordinatesToReciprocal
    (closed : Fin 2 → AP.XiCoeff PhaseScalar) :
    Fin 2 → PhaseScalar :=
  let companionSecond := (closed 0).re
  let companionFirst := (-AP.xi * closed 0 + closed 1).re
  ![
    companionFirst + phaseRealScale etaReal * companionSecond,
    companionFirst + phaseRealScale etaConjReal * companionSecond
  ]

/-- The finite closed-CAP chart faithfully realizes both source channels. -/
theorem closedCAPCoordinatesToReciprocal_roundtrip
    (reciprocal : Fin 2 → PhaseScalar) :
    closedCAPCoordinatesToReciprocal
        (reciprocalToClosedCAPCoordinates reciprocal) =
      reciprocal := by
  have hgap : etaReal - etaConjReal ≠ 0 :=
    sub_ne_zero.mpr etaReal_ne_etaConjReal
  have hscale :
      phaseRealScale (etaReal - etaConjReal) *
          phaseRealScale (etaReal - etaConjReal)⁻¹ = 1 := by
    rw [phaseRealScale, phaseRealScale, ← map_mul]
    simp [hgap]
  have hdelta :
      phaseRealScale etaReal - phaseRealScale etaConjReal =
        phaseRealScale (etaReal - etaConjReal) := by
    rw [phaseRealScale, phaseRealScale, phaseRealScale, map_sub]
  funext channel
  fin_cases channel
  · simp [closedCAPCoordinatesToReciprocal,
      reciprocalToClosedCAPCoordinates, phaseCAPCoefficient]
  · simp [closedCAPCoordinatesToReciprocal,
      reciprocalToClosedCAPCoordinates, phaseCAPCoefficient]
    calc
      reciprocal 0 -
            phaseRealScale etaReal *
              (phaseRealScale (etaReal - etaConjReal)⁻¹ *
                (reciprocal 0 - reciprocal 1)) +
          phaseRealScale etaConjReal *
              (phaseRealScale (etaReal - etaConjReal)⁻¹ *
                (reciprocal 0 - reciprocal 1)) =
          reciprocal 0 -
            (phaseRealScale etaReal - phaseRealScale etaConjReal) *
              (phaseRealScale (etaReal - etaConjReal)⁻¹ *
                (reciprocal 0 - reciprocal 1)) := by ring
      _ = reciprocal 0 -
            phaseRealScale (etaReal - etaConjReal) *
              (phaseRealScale (etaReal - etaConjReal)⁻¹ *
                (reciprocal 0 - reciprocal 1)) := by rw [hdelta]
      _ = reciprocal 1 := by
        rw [← mul_assoc, hscale, one_mul]
        ring

end

end NativeCanonicalEulerCAPCoordinates
end AnalyticEEP
end HatHull
end EEPRH
