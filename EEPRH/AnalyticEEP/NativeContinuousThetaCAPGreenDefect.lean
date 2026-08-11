import EEPRH.AnalyticEEP.NativeDivisionFreeThetaCAPPencil

/-!
# The exact continuous theta/CAP Green defect

This file performs the first acceptance test for the proposed positive closed
continuous theta/CAP realization.  Write a state as `f = K r`, where `K` is
the positive centered theta kernel.  In the normalized coordinate `r`, the
division-free gauge and its gauged logarithmic generator have the jets

`L r = -I K^2 r'`

and

`G r = -K^2 r'' - K K' r' + ((K')^2 - K K'') r`.

The natural local positive weight on the visible gauge is `K⁻²`.  The exact
Green calculation contains a boundary derivative plus one bulk potential
term.  The calculation is algebraic and assumes no zero, spectral parameter,
passivity statement, or RH.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaCAPGreenDefect

open Complex

noncomputable section

/-- The normalized division-free gauge jet `-I K² r'`. -/
def normalizedThetaGaugeJet
    (kernel firstDerivative : ℂ) : ℂ :=
  -Complex.I * kernel ^ 2 * firstDerivative

/-- The potential appearing after writing the physical state as `K r`. -/
def normalizedThetaPotentialJet
    (kernel kernelFirst kernelSecond : ℂ) : ℂ :=
  kernelFirst ^ 2 - kernel * kernelSecond

/-- Derivative of `(K')² - K K''`. -/
def normalizedThetaPotentialDerivativeJet
    (kernel kernelFirst kernelSecond kernelThird : ℂ) : ℂ :=
  kernelFirst * kernelSecond - kernel * kernelThird

/-- The normalized gauged-generator jet. -/
def normalizedThetaGeneratorJet
    (kernel kernelFirst kernelSecond
      value firstDerivative secondDerivative : ℂ) : ℂ :=
  -(kernel ^ 2) * secondDerivative -
    kernel * kernelFirst * firstDerivative +
    normalizedThetaPotentialJet kernel kernelFirst kernelSecond * value

/-- The local `K⁻²`-weighted Green defect.  The left jets are already the
conjugated left variables, which keeps the identity purely algebraic. -/
def weightedThetaGreenDefectJet
    (kernel kernelFirst kernelSecond : ℂ)
    (left leftFirst leftSecond right rightFirst rightSecond : ℂ) : ℂ :=
  normalizedThetaGeneratorJet kernel kernelFirst kernelSecond
      left leftFirst leftSecond * (-Complex.I * rightFirst) -
    (Complex.I * leftFirst) *
      normalizedThetaGeneratorJet kernel kernelFirst kernelSecond
        right rightFirst rightSecond

/-- Derivative of the candidate boundary form
`I (K² left' right' - V left right)`. -/
def thetaGreenBoundaryDerivativeJet
    (kernel kernelFirst kernelSecond kernelThird : ℂ)
    (left leftFirst leftSecond right rightFirst rightSecond : ℂ) : ℂ :=
  Complex.I *
    (2 * kernel * kernelFirst * leftFirst * rightFirst +
      kernel ^ 2 * leftSecond * rightFirst +
      kernel ^ 2 * leftFirst * rightSecond -
      normalizedThetaPotentialDerivativeJet
        kernel kernelFirst kernelSecond kernelThird * left * right -
      normalizedThetaPotentialJet
        kernel kernelFirst kernelSecond * leftFirst * right -
      normalizedThetaPotentialJet
        kernel kernelFirst kernelSecond * left * rightFirst)

/-- Exact local Green calculation.  The final term is the only bulk defect. -/
theorem weightedThetaGreenDefectJet_eq_boundary_add_bulk
    (kernel kernelFirst kernelSecond kernelThird : ℂ)
    (left leftFirst leftSecond right rightFirst rightSecond : ℂ) :
    weightedThetaGreenDefectJet
        kernel kernelFirst kernelSecond
        left leftFirst leftSecond right rightFirst rightSecond =
      thetaGreenBoundaryDerivativeJet
          kernel kernelFirst kernelSecond kernelThird
          left leftFirst leftSecond right rightFirst rightSecond +
        Complex.I *
          normalizedThetaPotentialDerivativeJet
            kernel kernelFirst kernelSecond kernelThird * left * right := by
  simp [weightedThetaGreenDefectJet,
    thetaGreenBoundaryDerivativeJet,
    normalizedThetaGeneratorJet,
    normalizedThetaPotentialJet,
    normalizedThetaPotentialDerivativeJet]
  ring

/-- A stationary normalized potential removes the bulk defect. -/
theorem weightedThetaGreenDefectJet_eq_boundary_of_potential_stationary
    (kernel kernelFirst kernelSecond kernelThird : ℂ)
    (left leftFirst leftSecond right rightFirst rightSecond : ℂ)
    (hstationary :
      normalizedThetaPotentialDerivativeJet
        kernel kernelFirst kernelSecond kernelThird = 0) :
    weightedThetaGreenDefectJet
        kernel kernelFirst kernelSecond
        left leftFirst leftSecond right rightFirst rightSecond =
      thetaGreenBoundaryDerivativeJet
        kernel kernelFirst kernelSecond kernelThird
        left leftFirst leftSecond right rightFirst rightSecond := by
  rw [weightedThetaGreenDefectJet_eq_boundary_add_bulk,
    hstationary]
  ring

/-- Testing the constant unit jets proves that a universal pure-boundary
identity for the raw normalized pair forces the potential derivative to
vanish. -/
theorem unitJet_pureBoundary_iff_potential_stationary
    (kernel kernelFirst kernelSecond kernelThird : ℂ) :
    weightedThetaGreenDefectJet
        kernel kernelFirst kernelSecond 1 0 0 1 0 0 =
      thetaGreenBoundaryDerivativeJet
        kernel kernelFirst kernelSecond kernelThird 1 0 0 1 0 0 ↔
      normalizedThetaPotentialDerivativeJet
        kernel kernelFirst kernelSecond kernelThird = 0 := by
  rw [weightedThetaGreenDefectJet_eq_boundary_add_bulk
    kernel kernelFirst kernelSecond kernelThird]
  constructor
  · intro h
    have hmul :
        Complex.I *
            normalizedThetaPotentialDerivativeJet
              kernel kernelFirst kernelSecond kernelThird = 0 := by
      exact add_left_cancel
        (a := thetaGreenBoundaryDerivativeJet
          kernel kernelFirst kernelSecond kernelThird 1 0 0 1 0 0)
        (by simpa using h)
    exact (mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero
  · intro h
    rw [h]
    ring

/-! ## Positive four-channel CAP lift -/

/-- Bilinear form induced by the positive CAP embedding
`(a,b) ↦ (a+b,a+b,a,b)`. -/
def capPositiveBilinear
    (leftLower leftUpper rightLower rightUpper : ℂ) : ℂ :=
  3 * leftLower * rightLower +
    2 * leftLower * rightUpper +
    2 * leftUpper * rightLower +
    3 * leftUpper * rightUpper

/-- Sum one scalar jet expression through the positive CAP fibre metric. -/
def capPositiveLiftedJet
    (scalarJet : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ)
    (leftLower leftLowerFirst leftLowerSecond
      leftUpper leftUpperFirst leftUpperSecond
      rightLower rightLowerFirst rightLowerSecond
      rightUpper rightUpperFirst rightUpperSecond : ℂ) : ℂ :=
  3 * scalarJet
      leftLower leftLowerFirst leftLowerSecond
      rightLower rightLowerFirst rightLowerSecond +
    2 * scalarJet
      leftLower leftLowerFirst leftLowerSecond
      rightUpper rightUpperFirst rightUpperSecond +
    2 * scalarJet
      leftUpper leftUpperFirst leftUpperSecond
      rightLower rightLowerFirst rightLowerSecond +
    3 * scalarJet
      leftUpper leftUpperFirst leftUpperSecond
      rightUpper rightUpperFirst rightUpperSecond

/-- The positive four-channel CAP lift preserves the same bulk defect; it
multiplies it by the positive CAP pairing rather than cancelling it. -/
theorem capPositiveLiftedGreenDefect_eq_boundary_add_bulk
    (kernel kernelFirst kernelSecond kernelThird : ℂ)
    (leftLower leftLowerFirst leftLowerSecond
      leftUpper leftUpperFirst leftUpperSecond
      rightLower rightLowerFirst rightLowerSecond
      rightUpper rightUpperFirst rightUpperSecond : ℂ) :
    capPositiveLiftedJet
        (weightedThetaGreenDefectJet
          kernel kernelFirst kernelSecond)
        leftLower leftLowerFirst leftLowerSecond
        leftUpper leftUpperFirst leftUpperSecond
        rightLower rightLowerFirst rightLowerSecond
        rightUpper rightUpperFirst rightUpperSecond =
      capPositiveLiftedJet
          (thetaGreenBoundaryDerivativeJet
            kernel kernelFirst kernelSecond kernelThird)
          leftLower leftLowerFirst leftLowerSecond
          leftUpper leftUpperFirst leftUpperSecond
          rightLower rightLowerFirst rightLowerSecond
          rightUpper rightUpperFirst rightUpperSecond +
        Complex.I *
          normalizedThetaPotentialDerivativeJet
            kernel kernelFirst kernelSecond kernelThird *
          capPositiveBilinear
            leftLower leftUpper rightLower rightUpper := by
  simp only [capPositiveLiftedJet]
  rw [weightedThetaGreenDefectJet_eq_boundary_add_bulk,
    weightedThetaGreenDefectJet_eq_boundary_add_bulk,
    weightedThetaGreenDefectJet_eq_boundary_add_bulk,
    weightedThetaGreenDefectJet_eq_boundary_add_bulk]
  simp [capPositiveBilinear]
  ring

/-- A single nonzero CAP channel detects the same obstruction. -/
theorem capUnitJet_pureBoundary_iff_potential_stationary
    (kernel kernelFirst kernelSecond kernelThird : ℂ) :
    capPositiveLiftedJet
        (weightedThetaGreenDefectJet
          kernel kernelFirst kernelSecond)
        1 0 0 0 0 0 1 0 0 0 0 0 =
      capPositiveLiftedJet
        (thetaGreenBoundaryDerivativeJet
          kernel kernelFirst kernelSecond kernelThird)
        1 0 0 0 0 0 1 0 0 0 0 0 ↔
      normalizedThetaPotentialDerivativeJet
        kernel kernelFirst kernelSecond kernelThird = 0 := by
  rw [capPositiveLiftedGreenDefect_eq_boundary_add_bulk
    kernel kernelFirst kernelSecond kernelThird]
  simp only [capPositiveBilinear]
  constructor
  · intro h
    have hmul :
        Complex.I *
            normalizedThetaPotentialDerivativeJet
              kernel kernelFirst kernelSecond kernelThird * 3 = 0 := by
      exact add_left_cancel
        (a := capPositiveLiftedJet
          (thetaGreenBoundaryDerivativeJet
            kernel kernelFirst kernelSecond kernelThird)
          1 0 0 0 0 0 1 0 0 0 0 0)
        (by simpa using h)
    have hthree : (3 : ℂ) ≠ 0 := by norm_num
    have hIpotential :
        Complex.I *
            normalizedThetaPotentialDerivativeJet
              kernel kernelFirst kernelSecond kernelThird = 0 :=
      (mul_eq_zero.mp hmul).resolve_right hthree
    exact (mul_eq_zero.mp hIpotential).resolve_left Complex.I_ne_zero
  · intro h
    rw [h]
    ring

end

end NativeContinuousThetaCAPGreenDefect
end AnalyticEEP
end HatHull
end EEPRH
