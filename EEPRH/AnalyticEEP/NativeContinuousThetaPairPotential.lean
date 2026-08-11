import EEPRH.AnalyticEEP.NativeContinuousThetaCAPGreenDefect

/-!
# The primitive pair-cell decomposition of the continuous theta potential

This file derives the normalized theta potential and its derivative from a
finite family of primitive kernel atoms.  It is the finite, non-circular core
of the CAP reservoir construction.

For atom jets `k_mu, k'_mu, k''_mu, k'''_mu`, define the ordered-pair cell

`P_{mu,nu} = k'_mu k'_nu - k_mu k''_nu`.

Summing over ordered pairs gives

`(sum k')^2 - (sum k)(sum k'')`,

and differentiating one pair gives

`P'_{mu,nu} = k''_mu k'_nu - k_mu k'''_nu`.

The mixed terms cancel locally before any spectral parameter, zero,
passivity law, or Riemann-hypothesis statement is introduced.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaPairPotential

open scoped BigOperators
open NativeContinuousThetaCAPGreenDefect

noncomputable section

/-- One ordered primitive-pair contribution to `(K')² - K K''`. -/
def thetaPairPotentialJet
    (left leftFirst rightFirst rightSecond : ℂ) : ℂ :=
  leftFirst * rightFirst - left * rightSecond

/-- The derivative of one ordered primitive-pair potential. -/
def thetaPairPotentialDerivativeJet
    (left leftFirst leftSecond
      rightFirst rightSecond rightThird : ℂ) : ℂ :=
  leftSecond * rightFirst - left * rightThird

/-- The product-rule terms in the derivative of one pair cancel exactly. -/
theorem thetaPairPotential_derivative_algebra
    (left leftFirst leftSecond
      rightFirst rightSecond rightThird : ℂ) :
    leftSecond * rightFirst + leftFirst * rightSecond -
        (leftFirst * rightSecond + left * rightThird) =
      thetaPairPotentialDerivativeJet
        left leftFirst leftSecond rightFirst rightSecond rightThird := by
  simp [thetaPairPotentialDerivativeJet]
  ring

/-- Sum all ordered primitive-pair potential cells in a finite cutoff. -/
def finiteThetaPairPotential
    {ι : Type*} [Fintype ι]
    (kernel kernelFirst kernelSecond : ι → ℂ) : ℂ :=
  ∑ μ : ι, ∑ ν : ι,
    thetaPairPotentialJet
      (kernel μ) (kernelFirst μ) (kernelFirst ν) (kernelSecond ν)

/-- Sum the derivatives of all ordered primitive-pair potential cells. -/
def finiteThetaPairPotentialDerivative
    {ι : Type*} [Fintype ι]
    (kernel kernelFirst kernelSecond kernelThird : ι → ℂ) : ℂ :=
  ∑ μ : ι, ∑ ν : ι,
    thetaPairPotentialDerivativeJet
      (kernel μ) (kernelFirst μ) (kernelSecond μ)
      (kernelFirst ν) (kernelSecond ν) (kernelThird ν)

/-- A finite double sum of separated factors is the product of the two
finite sums. -/
theorem sum_sum_mul
    {ι : Type*} [Fintype ι]
    (left right : ι → ℂ) :
    (∑ μ : ι, ∑ ν : ι, left μ * right ν) =
      (∑ μ : ι, left μ) * (∑ ν : ι, right ν) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Finset.mul_sum]

/-- The ordered-pair cutoff is exactly the normalized theta potential of the
summed primitive jets. -/
theorem finiteThetaPairPotential_eq_normalizedThetaPotentialJet
    {ι : Type*} [Fintype ι]
    (kernel kernelFirst kernelSecond : ι → ℂ) :
    finiteThetaPairPotential kernel kernelFirst kernelSecond =
      normalizedThetaPotentialJet
        (∑ μ : ι, kernel μ)
        (∑ μ : ι, kernelFirst μ)
        (∑ μ : ι, kernelSecond μ) := by
  simp only [finiteThetaPairPotential, thetaPairPotentialJet,
    normalizedThetaPotentialJet, Finset.sum_sub_distrib]
  rw [sum_sum_mul, sum_sum_mul]
  ring

/-- The summed pair derivatives are exactly the derivative jet of the
normalized theta potential. -/
theorem finiteThetaPairPotentialDerivative_eq_normalizedThetaPotentialDerivativeJet
    {ι : Type*} [Fintype ι]
    (kernel kernelFirst kernelSecond kernelThird : ι → ℂ) :
    finiteThetaPairPotentialDerivative
        kernel kernelFirst kernelSecond kernelThird =
      normalizedThetaPotentialDerivativeJet
        (∑ μ : ι, kernel μ)
        (∑ μ : ι, kernelFirst μ)
        (∑ μ : ι, kernelSecond μ)
        (∑ μ : ι, kernelThird μ) := by
  simp only [finiteThetaPairPotentialDerivative,
    thetaPairPotentialDerivativeJet,
    normalizedThetaPotentialDerivativeJet,
    Finset.sum_sub_distrib]
  rw [sum_sum_mul, sum_sum_mul]
  ring

/-- The bulk Green defect is therefore the sum of primitive pair-cell
derivative coefficients. -/
theorem weightedThetaGreenDefectJet_eq_boundary_add_pairCells
    {ι : Type*} [Fintype ι]
    (kernel kernelFirst kernelSecond kernelThird : ι → ℂ)
    (left leftFirst leftSecond right rightFirst rightSecond : ℂ) :
    weightedThetaGreenDefectJet
        (∑ μ : ι, kernel μ)
        (∑ μ : ι, kernelFirst μ)
        (∑ μ : ι, kernelSecond μ)
        left leftFirst leftSecond right rightFirst rightSecond =
      thetaGreenBoundaryDerivativeJet
          (∑ μ : ι, kernel μ)
          (∑ μ : ι, kernelFirst μ)
          (∑ μ : ι, kernelSecond μ)
          (∑ μ : ι, kernelThird μ)
          left leftFirst leftSecond right rightFirst rightSecond +
        Complex.I *
          finiteThetaPairPotentialDerivative
            kernel kernelFirst kernelSecond kernelThird * left * right := by
  rw [weightedThetaGreenDefectJet_eq_boundary_add_bulk]
  rw [finiteThetaPairPotentialDerivative_eq_normalizedThetaPotentialDerivativeJet]

end

end NativeContinuousThetaPairPotential
end AnalyticEEP
end HatHull
end EEPRH
