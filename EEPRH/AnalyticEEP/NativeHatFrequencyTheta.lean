import EEPRH.AnalyticEEP.NativeHatFrequencyModule
import EEPRH.AnalyticEEP.NativeArithmeticThetaReciprocity
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The native Hat-frequency theta series

`NativeHatFrequencyModule` constructs the first integral frequency carrier
that is actually preserved by Hat inflation:

`HatFrequency = Z[η] ≃ Z × Z`.

This file performs the analytic completion of that algebraic construction.
For positive heat time and positive weights on the two real embeddings, the
anisotropic Hat Gaussian is summable over the full frequency module.  The
proof is an explicit comparison with the product of two ordinary integral
Gaussians; it uses the proved coercive lower bound for the Hat Minkowski
energy.

Because multiplication by `η` is an exact integral equivalence, the completed
theta series obeys an exact inflation reindexing law.  In particular, the
isotropic Hat theta equals the theta with the expanding and contracting
weights rescaled by the two conjugate inflation factors.

This is a genuine analytic Hat-scale object.  It is a rank-two quadratic
theta series, however, and this file does not identify its Mellin transform
with the classical Riemann `Xi` function.  No zeta zero, selection, or RH
premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatFrequencyTheta

open scoped BigOperators Topology
open NativeArithmeticThetaReciprocity
open NativeHatFrequencyModule

noncomputable section

/-- The positive Gaussian on the two weighted real Hat embeddings. -/
def hatFrequencyGaussian
    (time expandingWeight contractingWeight : ℝ)
    (frequency : HatFrequency) : ℝ :=
  anisotropicGaussianMode
    time expandingWeight contractingWeight frequency

/-- The completed theta series of the weighted Hat frequency module. -/
def hatFrequencyTheta
    (time expandingWeight contractingWeight : ℝ) : ℝ :=
  ∑' frequency : HatFrequency,
    hatFrequencyGaussian
      time expandingWeight contractingWeight frequency

theorem hatFrequencyGaussian_pos
    (time expandingWeight contractingWeight : ℝ)
    (frequency : HatFrequency) :
    0 <
      hatFrequencyGaussian
        time expandingWeight contractingWeight frequency := by
  unfold hatFrequencyGaussian anisotropicGaussianMode
  exact Real.exp_pos _

theorem hatFrequencyGaussian_nonneg
    (time expandingWeight contractingWeight : ℝ)
    (frequency : HatFrequency) :
    0 ≤
      hatFrequencyGaussian
        time expandingWeight contractingWeight frequency :=
  le_of_lt
    (hatFrequencyGaussian_pos
      time expandingWeight contractingWeight frequency)

/--
The smaller embedding weight times the isotropic Minkowski energy is bounded
by the weighted energy.
-/
theorem min_mul_minkowskiEnergy_le_anisotropicEnergy
    {expandingWeight contractingWeight : ℝ}
    (frequency : HatFrequency) :
    min expandingWeight contractingWeight *
        minkowskiEnergy frequency ≤
      anisotropicEnergy
        expandingWeight contractingWeight frequency := by
  have hminExpanding :
      min expandingWeight contractingWeight ≤
        expandingWeight :=
    min_le_left _ _
  have hminContracting :
      min expandingWeight contractingWeight ≤
        contractingWeight :=
    min_le_right _ _
  unfold minkowskiEnergy anisotropicEnergy
  nlinarith [
    sq_nonneg (expandingCoordinate frequency),
    sq_nonneg (contractingCoordinate frequency)]

/--
The weighted Hat Gaussian is dominated by a product of two ordinary integral
Gaussians at an explicit positive effective time.
-/
theorem hatFrequencyGaussian_le_product_arithmeticGaussian
    {time expandingWeight contractingWeight : ℝ}
    (htime : 0 < time)
    (hexpanding : 0 < expandingWeight)
    (hcontracting : 0 < contractingWeight)
    (frequency : HatFrequency) :
    hatFrequencyGaussian
        time expandingWeight contractingWeight frequency ≤
      arithmeticGaussianOnInt
          (time * min expandingWeight contractingWeight / 2)
          frequency.1 *
        arithmeticGaussianOnInt
          (time * min expandingWeight contractingWeight / 2)
          frequency.2 := by
  have hmin :
      0 < min expandingWeight contractingWeight :=
    lt_min hexpanding hcontracting
  have hweighted :
      min expandingWeight contractingWeight *
          minkowskiEnergy frequency ≤
        anisotropicEnergy
          expandingWeight contractingWeight frequency :=
    min_mul_minkowskiEnergy_le_anisotropicEnergy
      frequency
  have hcoercive :
      min expandingWeight contractingWeight *
          ((1 / 2 : ℝ) *
            ((frequency.1 : ℝ) ^ 2 +
              (frequency.2 : ℝ) ^ 2)) ≤
        anisotropicEnergy
          expandingWeight contractingWeight frequency := by
    exact
      (mul_le_mul_of_nonneg_left
        (half_euclideanEnergy_le_minkowskiEnergy frequency)
        (le_of_lt hmin)).trans hweighted
  unfold hatFrequencyGaussian anisotropicGaussianMode
    arithmeticGaussianOnInt
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have htimeNonneg : 0 ≤ time := le_of_lt htime
  nlinarith [
    mul_le_mul_of_nonneg_left hcoercive htimeNonneg]

/-- Absolute summability of the weighted native Hat Gaussian. -/
theorem summable_hatFrequencyGaussian
    {time expandingWeight contractingWeight : ℝ}
    (htime : 0 < time)
    (hexpanding : 0 < expandingWeight)
    (hcontracting : 0 < contractingWeight) :
    Summable
      (hatFrequencyGaussian
        time expandingWeight contractingWeight) := by
  have heffective :
      0 <
        time * min expandingWeight contractingWeight / 2 := by
    have hmin :
        0 < min expandingWeight contractingWeight :=
      lt_min hexpanding hcontracting
    positivity
  have hgaussian :
      Summable
        (arithmeticGaussianOnInt
          (time * min expandingWeight contractingWeight / 2)) :=
    summable_arithmeticGaussianOnInt heffective
  have hproduct :
      Summable
        (fun frequency : HatFrequency =>
          arithmeticGaussianOnInt
              (time * min expandingWeight contractingWeight / 2)
              frequency.1 *
            arithmeticGaussianOnInt
              (time * min expandingWeight contractingWeight / 2)
              frequency.2) :=
    hgaussian.mul_of_nonneg hgaussian
      (fun _ => Real.exp_nonneg _)
      (fun _ => Real.exp_nonneg _)
  exact
    Summable.of_nonneg_of_le
      (fun frequency =>
        hatFrequencyGaussian_nonneg
          time expandingWeight contractingWeight frequency)
      (fun frequency =>
        hatFrequencyGaussian_le_product_arithmeticGaussian
          htime hexpanding hcontracting frequency)
      hproduct

/--
Exact inflation reindexing of the completed Hat theta.  Inflation is a
bijection of `Z[η]`, so it rescales the two embedding weights without changing
the value of the full sum.
-/
theorem hatFrequencyTheta_inflate
    (time expandingWeight contractingWeight : ℝ) :
    hatFrequencyTheta
        time expandingWeight contractingWeight =
      hatFrequencyTheta
        time
        (expandingWeight * etaReal ^ 2)
        (contractingWeight * etaConjReal ^ 2) := by
  unfold hatFrequencyTheta
  calc
    (∑' frequency : HatFrequency,
        hatFrequencyGaussian
          time expandingWeight contractingWeight frequency) =
      ∑' frequency : HatFrequency,
        hatFrequencyGaussian
          time expandingWeight contractingWeight
          (inflateFrequency frequency) := by
      symm
      exact
        inflateFrequencyEquiv.tsum_eq
          (hatFrequencyGaussian
            time expandingWeight contractingWeight)
    _ =
      ∑' frequency : HatFrequency,
        hatFrequencyGaussian
          time
          (expandingWeight * etaReal ^ 2)
          (contractingWeight * etaConjReal ^ 2)
          frequency := by
      apply tsum_congr
      intro frequency
      exact
        anisotropicGaussianMode_inflate
          time expandingWeight contractingWeight frequency

/-- Isotropic native Hat theta. -/
def isotropicHatFrequencyTheta (time : ℝ) : ℝ :=
  hatFrequencyTheta time 1 1

/--
The isotropic Hat theta is exactly equal to its one-step anisotropic
inflation reindexing.
-/
theorem isotropicHatFrequencyTheta_inflate
    (time : ℝ) :
    isotropicHatFrequencyTheta time =
      hatFrequencyTheta
        time (etaReal ^ 2) (etaConjReal ^ 2) := by
  simpa [isotropicHatFrequencyTheta] using
    hatFrequencyTheta_inflate time 1 1

/-- The isotropic Hat theta is summable at every positive heat time. -/
theorem summable_isotropicHatFrequencyGaussian
    {time : ℝ}
    (htime : 0 < time) :
    Summable
      (hatFrequencyGaussian time 1 1) :=
  summable_hatFrequencyGaussian htime
    (by norm_num) (by norm_num)

end

end NativeHatFrequencyTheta
end AnalyticEEP
end HatHull
end EEPRH
