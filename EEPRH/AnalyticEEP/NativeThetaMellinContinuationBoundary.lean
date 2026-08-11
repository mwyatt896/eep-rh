import EEPRH.AnalyticEEP.NativeInfinitePoissonRenormalization
import EEPRH.AnalyticEEP.NativeOuterReflectionCompletionEEP
import EEPRH.AnalyticEEP.NativeEulerLegalHierarchyState

/-!
# Exact native theta--Mellin continuation boundary

The native EEP development already supplies three substantial ingredients:

* an absolutely convergent nonperiodic Gaussian family on the marked Hat
  hierarchy;
* a positive-real heat/Mellin Gamma factor and a completed Euler cell on
  `σ > 1`; and
* exact critical reflection of that completed cell to the second outer ray
  `σ < 0`.

This file determines exactly what those ingredients do—and do not—supply
without importing a classical zeta, Gamma, Xi, or RH construction.

First, we form the scalar mass of the native Gaussian hierarchy.  It is
strictly positive, even, and exactly one-periodic in logarithmic scale.
Consequently it cannot decay at positive infinity.  The unrenormalized
native Gaussian mass therefore cannot be inserted directly as the decaying
remainder in a two-sided Mellin continuation argument.

Second, we package the weakest possible notion of a reflected extension of
the already-proved outer completed Euler cell.  Two explicit, distinct
extensions satisfy every outer-ray value and the global reflection law.
Thus outer Euler data plus reflection do not uniquely determine values in
the critical strip.  This is an exact countermodel, not an informal
"pending" marker.

Together the results isolate the genuinely missing theorem: a new
Euler-coupled *renormalized* theta observable must both decay after its
constant/reservoir channels are removed and identify its Mellin transform
with the proved Euler hierarchy state on `σ > 1`.  Neither requirement
follows from Gaussian scale covariance, native Gamma recurrence, or outer
reflection alone.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeThetaMellinContinuationBoundary

open scoped BigOperators Topology QuadraticAlgebra Classical
open Filter
open NativeInfinitePoissonRenormalization
open NativeOuterReflectionCompletion
open NativeAnalyticEuler

noncomputable section

/-! ## The scalar mass of the native nonperiodic Gaussian hierarchy -/

/--
The total scalar mass of the native Gaussian hierarchy at logarithmic
center `center`.

Absolute convergence is inherited directly from the proved summability of
the native Gaussian weights.
-/
def nativeThetaMass (center : ℝ) : ℝ :=
  ∑' scale : ℤ, infiniteGaussianWeight center scale

/-- The scalar native theta mass is summable at every logarithmic center. -/
theorem summable_nativeThetaMass (center : ℝ) :
    Summable (infiniteGaussianWeight center) :=
  summable_infiniteGaussianWeight center

/-- The scalar native theta mass is strictly positive. -/
theorem nativeThetaMass_pos (center : ℝ) :
    0 < nativeThetaMass center := by
  unfold nativeThetaMass
  exact
    (summable_infiniteGaussianWeight center).tsum_pos
      (fun scale =>
        infiniteGaussianWeight_nonneg center scale)
      0
      (infiniteGaussianWeight_pos center 0)

/-- Translating the center and scale together preserves one Gaussian term. -/
theorem infiniteGaussianWeight_center_add_one
    (center : ℝ)
    (scale : ℤ) :
    infiniteGaussianWeight (center + 1) (scale + 1) =
      infiniteGaussianWeight center scale := by
  unfold infiniteGaussianWeight
  congr 2
  push_cast
  ring

/--
The native scalar Gaussian mass is exactly periodic with period one in
logarithmic hierarchy scale.
-/
theorem nativeThetaMass_add_one (center : ℝ) :
    nativeThetaMass (center + 1) =
      nativeThetaMass center := by
  unfold nativeThetaMass
  calc
    (∑' scale : ℤ,
        infiniteGaussianWeight (center + 1) scale) =
      ∑' scale : ℤ,
        infiniteGaussianWeight
          (center + 1) (scale + 1) := by
      symm
      exact
        (Equiv.addRight (1 : ℤ)).tsum_eq
          (infiniteGaussianWeight (center + 1))
    _ =
      ∑' scale : ℤ,
        infiniteGaussianWeight center scale := by
      apply tsum_congr
      intro scale
      exact infiniteGaussianWeight_center_add_one center scale

/-- Reversing both center and scale preserves one Gaussian term. -/
theorem infiniteGaussianWeight_center_neg
    (center : ℝ)
    (scale : ℤ) :
    infiniteGaussianWeight (-center) (-scale) =
      infiniteGaussianWeight center scale := by
  unfold infiniteGaussianWeight
  congr 2
  push_cast
  ring

/-- The native scalar Gaussian mass is exactly reflection invariant. -/
theorem nativeThetaMass_neg (center : ℝ) :
    nativeThetaMass (-center) =
      nativeThetaMass center := by
  unfold nativeThetaMass
  calc
    (∑' scale : ℤ,
        infiniteGaussianWeight (-center) scale) =
      ∑' scale : ℤ,
        infiniteGaussianWeight (-center) (-scale) := by
      symm
      exact
        (Equiv.neg ℤ).tsum_eq
          (infiniteGaussianWeight (-center))
    _ =
      ∑' scale : ℤ,
        infiniteGaussianWeight center scale := by
      apply tsum_congr
      intro scale
      exact infiniteGaussianWeight_center_neg center scale

/-- Every nonnegative integral center has the same native theta mass. -/
theorem nativeThetaMass_natCast (index : ℕ) :
    nativeThetaMass (index : ℝ) =
      nativeThetaMass 0 := by
  induction index with
  | zero =>
      norm_num
  | succ index ih =>
      rw [Nat.cast_succ]
      exact (nativeThetaMass_add_one (index : ℝ)).trans ih

/--
The unrenormalized native theta mass does not decay at positive infinity.

This is a theorem-level obstruction to using the current Gaussian mass
directly as a two-sided Mellin remainder.
-/
theorem not_tendsto_nativeThetaMass_zero_atTop :
    ¬ Tendsto nativeThetaMass atTop (𝓝 0) := by
  intro hdecay
  have hnat :
      Tendsto
        (fun index : ℕ =>
          nativeThetaMass (index : ℝ))
        atTop
        (𝓝 0) := by
    exact hdecay.comp
      (tendsto_natCast_atTop_atTop :
        Tendsto (fun index : ℕ => (index : ℝ))
          atTop atTop)
  have hconstant :
      (fun index : ℕ =>
        nativeThetaMass (index : ℝ)) =
      (fun _ : ℕ => nativeThetaMass 0) := by
    funext index
    exact nativeThetaMass_natCast index
  rw [hconstant] at hnat
  have hzero :
      nativeThetaMass 0 = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => nativeThetaMass 0)
          atTop (𝓝 (nativeThetaMass 0)))
      hnat
  exact (ne_of_gt (nativeThetaMass_pos 0)) hzero

/-! ## Reflected outer extensions are not unique -/

/--
A weak reflected extension of the native completed Euler cell.

This deliberately asks only for exact agreement on the two proved outer
rays and exact critical reflection.  It does **not** call such an object
analytic.
-/
structure ReflectiveOuterExtension where
  value : ℝ → AnalyticCarrier
  agrees_outer :
    ∀ {σ : ℝ}, OuterEulerDomain σ →
      value σ = outerCompletedEulerEEP σ
  reflects :
    ∀ σ : ℝ, value (1 - σ) = value σ

/-- Zero-filled critical-strip extension of the outer completed Euler cell. -/
def zeroStripExtensionValue (σ : ℝ) : AnalyticCarrier :=
  if OuterEulerDomain σ then
    outerCompletedEulerEEP σ
  else
    0

/--
A second critical-strip filler, using the symmetric scalar bump
`σ(1-σ)`.
-/
def bumpStripExtensionValue (σ : ℝ) : AnalyticCarrier :=
  if OuterEulerDomain σ then
    outerCompletedEulerEEP σ
  else
    analyticScalar (σ * (1 - σ))

/-- Outer-domain membership is exactly preserved by critical reflection. -/
theorem outerEulerDomain_reflect_iff (σ : ℝ) :
    OuterEulerDomain (1 - σ) ↔ OuterEulerDomain σ := by
  constructor
  · intro hreflect
    simpa using outerEulerDomain_reflect hreflect
  · exact outerEulerDomain_reflect

/-- The zero-filled extension satisfies exact critical reflection. -/
theorem zeroStripExtensionValue_reflect (σ : ℝ) :
    zeroStripExtensionValue (1 - σ) =
      zeroStripExtensionValue σ := by
  by_cases hσ : OuterEulerDomain σ
  · have hreflect : OuterEulerDomain (1 - σ) :=
      outerEulerDomain_reflect hσ
    simp only [zeroStripExtensionValue, if_pos hσ,
      if_pos hreflect]
    exact outerCompletedEulerEEP_reflect hσ
  · have hreflect : ¬ OuterEulerDomain (1 - σ) := by
      simpa [outerEulerDomain_reflect_iff σ] using hσ
    simp [zeroStripExtensionValue, hσ, hreflect]

/-- The symmetric-bump extension satisfies exact critical reflection. -/
theorem bumpStripExtensionValue_reflect (σ : ℝ) :
    bumpStripExtensionValue (1 - σ) =
      bumpStripExtensionValue σ := by
  by_cases hσ : OuterEulerDomain σ
  · have hreflect : OuterEulerDomain (1 - σ) :=
      outerEulerDomain_reflect hσ
    simp only [bumpStripExtensionValue, if_pos hσ,
      if_pos hreflect]
    exact outerCompletedEulerEEP_reflect hσ
  · have hreflect : ¬ OuterEulerDomain (1 - σ) := by
      simpa [outerEulerDomain_reflect_iff σ] using hσ
    simp only [bumpStripExtensionValue, if_neg hσ,
      if_neg hreflect]
    congr 1
    ring

/-- The zero-filled reflected outer extension. -/
def zeroStripExtension : ReflectiveOuterExtension where
  value := zeroStripExtensionValue
  agrees_outer := by
    intro σ hσ
    simp [zeroStripExtensionValue, hσ]
  reflects := zeroStripExtensionValue_reflect

/-- The symmetric-bump reflected outer extension. -/
def bumpStripExtension : ReflectiveOuterExtension where
  value := bumpStripExtensionValue
  agrees_outer := by
    intro σ hσ
    simp [bumpStripExtensionValue, hσ]
  reflects := bumpStripExtensionValue_reflect

/-- The midpoint of the critical strip is not in the proved outer domain. -/
theorem half_not_outerEulerDomain :
    ¬ OuterEulerDomain (1 / 2 : ℝ) := by
  unfold OuterEulerDomain
  norm_num

/-- The two reflected outer extensions differ at the strip midpoint. -/
theorem zeroStripExtension_ne_bumpStripExtension :
    zeroStripExtension ≠ bumpStripExtension := by
  intro heq
  have hvalue :=
    congrArg
      (fun extension : ReflectiveOuterExtension =>
        extension.value (1 / 2 : ℝ))
      heq
  change
    zeroStripExtensionValue (1 / 2 : ℝ) =
      bumpStripExtensionValue (1 / 2 : ℝ) at hvalue
  rw [zeroStripExtensionValue,
    bumpStripExtensionValue,
    if_neg half_not_outerEulerDomain,
    if_neg half_not_outerEulerDomain] at hvalue
  have hre :=
    congrArg QuadraticAlgebra.re hvalue
  norm_num [analyticScalar] at hre

/--
Outer Gamma--Euler data and critical reflection have at least two distinct
global set-theoretic extensions.

Therefore uniqueness—and hence analytic continuation—requires an additional
analytic compatibility theorem, not merely the already-proved reflection
envelope.
-/
theorem reflectedOuterEuler_extension_not_unique :
    ∃ left right : ReflectiveOuterExtension,
      left ≠ right := by
  exact
    ⟨zeroStripExtension,
      bumpStripExtension,
      zeroStripExtension_ne_bumpStripExtension⟩

/-! ## Exact combined continuation boundary -/

/--
The strongest unconditional continuation audit supplied by the current
native ingredients.

* The present theta mass is nondecaying.
* The present outer reflected Euler data have nonunique strip fillers.

Any genuine continuation theorem must therefore construct an independently
renormalized Euler--theta bridge with both decay and identification on the
Euler half-plane.
-/
theorem nativeThetaMellinContinuation_boundary :
    (¬ Tendsto nativeThetaMass atTop (𝓝 0)) ∧
      (∃ left right : ReflectiveOuterExtension,
        left ≠ right) :=
  ⟨not_tendsto_nativeThetaMass_zero_atTop,
    reflectedOuterEuler_extension_not_unique⟩

end

end NativeThetaMellinContinuationBoundary
end AnalyticEEP
end HatHull
end EEPRH
