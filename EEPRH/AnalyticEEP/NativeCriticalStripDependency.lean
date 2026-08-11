import EEPRH.AnalyticEEP.NativeEulerDeterminantProfile
import EEPRH.AnalyticEEP.NativeOneChannelReflectionBoundary
import EEPRH.AnalyticEEP.NativeInfinitePoissonRenormalization

/-!
# Exact native dependency at the critical-strip boundary

The unconditional native construction reaches a continuous, strictly
positive Euler-coupled determinant profile on `σ > 1`, together with exact
phase reversal.  It does not yet supply a one-channel completion through the
critical strip.

This module isolates the next implication without importing complex numbers,
Gamma, zeta, Xi, analytic continuation, or a Riemann-hypothesis API.

For a real-valued native one-channel kernel we define:

* critical reflection `(σ, τ) ↦ (1 - σ, -τ)`;
* its zero-set critical-line property;
* the Hat hierarchy multiplier `η₊ ^ (σ - 1/2)`; and
* one-sided passivity of every zero mode.

Exact one-channel reflection transports passivity to the opposite side.
Because the positive Hat inflation root is strictly larger than one, the two
one-sided inequalities force `σ = 1/2`.  Thus the missing native implication
is reduced exactly to two independently checkable laws: one-channel
reflection and zero-mode passivity.

An explicit centered quadratic kernel then proves that one-channel reflection
alone is insufficient: it has exact reflection symmetry and off-critical
zeros.  This is a concrete native obstruction, not a statement about any
external classical function.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCriticalStripDependency

open NativeInfinitePoissonRenormalization
open NativeEulerDeterminantProfile

noncomputable section

/-! ## Native critical-strip predicates -/

/-- The intrinsic real two-coordinate spectral index. -/
abbrev SpectralPoint :=
  NativeEulerDeterminantProfile.SpectralPoint

/--
Critical reflection on the native two-coordinate index.

The real coordinate is reflected across `1/2`; phase orientation is reversed.
-/
def criticalReflect
    (point : SpectralPoint) :
    SpectralPoint :=
  (1 - point.1, -point.2)

@[simp]
theorem criticalReflect_fst
    (point : SpectralPoint) :
    (criticalReflect point).1 = 1 - point.1 :=
  rfl

@[simp]
theorem criticalReflect_snd
    (point : SpectralPoint) :
    (criticalReflect point).2 = -point.2 :=
  rfl

@[simp]
theorem criticalReflect_involutive
    (point : SpectralPoint) :
    criticalReflect (criticalReflect point) = point := by
  ext <;> simp [criticalReflect]

/-- A real one-channel kernel indexed by the native spectral plane. -/
abbrev NativeRealKernel :=
  SpectralPoint → ℝ

/-- Exact one-channel critical reflection. -/
def OneChannelReflectionLaw
    (kernel : NativeRealKernel) :
    Prop :=
  ∀ point,
    kernel (criticalReflect point) = kernel point

/-- Every zero of the kernel lies on the centered line `σ = 1/2`. -/
def CriticalLineZeroLaw
    (kernel : NativeRealKernel) :
    Prop :=
  ∀ point,
    kernel point = 0 →
      point.1 = (1 / 2 : ℝ)

/-- Exact positive Hat hierarchy multiplier of one spectral mode. -/
def hierarchyMultiplier
    (point : SpectralPoint) :
    ℝ :=
  etaReal ^ (point.1 - (1 / 2 : ℝ))

/--
Every zero mode is passive in the forward Hat inflation direction.

Reflection will supply the corresponding inequality in the reverse
direction; no second passivity postulate is needed.
-/
def ZeroModePassivity
    (kernel : NativeRealKernel) :
    Prop :=
  ∀ point,
    kernel point = 0 →
      hierarchyMultiplier point ≤ 1

/-! ## The exact Hat multiplier calculation -/

theorem hierarchyMultiplier_pos
    (point : SpectralPoint) :
    0 < hierarchyMultiplier point :=
  Real.rpow_pos_of_pos etaReal_pos _

/--
Forward passivity of a Hat mode is exactly the upper half of the centered
line inequality.
-/
theorem hierarchyMultiplier_le_one_iff
    (point : SpectralPoint) :
    hierarchyMultiplier point ≤ 1 ↔
      point.1 ≤ (1 / 2 : ℝ) := by
  have hmono :
      StrictMono (etaReal ^ · : ℝ → ℝ) :=
    Real.strictMono_rpow_of_base_gt_one one_lt_etaReal
  have hcompare :
      etaReal ^ (point.1 - (1 / 2 : ℝ)) ≤
          etaReal ^ (0 : ℝ) ↔
        point.1 - (1 / 2 : ℝ) ≤ 0 :=
    hmono.le_iff_le
  simpa only [hierarchyMultiplier, Real.rpow_zero,
    sub_nonpos] using hcompare

/--
Reverse passivity, expressed as passivity of the critically reflected mode,
is exactly the lower centered-line inequality.
-/
theorem hierarchyMultiplier_reflect_le_one_iff
    (point : SpectralPoint) :
    hierarchyMultiplier (criticalReflect point) ≤ 1 ↔
      (1 / 2 : ℝ) ≤ point.1 := by
  rw [hierarchyMultiplier_le_one_iff]
  simp [criticalReflect]
  constructor <;> intro h <;> linarith

/-! ## The complete downstream critical-line implication -/

/-- A zero is carried to a zero by exact one-channel reflection. -/
theorem reflected_zero
    {kernel : NativeRealKernel}
    (hreflect : OneChannelReflectionLaw kernel)
    {point : SpectralPoint}
    (hzero : kernel point = 0) :
    kernel (criticalReflect point) = 0 := by
  rw [hreflect point]
  exact hzero

/--
The precise native critical-line theorem.

Once a one-channel kernel has both exact critical reflection and passive Hat
scale transport on its zero modes, every zero lies on `σ = 1/2`.
-/
theorem criticalLineZeroLaw_of_reflection_and_passivity
    {kernel : NativeRealKernel}
    (hreflect : OneChannelReflectionLaw kernel)
    (hpassive : ZeroModePassivity kernel) :
    CriticalLineZeroLaw kernel := by
  intro point hzero
  have hupper :
      point.1 ≤ (1 / 2 : ℝ) :=
    (hierarchyMultiplier_le_one_iff point).mp
      (hpassive point hzero)
  have hlower :
      (1 / 2 : ℝ) ≤ point.1 :=
    (hierarchyMultiplier_reflect_le_one_iff point).mp
      (hpassive (criticalReflect point)
        (reflected_zero hreflect hzero))
  exact le_antisymm hupper hlower

/--
Equivalent dependency form: under exact one-channel reflection, proving
zero-mode passivity is sufficient for the full centered zero law.
-/
theorem reflection_passivity_implies_centered_zeros
    (kernel : NativeRealKernel) :
    OneChannelReflectionLaw kernel →
      ZeroModePassivity kernel →
      CriticalLineZeroLaw kernel :=
  fun hreflect hpassive =>
    criticalLineZeroLaw_of_reflection_and_passivity
      hreflect hpassive

/-! ## A continuation interface for the constructed Euler determinant -/

/--
A total one-channel completion of the determinant profile currently proved on
`σ > 1`.

This interface deliberately asks only for agreement and reflection.  It does
not smuggle in continuity, analyticity, a zero theorem, or an identification
with an external function.
-/
structure OneChannelDeterminantCompletion where
  kernel : NativeRealKernel
  agrees_on_euler_half_plane :
    ∀ point,
      point ∈ EulerHalfPlane →
      kernel point = nativeEulerDeterminant point
  reflection :
    OneChannelReflectionLaw kernel

namespace OneChannelDeterminantCompletion

/-- Agreement with the proved determinant makes the right half-plane zero-free. -/
theorem ne_zero_of_gt_one
    (completion : OneChannelDeterminantCompletion)
    (point : SpectralPoint)
    (hpoint : 1 < point.1) :
    completion.kernel point ≠ 0 := by
  rw [completion.agrees_on_euler_half_plane point hpoint]
  exact nativeEulerDeterminant_ne_zero point

/--
Reflection transports the proved right-half-plane nonvanishing to `σ < 0`.
-/
theorem ne_zero_of_neg
    (completion : OneChannelDeterminantCompletion)
    (point : SpectralPoint)
    (hpoint : point.1 < 0) :
    completion.kernel point ≠ 0 := by
  intro hzero
  have hreflectedZero :
      completion.kernel (criticalReflect point) = 0 :=
    reflected_zero completion.reflection hzero
  have hreflectedRight :
      1 < (criticalReflect point).1 := by
    simp [criticalReflect]
    linarith
  exact
    (completion.ne_zero_of_gt_one
      (criticalReflect point) hreflectedRight)
      hreflectedZero

/--
Agreement plus one-channel reflection already confines every possible zero to
the closed strip `0 ≤ σ ≤ 1`.
-/
theorem zero_mem_closedStrip
    (completion : OneChannelDeterminantCompletion)
    (point : SpectralPoint)
    (hzero : completion.kernel point = 0) :
    0 ≤ point.1 ∧ point.1 ≤ 1 := by
  constructor
  · by_contra hnot
    exact
      (completion.ne_zero_of_neg point
        (lt_of_not_ge hnot)) hzero
  · by_contra hnot
    exact
      (completion.ne_zero_of_gt_one point
        (lt_of_not_ge hnot)) hzero

/--
The remaining native zero-location implication for a completed determinant:
zero-mode passivity upgrades outer-domain nonvanishing and reflection to the
centered line.
-/
theorem criticalLineZeroLaw_of_passivity
    (completion : OneChannelDeterminantCompletion)
    (hpassive : ZeroModePassivity completion.kernel) :
    CriticalLineZeroLaw completion.kernel :=
  criticalLineZeroLaw_of_reflection_and_passivity
    completion.reflection hpassive

end OneChannelDeterminantCompletion

/-! ## Reflection alone is insufficient -/

/--
An entirely native centered quadratic kernel.

For `a ≠ 0` it has two reflected off-center zero lines at
`σ = 1/2 ± a`.
-/
def centeredQuadraticKernel
    (a : ℝ) :
    NativeRealKernel :=
  fun point =>
    (point.1 - (1 / 2 : ℝ)) ^ 2 - a ^ 2

/-- The centered quadratic has exact one-channel critical reflection. -/
theorem centeredQuadraticKernel_reflection
    (a : ℝ) :
    OneChannelReflectionLaw
      (centeredQuadraticKernel a) := by
  intro point
  simp [centeredQuadraticKernel, criticalReflect]
  ring

/-- Its right-hand reflected point is a zero. -/
theorem centeredQuadraticKernel_zero_right
    (a phase : ℝ) :
    centeredQuadraticKernel a
        ((1 / 2 : ℝ) + a, phase) = 0 := by
  simp [centeredQuadraticKernel]

/-- A nonzero parameter therefore gives an off-critical zero. -/
theorem centeredQuadraticKernel_not_criticalLine
    {a : ℝ}
    (ha : a ≠ 0) :
    ¬ CriticalLineZeroLaw
        (centeredQuadraticKernel a) := by
  intro hline
  have hcenter :=
    hline ((1 / 2 : ℝ) + a, 0)
      (centeredQuadraticKernel_zero_right a 0)
  apply ha
  change (1 / 2 : ℝ) + a = 1 / 2 at hcenter
  linarith

/--
Concrete native separation theorem: exact one-channel reflection does not,
by itself, imply that zeros lie on the critical line.
-/
theorem oneChannelReflection_does_not_force_criticalLine :
    ∃ kernel : NativeRealKernel,
      OneChannelReflectionLaw kernel ∧
      ¬ CriticalLineZeroLaw kernel := by
  refine
    ⟨centeredQuadraticKernel 1,
      centeredQuadraticKernel_reflection 1, ?_⟩
  exact centeredQuadraticKernel_not_criticalLine
    (by norm_num)

/-! ## Boundary of the current Euler determinant profile -/

/--
The currently constructed Euler-coupled determinant profile has no zeros at
all.  Consequently it already satisfies the zero-location predicate, but
only vacuously; this does not turn it into a completed one-channel spectral
function.
-/
theorem nativeEulerDeterminant_criticalLineZeroLaw :
    CriticalLineZeroLaw nativeEulerDeterminant := by
  intro point hzero
  exact False.elim
    (nativeEulerDeterminant_ne_zero point hzero)

/--
The exact audit boundary in one theorem package.

* the current determinant is globally nonzero;
* reflection alone cannot force centered zeros; and
* reflection plus Hat zero-mode passivity does force them.
-/
theorem nativeCriticalStripDependency_characterization :
    CriticalLineZeroLaw nativeEulerDeterminant ∧
      (∃ kernel : NativeRealKernel,
        OneChannelReflectionLaw kernel ∧
        ¬ CriticalLineZeroLaw kernel) ∧
      (∀ kernel : NativeRealKernel,
        OneChannelReflectionLaw kernel →
        ZeroModePassivity kernel →
        CriticalLineZeroLaw kernel) :=
  ⟨nativeEulerDeterminant_criticalLineZeroLaw,
    oneChannelReflection_does_not_force_criticalLine,
    reflection_passivity_implies_centered_zeros⟩

end

end NativeCriticalStripDependency
end AnalyticEEP
end HatHull
end EEPRH
