import EEPRH.AnalyticEEP.NativeInfinitePoissonRenormalization
import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt

/-!
# Genuine nonperiodic finite refinement of the native Poisson kernel

This module approximates the nonperiodic integral Hat-orbit kernel by honest
symmetric finite windows

`[-N, N] ⊂ ℤ`.

The window sums converge in the existing two-sided Hat Hilbert space to
`infinitePoissonAtCenter`.  Reflection is exact at every finite window.
Hierarchy shift is exact for translated (not artificially wrapped) windows,
and continuity of the native scale operator carries the symmetric finite
limits to the already-proved infinite shift law.

No finite cyclic quotient or finite Fourier transform is identified with
these truncations.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePoissonRefinementLimit

open scoped BigOperators Classical lp
open Filter Finset Topology
open NativeInfinitePoissonRenormalization

noncomputable section

/-! ## Finite nonperiodic windows -/

/-- Finite native Poisson sum on an arbitrary closed integral window. -/
def intervalPoissonTruncation
    (center : ℝ)
    (lower upper : ℤ) :
    TwoSidedScaleHilbert :=
  ∑ scale ∈ Finset.Icc lower upper,
    infinitePoissonTerm center scale

/-- Symmetric finite truncation on the injective marker orbit. -/
def symmetricPoissonTruncation
    (center : ℝ)
    (radius : ℕ) :
    TwoSidedScaleHilbert :=
  intervalPoissonTruncation center
    (-(radius : ℤ)) (radius : ℤ)

/-- Reflection of a finite symmetric marker window. -/
def reflectedSymmetricPoissonTruncation
    (center : ℝ)
    (radius : ℕ) :
    TwoSidedScaleHilbert :=
  ∑ scale ∈ Finset.Icc (-(radius : ℤ)) (radius : ℤ),
    infiniteGaussianWeight center scale •
      markedScaleBasis (-scale)

/-! ## Genuine Hilbert-space refinement limit -/

/--
The symmetric nonperiodic windows converge in the two-sided Hat Hilbert
space to the infinite native Poisson kernel.
-/
theorem tendsto_symmetricPoissonTruncation
    (center : ℝ) :
    Tendsto
      (symmetricPoissonTruncation center)
      atTop
      (𝓝 (infinitePoissonAtCenter center)) := by
  have hHasSum :
      HasSum
        (infinitePoissonTerm center)
        (infinitePoissonAtCenter center)
        (SummationFilter.symmetricIcc ℤ) :=
    (summable_infinitePoissonTerm center).hasSum.mono_left
      (SummationFilter.symmetricIcc ℤ).le_atTop
  rw [SummationFilter.hasSum_symmetricIcc_iff] at hHasSum
  change
    Tendsto
      (fun radius : ℕ =>
        ∑ scale ∈
          Finset.Icc (-(radius : ℤ)) (radius : ℤ),
          infinitePoissonTerm center scale)
      atTop
      (𝓝 (infinitePoissonAtCenter center))
  exact hHasSum

/-! ## Exact finite reflection -/

/-- Negation preserves every symmetric integral truncation window. -/
theorem neg_mem_symmetricIcc_iff
    (radius : ℕ)
    (scale : ℤ) :
    scale ∈ Finset.Icc (-(radius : ℤ)) (radius : ℤ) ↔
      -scale ∈ Finset.Icc (-(radius : ℤ)) (radius : ℤ) := by
  simp only [Finset.mem_Icc]
  omega

/-- Reflection is exact at every finite nonperiodic window. -/
theorem reflectedSymmetricPoissonTruncation_eq
    (center : ℝ)
    (radius : ℕ) :
    reflectedSymmetricPoissonTruncation center radius =
      symmetricPoissonTruncation (-center) radius := by
  unfold reflectedSymmetricPoissonTruncation
    symmetricPoissonTruncation intervalPoissonTruncation
  refine Finset.sum_equiv (Equiv.neg ℤ) ?_ ?_
  · intro scale
    exact neg_mem_symmetricIcc_iff radius scale
  · intro scale hscale
    change
      infiniteGaussianWeight center scale •
          markedScaleBasis (-scale) =
        infinitePoissonTerm (-center) (-scale)
    unfold infinitePoissonTerm
    congr 1
    unfold infiniteGaussianWeight
    congr 2
    push_cast
    ring

/-- Reflected finite windows converge to the reflected infinite kernel. -/
theorem tendsto_reflectedSymmetricPoissonTruncation
    (center : ℝ) :
    Tendsto
      (reflectedSymmetricPoissonTruncation center)
      atTop
      (𝓝 (reflectedInfinitePoissonAtCenter center)) := by
  have h :=
    tendsto_symmetricPoissonTruncation (-center)
  rw [reflectedInfinitePoissonAtCenter_eq center]
  exact h.congr'
    (Filter.Eventually.of_forall
      (fun radius =>
        (reflectedSymmetricPoissonTruncation_eq
          center radius).symm))

/-! ## Exact translated-window scale covariance -/

/--
Native hierarchy shift acts exactly on each finite window, translating the
window rather than wrapping either endpoint.
-/
theorem scaleShift_intervalPoissonTruncation
    (center : ℝ)
    (lower upper : ℤ) :
    scaleShiftCLM
        (intervalPoissonTruncation center lower upper) =
      intervalPoissonTruncation
        (center - 1) (lower - 1) (upper - 1) := by
  unfold intervalPoissonTruncation
  rw [map_sum]
  refine Finset.sum_equiv
    (Equiv.addRight (-1 : ℤ)) ?_ ?_
  · intro scale
    simp only [Finset.mem_Icc]
    change
      (lower ≤ scale ∧ scale ≤ upper) ↔
        (lower - 1 ≤ scale + -1 ∧
          scale + -1 ≤ upper - 1)
    omega
  · intro scale hscale
    change
      scaleShiftCLM
          (infinitePoissonTerm center scale) =
        infinitePoissonTerm
          (center - 1) (scale + -1)
    unfold infinitePoissonTerm
    rw [map_smul, scaleShiftCLM_apply,
      unitaryScaleShift_markedScaleBasis]
    rw [show scale + -1 = scale - 1 by ring]
    congr 1
    have hweight :=
      infiniteGaussianWeight_shift center (scale - 1)
    simpa using hweight

/--
For a symmetric input window, native scale shift produces the adjacent
translated window.  In particular, no endpoint is identified with the
opposite endpoint.
-/
theorem scaleShift_symmetricPoissonTruncation
    (center : ℝ)
    (radius : ℕ) :
    scaleShiftCLM
        (symmetricPoissonTruncation center radius) =
      intervalPoissonTruncation
        (center - 1)
        (-(radius : ℤ) - 1)
        ((radius : ℤ) - 1) := by
  exact
    scaleShift_intervalPoissonTruncation
      center (-(radius : ℤ)) (radius : ℤ)

/--
Applying native scale shift to symmetric finite windows converges strongly to
the exactly shifted infinite kernel.
-/
theorem tendsto_scaleShift_symmetricPoissonTruncation
    (center : ℝ) :
    Tendsto
      (fun radius =>
        scaleShiftCLM
          (symmetricPoissonTruncation center radius))
      atTop
      (𝓝 (infinitePoissonAtCenter (center - 1))) := by
  have h :=
    scaleShiftCLM.continuous.continuousAt.tendsto.comp
      (tendsto_symmetricPoissonTruncation center)
  rw [scaleShift_infinitePoissonAtCenter center] at h
  exact h

/-! ## Positive-time specialization -/

/-- Symmetric finite windows converge to the positive-time native kernel. -/
theorem tendsto_symmetricNativePoissonTruncation
    (time : PositiveTime) :
    Tendsto
      (symmetricPoissonTruncation
        (logarithmicScaleCenter time))
      atTop
      (𝓝 (nativeInfinitePoissonKernel time)) := by
  exact
    tendsto_symmetricPoissonTruncation
      (logarithmicScaleCenter time)

/-!
## Exact boundary

The truncations here are finite subsets of the injective `ℤ`-indexed Hat
marker orbit.  They have no periodic endpoint identification.  Reflection
is exact on every symmetric window; scale shift is exact after translating
the window; both operations pass to the genuine Hilbert-space limit.

This does not construct an infinite Fourier transform or prove convergence
of finite cyclic Fourier transforms.  Those are separate analytic objects.
-/

end

end NativePoissonRefinementLimit
end AnalyticEEP
end HatHull
end EEPRH
