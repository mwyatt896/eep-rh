import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Hurwitz zero persistence

This file proves the zero-free form of Hurwitz's theorem needed for locally
uniform limits of the finite EEP spectral determinants.

If a net of holomorphic, zero-free functions on a connected open domain
converges locally uniformly, then its limit is either identically zero or is
again zero-free.

The proof is the reciprocal maximum-modulus argument.  If the nonzero limit
had a zero at `z₀`, isolated zeros provide a small closed disk on whose
boundary the limit is bounded away from zero.  For a sufficiently close
zero-free approximant `F i`, the holomorphic function

`z ↦ F i z₀ / F i z`

has norm at most `1 / 2` on the boundary.  The maximum-modulus principle
propagates this estimate to the center, where the same quotient is exactly
one, a contradiction.

No argument principle, zero-counting theorem, choice of logarithm, or
additional compactness hypothesis is assumed.
-/

open Filter Metric Set

open scoped Topology

namespace EEPRH.Analytic

variable {ι : Type*} {p : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
  {U : Set ℂ}

/--
**Hurwitz's theorem, zero-free form.**

Let `U` be an open connected domain.  Suppose `F i` converges locally
uniformly to `f` on `U`, the functions `F i` are eventually holomorphic on
`U`, and they are eventually zero-free there.  Then `f` is either identically
zero on `U` or zero-free on `U`.

The filter formulation applies both to ordinary sequences (`p = atTop`) and
to more general approximation nets.
-/
theorem eqOn_zero_or_zeroFree_of_tendstoLocallyUniformlyOn
    [p.NeBot]
    (hUo : IsOpen U)
    (hUc : IsPreconnected U)
    (hlim : TendstoLocallyUniformlyOn F f p U)
    (hFhol : ∀ᶠ i in p, DifferentiableOn ℂ (F i) U)
    (hFzero : ∀ᶠ i in p, ∀ z ∈ U, F i z ≠ 0) :
    EqOn f 0 U ∨ ∀ z ∈ U, f z ≠ 0 := by
  have hfDiff : DifferentiableOn ℂ f U :=
    hlim.differentiableOn hFhol hUo
  have hfAn : AnalyticOnNhd ℂ f U :=
    hfDiff.analyticOnNhd hUo
  apply or_iff_not_imp_right.mpr
  intro hfHasZero
  simp only [not_forall, not_ne_iff] at hfHasZero
  obtain ⟨z₀, hz₀U, hz₀⟩ := hfHasZero
  by_contra hfNotEqOn
  have hfPunctured : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := by
    rcases (hfAn z₀ hz₀U).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact False.elim <| hfNotEqOn <|
        hfAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz₀U h
    · exact h
  have hAnNhd : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ f z :=
    (show ∀ᶠ z in 𝓝 z₀, z ∈ U from hUo.mem_nhds hz₀U).mono
      fun z hz ↦ hfAn z hz
  have hUNhd : ∀ᶠ z in 𝓝 z₀, z ∈ U :=
    hUo.mem_nhds hz₀U
  obtain ⟨r, hr, hclosedU, hclosedAn, hclosedZero⟩ :
      ∃ r > 0,
        closedBall z₀ r ⊆ U ∧
        (∀ z ∈ closedBall z₀ r, AnalyticAt ℂ f z) ∧
        (∀ z ∈ closedBall z₀ r, z ≠ z₀ → f z ≠ 0) := by
    simpa only [ofPred_and, subset_inter_iff, and_assoc] using!
      nhds_basis_closedBall.mem_iff.mp
        (hUNhd.and (hAnNhd.and (eventually_nhdsWithin_iff.mp hfPunctured)))
  have hsphereNonempty : (sphere z₀ r).Nonempty :=
    NormedSpace.sphere_nonempty.mpr hr.le
  have hsphereZero : ∀ z ∈ sphere z₀ r, f z ≠ 0 := by
    intro z hz
    exact hclosedZero z (sphere_subset_closedBall hz)
      (ne_of_mem_sphere hz hr.ne')
  have hfContinuousSphere : ContinuousOn (fun z ↦ ‖f z‖) (sphere z₀ r) :=
    continuous_norm.comp_continuousOn
      (hfDiff.continuousOn.mono
        (sphere_subset_closedBall.trans hclosedU))
  obtain ⟨w, hwSphere, hwMin⟩ :=
    (isCompact_sphere z₀ r).exists_isMinOn hsphereNonempty hfContinuousSphere
  let m : ℝ := ‖f w‖
  have hm : 0 < m := by
    simpa only [m, norm_pos_iff] using hsphereZero w hwSphere
  have hSphereLower : ∀ z ∈ sphere z₀ r, m ≤ ‖f z‖ := by
    intro z hz
    exact hwMin hz
  have hUniform :
      TendstoUniformlyOn F f p (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).mp hlim
      (closedBall z₀ r) hclosedU (isCompact_closedBall z₀ r)
  have hClose : ∀ᶠ i in p,
      ∀ z ∈ closedBall z₀ r, dist (f z) (F i z) < m / 4 :=
    (Metric.tendstoUniformlyOn_iff.mp hUniform) (m / 4) (by positivity)
  obtain ⟨i, hiHol, hiZero, hiClose⟩ :
      ∃ i,
        DifferentiableOn ℂ (F i) U ∧
        (∀ z ∈ U, F i z ≠ 0) ∧
        (∀ z ∈ closedBall z₀ r, dist (f z) (F i z) < m / 4) :=
    (hFhol.and (hFzero.and hClose)).exists
  let g : ℂ → ℂ := fun z ↦ F i z₀ / F i z
  have hgDiff : DifferentiableOn ℂ g U := by
    dsimp only [g]
    exact (differentiableOn_const (F i z₀)).div hiHol hiZero
  have hgBoundary : ∀ z ∈ frontier (ball z₀ r), ‖g z‖ ≤ (1 / 2 : ℝ) := by
    intro z hz
    have hzSphere : z ∈ sphere z₀ r :=
      frontier_ball_subset_sphere hz
    have hzClosed : z ∈ closedBall z₀ r :=
      sphere_subset_closedBall hzSphere
    have hz₀Closed : z₀ ∈ closedBall z₀ r :=
      mem_closedBall_self hr.le
    have hnum : ‖F i z₀‖ < m / 4 := by
      have := hiClose z₀ hz₀Closed
      simpa [hz₀, dist_comm] using this
    have hdenErr : ‖f z - F i z‖ < m / 4 := by
      simpa [dist_eq_norm] using hiClose z hzClosed
    have hden : 3 * m / 4 < ‖F i z‖ := by
      have hrev : ‖f z‖ - ‖f z - F i z‖ ≤ ‖F i z‖ := by
        simpa [sub_sub_cancel] using
          (norm_sub_norm_le (f z) (f z - F i z))
      have hlow := hSphereLower z hzSphere
      linarith
    have htwo : 2 * ‖F i z₀‖ ≤ ‖F i z‖ := by
      linarith
    have hdenPos : 0 < ‖F i z‖ := norm_pos_iff.mpr (hiZero z <| hclosedU hzClosed)
    dsimp only [g]
    rw [norm_div]
    rw [div_le_iff₀ hdenPos]
    nlinarith
  have hgMax :
      ‖g z₀‖ ≤ (1 / 2 : ℝ) :=
    Complex.norm_le_of_forall_mem_frontier_norm_le
      isBounded_ball
      (hgDiff.diffContOnCl_ball hclosedU)
      hgBoundary
      (subset_closure <| mem_ball_self hr)
  have hgCenter : ‖g z₀‖ = 1 := by
    dsimp only [g]
    rw [div_self (hiZero z₀ hz₀U), norm_one]
  linarith

/--
Pointwise corollary of `eqOn_zero_or_zeroFree_of_tendstoLocallyUniformlyOn`
when one value of the limit is already known to be nonzero.
-/
theorem zeroFree_of_tendstoLocallyUniformlyOn
    [p.NeBot]
    (hUo : IsOpen U)
    (hUc : IsPreconnected U)
    (hlim : TendstoLocallyUniformlyOn F f p U)
    (hFhol : ∀ᶠ i in p, DifferentiableOn ℂ (F i) U)
    (hFzero : ∀ᶠ i in p, ∀ z ∈ U, F i z ≠ 0)
    {z₁ : ℂ} (hz₁U : z₁ ∈ U) (hz₁ : f z₁ ≠ 0) :
    ∀ z ∈ U, f z ≠ 0 := by
  rcases eqOn_zero_or_zeroFree_of_tendstoLocallyUniformlyOn
    hUo hUc hlim hFhol hFzero with h | h
  · exact False.elim <| hz₁ (h hz₁U)
  · exact h

/--
Entire-function specialization of Hurwitz's theorem.

This is the form used when the approximants are finite entire spectral
determinants and their limit is the completed entire function.
-/
theorem eq_zero_or_zeroFree_of_tendstoLocallyUniformly
    [p.NeBot]
    (hlim : TendstoLocallyUniformly F f p)
    (hFhol : ∀ᶠ i in p, Differentiable ℂ (F i))
    (hFzero : ∀ᶠ i in p, ∀ z, F i z ≠ 0) :
    f = 0 ∨ ∀ z, f z ≠ 0 := by
  have h := eqOn_zero_or_zeroFree_of_tendstoLocallyUniformlyOn
    (U := univ)
    isOpen_univ
    isPreconnected_univ
    (tendstoLocallyUniformlyOn_univ.mpr hlim)
    (hFhol.mono fun i hi ↦ differentiableOn_univ.mpr hi)
    (hFzero.mono fun i hi z _ ↦ hi z)
  simpa only [eqOn_univ, mem_univ, forall_const] using h

end EEPRH.Analytic
