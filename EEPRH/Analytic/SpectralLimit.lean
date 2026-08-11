import EEPRH.Analytic.Hurwitz
import EEPRH.EEPFiniteSpectrum
import EEPRH.EEPXiCompletion
import Mathlib.Analysis.Complex.Convex

/-!
# Locally uniform limits of finite Hermitian EEP determinants

This module packages the analytic step between finite Hermitian EEP scale
operators and the completed intrinsic Euler function.

A `FiniteHermitianSpectralFamily` consists of:

* one finite Hermitian matrix at every cutoff;
* a zero-free entire normalization factor at every cutoff.

Its normalized centered determinant is

`normalizer J s * det (s - 1/2 - I * H_J)`.

Every finite approximant is entire and all of its zeros lie on the critical
line.  A `FiniteHermitianSpectralApproximation f` additionally proves locally
uniform convergence of these approximants to `f`.  Hurwitz's theorem, applied
separately to the two open half-planes, then shows that any nonzero limit has
no off-critical zeros.

The final specialization defines the exact remaining EEP construction:
`EEPSpectralApproximation` is such a source-derived family converging locally
uniformly to `eepXi`.  Supplying an inhabitant proves the Riemann hypothesis.
This file deliberately does **not** manufacture or assume an inhabitant.
-/

open Filter Set

open scoped Topology

namespace EEPRH
namespace Hat

/-- The open half-plane strictly to the left of the critical line. -/
def criticalLeftHalfPlane : Set ℂ :=
  {s : ℂ | s.re < (1 / 2 : ℝ)}

/-- The open half-plane strictly to the right of the critical line. -/
def criticalRightHalfPlane : Set ℂ :=
  {s : ℂ | (1 / 2 : ℝ) < s.re}

theorem isOpen_criticalLeftHalfPlane :
    IsOpen criticalLeftHalfPlane :=
  isOpen_lt Complex.continuous_re continuous_const

theorem isOpen_criticalRightHalfPlane :
    IsOpen criticalRightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

theorem isPreconnected_criticalLeftHalfPlane :
    IsPreconnected criticalLeftHalfPlane :=
  (convex_halfSpace_re_lt (1 / 2 : ℝ)).isPreconnected

theorem isPreconnected_criticalRightHalfPlane :
    IsPreconnected criticalRightHalfPlane :=
  (convex_halfSpace_re_gt (1 / 2 : ℝ)).isPreconnected

/--
A family of finite Hermitian scale operators together with harmless entire
normalizations.

The normalization is included because determinant limits of growing matrices
usually require cutoff-dependent scalar renormalization.  Requiring it to be
entire and zero-free guarantees that it changes neither the finite zero set
nor the critical-line argument.
-/
structure FiniteHermitianSpectralFamily where
  dimension : ℕ → ℕ
  operator :
    (J : ℕ) →
      Matrix (Fin (dimension J)) (Fin (dimension J)) ℂ
  hermitian :
    ∀ J, (operator J).IsHermitian
  normalizer : ℕ → ℂ → ℂ
  normalizer_entire :
    ∀ J, Differentiable ℂ (normalizer J)
  normalizer_ne_zero :
    ∀ J s, normalizer J s ≠ 0

namespace FiniteHermitianSpectralFamily

/-- The unnormalized centered determinant at cutoff `J`. -/
noncomputable def rawDeterminant
    (A : FiniteHermitianSpectralFamily)
    (J : ℕ)
    (s : ℂ) : ℂ :=
  finiteSpectralDet (A.operator J) (A.hermitian J) s

/-- The entire normalized centered determinant at cutoff `J`. -/
noncomputable def approximant
    (A : FiniteHermitianSpectralFamily)
    (J : ℕ)
    (s : ℂ) : ℂ :=
  A.normalizer J s * A.rawDeterminant J s

/-- Every finite centered determinant is entire. -/
theorem differentiable_rawDeterminant
    (A : FiniteHermitianSpectralFamily)
    (J : ℕ) :
    Differentiable ℂ (A.rawDeterminant J) := by
  rw [show A.rawDeterminant J =
      fun s ↦
        ∏ i : Fin (A.dimension J),
          (s - (1 / 2 : ℂ) -
            Complex.I *
              ((A.hermitian J).eigenvalues i : ℂ)) by
    funext s
    exact finiteSpectralDet_eq_prod
      (A.operator J) (A.hermitian J) s]
  fun_prop

/-- Every normalized finite approximant is entire. -/
theorem differentiable_approximant
    (A : FiniteHermitianSpectralFamily)
    (J : ℕ) :
    Differentiable ℂ (A.approximant J) :=
  (A.normalizer_entire J).mul (A.differentiable_rawDeterminant J)

/-- A finite approximant cannot vanish in the left half-plane. -/
theorem approximant_ne_zero_of_mem_left
    (A : FiniteHermitianSpectralFamily)
    (J : ℕ)
    {s : ℂ}
    (hs : s ∈ criticalLeftHalfPlane) :
    A.approximant J s ≠ 0 := by
  intro hzero
  have hraw : A.rawDeterminant J s = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (A.normalizer_ne_zero J s)
  have hline :
      s.re = (1 / 2 : ℝ) :=
    finiteSpectralDet_zero_re
      (A.operator J)
      (A.hermitian J)
      hraw
  exact (ne_of_lt hs) hline

/-- A finite approximant cannot vanish in the right half-plane. -/
theorem approximant_ne_zero_of_mem_right
    (A : FiniteHermitianSpectralFamily)
    (J : ℕ)
    {s : ℂ}
    (hs : s ∈ criticalRightHalfPlane) :
    A.approximant J s ≠ 0 := by
  intro hzero
  have hraw : A.rawDeterminant J s = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (A.normalizer_ne_zero J s)
  have hline :
      s.re = (1 / 2 : ℝ) :=
    finiteSpectralDet_zero_re
      (A.operator J)
      (A.hermitian J)
      hraw
  exact (ne_of_gt hs) hline

end FiniteHermitianSpectralFamily

/--
A finite Hermitian spectral family whose normalized determinants converge
locally uniformly to one entire candidate.

The convergence field is the substantive analytic construction obligation;
all zero-location consequences below are derived from it.
-/
structure FiniteHermitianSpectralApproximation
    (limit : ℂ → ℂ) where
  family : FiniteHermitianSpectralFamily
  converges :
    TendstoLocallyUniformly family.approximant limit atTop

namespace FiniteHermitianSpectralApproximation

variable {limit : ℂ → ℂ}

/-- The locally uniform spectral limit is entire. -/
theorem limit_differentiable
    (A : FiniteHermitianSpectralApproximation limit) :
    Differentiable ℂ limit := by
  rw [← differentiableOn_univ]
  exact
    (tendstoLocallyUniformlyOn_univ.mpr A.converges).differentiableOn
      (Eventually.of_forall fun J ↦
        (A.family.differentiable_approximant J).differentiableOn)
      isOpen_univ

/--
If the entire spectral limit is nonzero as a function, it has no zeros in
the open left half-plane.
-/
theorem zeroFreeOn_criticalLeftHalfPlane
    (A : FiniteHermitianSpectralApproximation limit)
    (hlimit : limit ≠ 0) :
    ∀ s ∈ criticalLeftHalfPlane, limit s ≠ 0 := by
  have hlocal :
      TendstoLocallyUniformlyOn
        A.family.approximant limit atTop criticalLeftHalfPlane :=
    (tendstoLocallyUniformlyOn_univ.mpr A.converges).mono
      (subset_univ criticalLeftHalfPlane)
  have hHurwitz :=
    EEPRH.Analytic.eqOn_zero_or_zeroFree_of_tendstoLocallyUniformlyOn
      isOpen_criticalLeftHalfPlane
      isPreconnected_criticalLeftHalfPlane
      hlocal
      (Eventually.of_forall fun J ↦
        (A.family.differentiable_approximant J).differentiableOn)
      (Eventually.of_forall fun J s hs ↦
        A.family.approximant_ne_zero_of_mem_left J hs)
  rcases hHurwitz with hzero | hzero
  · exfalso
    apply hlimit
    have hnhd :
        limit =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [
        isOpen_criticalLeftHalfPlane.mem_nhds
          (show (0 : ℂ) ∈ criticalLeftHalfPlane by
            norm_num [criticalLeftHalfPlane])] with s hs
      exact hzero hs
    have hlimitAn : AnalyticOnNhd ℂ limit univ :=
      A.limit_differentiable.differentiableOn.analyticOnNhd isOpen_univ
    exact hlimitAn.eq_of_eventuallyEq analyticOnNhd_const hnhd
  · exact hzero

/--
If the entire spectral limit is nonzero as a function, it has no zeros in
the open right half-plane.
-/
theorem zeroFreeOn_criticalRightHalfPlane
    (A : FiniteHermitianSpectralApproximation limit)
    (hlimit : limit ≠ 0) :
    ∀ s ∈ criticalRightHalfPlane, limit s ≠ 0 := by
  have hlocal :
      TendstoLocallyUniformlyOn
        A.family.approximant limit atTop criticalRightHalfPlane :=
    (tendstoLocallyUniformlyOn_univ.mpr A.converges).mono
      (subset_univ criticalRightHalfPlane)
  have hHurwitz :=
    EEPRH.Analytic.eqOn_zero_or_zeroFree_of_tendstoLocallyUniformlyOn
      isOpen_criticalRightHalfPlane
      isPreconnected_criticalRightHalfPlane
      hlocal
      (Eventually.of_forall fun J ↦
        (A.family.differentiable_approximant J).differentiableOn)
      (Eventually.of_forall fun J s hs ↦
        A.family.approximant_ne_zero_of_mem_right J hs)
  rcases hHurwitz with hzero | hzero
  · exfalso
    apply hlimit
    have hnhd :
        limit =ᶠ[𝓝 (1 : ℂ)] 0 := by
      filter_upwards [
        isOpen_criticalRightHalfPlane.mem_nhds
          (show (1 : ℂ) ∈ criticalRightHalfPlane by
            norm_num [criticalRightHalfPlane])] with s hs
      exact hzero hs
    have hlimitAn : AnalyticOnNhd ℂ limit univ :=
      A.limit_differentiable.differentiableOn.analyticOnNhd isOpen_univ
    exact hlimitAn.eq_of_eventuallyEq analyticOnNhd_const hnhd
  · exact hzero

/-- Every zero of a nonzero spectral limit lies on the critical line. -/
theorem zero_re
    (A : FiniteHermitianSpectralApproximation limit)
    (hlimit : limit ≠ 0)
    {s : ℂ}
    (hzero : limit s = 0) :
    s.re = (1 / 2 : ℝ) := by
  have hnleft : ¬s.re < (1 / 2 : ℝ) := by
    intro hs
    exact A.zeroFreeOn_criticalLeftHalfPlane hlimit s hs hzero
  have hnright : ¬(1 / 2 : ℝ) < s.re := by
    intro hs
    exact A.zeroFreeOn_criticalRightHalfPlane hlimit s hs hzero
  linarith

end FiniteHermitianSpectralApproximation

/--
The exact source-derived spectral construction still to be supplied:
finite Hermitian EEP scale operators, zero-free normalizations, and locally
uniform convergence of their normalized determinants to `eepXi`.

This is an abbreviation, not an assumed inhabitant.
-/
abbrev EEPSpectralApproximation :=
  FiniteHermitianSpectralApproximation eepXi

/-- The completed intrinsic Euler function is not the zero function. -/
theorem eepXi_ne_zero_function :
    eepXi ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [eepXi] at h0

/--
A completed EEP spectral approximation forces every zero of `eepXi` onto the
critical line.
-/
theorem eepXi_critical_of_spectralApproximation
    (A : EEPSpectralApproximation) :
    ∀ s : ℂ, eepXi s = 0 → s.re = (1 / 2 : ℝ) := by
  intro s hs
  exact A.zero_re eepXi_ne_zero_function hs

/--
Constructing the source-derived finite Hermitian EEP spectral approximation
is sufficient for Mathlib's exact Riemann-hypothesis proposition.

No inhabitant of `EEPSpectralApproximation` is defined in this module.
-/
theorem riemannHypothesis_of_eepSpectralApproximation
    (A : EEPSpectralApproximation) :
    RiemannHypothesis :=
  riemannHypothesis_of_eepXi_critical
    (eepXi_critical_of_spectralApproximation A)

end Hat
end EEPRH
