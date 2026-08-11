import EEPRH.AnalyticEEP.NativeRiemannReduction
import EEPRH.AnalyticEEP.NativeEulerCAPClosingRoute

/-!
# The centered theta-gauge operator pencil

This module packages the exact operator-theoretic shape suggested by the
centered theta representation of Xi.  The centered spectral parameter
associated with the ordinary zeta coordinate `s = sigma + I * tau` is

`alpha(s) = tau + I * (1 / 2 - sigma)`.

Thus `alpha(s)` is real exactly on the critical line.  The theta-gauge
boundary-value equation has the abstract form

`L (D u) + alpha(s) • L u = 0`,

where `D` is the logarithmic scale generator and `L` is the theta gauge.
This file proves, without choosing coordinates, that a positive symmetric
realization of this pencil forces every nonzero eigenmode to have real
`alpha`, and therefore places every Xi zero on the critical line.

It also records the exact quotient obstruction.  An operator on the visible
gauge image satisfying `A (L u) = L (D u)` can exist only if `D` preserves
the kernel of `L`.  In the theta problem the gauge kernel is nontrivial, so a
CAP recovery map must select representatives compatibly with the scale
generator; quotienting alone is not sufficient.

The module does not postulate an inhabitant of the final positive pencil.
It isolates the concrete construction interface while keeping the RH-strength
field visible to the axiom audit.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCenteredThetaGaugePencil

open NativeCompletedXiEEP
open NativeRiemannReduction

noncomputable section

/-! ## Centering the classical parameter -/

/-- The centered spectral parameter corresponding to `sigma + I * tau`. -/
def centeredSpectralParameter (sigma tau : ℝ) : ℂ :=
  (tau : ℂ) + Complex.I * ((1 / 2 : ℝ) - sigma)

@[simp]
theorem centeredSpectralParameter_re (sigma tau : ℝ) :
    (centeredSpectralParameter sigma tau).re = tau := by
  simp [centeredSpectralParameter]

@[simp]
theorem centeredSpectralParameter_im (sigma tau : ℝ) :
    (centeredSpectralParameter sigma tau).im =
      (1 / 2 : ℝ) - sigma := by
  simp [centeredSpectralParameter]

/-- The centered parameter is real exactly on the critical line. -/
theorem centeredSpectralParameter_im_eq_zero_iff
    (sigma tau : ℝ) :
    (centeredSpectralParameter sigma tau).im = 0 ↔
      sigma = (1 / 2 : ℝ) := by
  rw [centeredSpectralParameter_im]
  constructor <;> intro h <;> linarith

/-- Equivalent conjugation-fixed formulation of critical centering. -/
theorem centeredSpectralParameter_star_eq_iff
    (sigma tau : ℝ) :
    starRingEnd ℂ (centeredSpectralParameter sigma tau) =
        centeredSpectralParameter sigma tau ↔
      sigma = (1 / 2 : ℝ) := by
  rw [Complex.ext_iff]
  simp [centeredSpectralParameter]
  constructor <;> intro h <;> linarith

/-! ## Abstract positive operator pencil -/

variable {Domain Carrier : Type*}
  [AddCommGroup Domain]
  [Module ℂ Domain]
  [NormedAddCommGroup Carrier]
  [InnerProductSpace ℂ Carrier]

/-- The centered theta-gauge eigenmode equation. -/
def IsCenteredPencilMode
    (gauge gaugedGenerator : Domain →ₗ[ℂ] Carrier)
    (alpha : ℂ)
    (mode : Domain) : Prop :=
  gaugedGenerator mode + alpha • gauge mode = 0

/-- Symmetry of the generalized pair `(gauge ∘ scaleGenerator, gauge)`. -/
def IsSymmetricCenteredPencil
    (gauge gaugedGenerator : Domain →ₗ[ℂ] Carrier) : Prop :=
  ∀ left right : Domain,
    inner ℂ (gaugedGenerator left) (gauge right) =
      inner ℂ (gauge left) (gaugedGenerator right)

/-- Rewrite the pencil equation as an eigenvalue relation in the gauge image. -/
theorem gauge_scale_eq_neg_smul_of_mode
    {gauge gaugedGenerator : Domain →ₗ[ℂ] Carrier}
    {alpha : ℂ}
    {mode : Domain}
    (hmode :
      IsCenteredPencilMode gauge gaugedGenerator alpha mode) :
    gaugedGenerator mode =
      (-alpha) • gauge mode := by
  unfold IsCenteredPencilMode at hmode
  simpa only [neg_smul] using
    eq_neg_of_add_eq_zero_left hmode

/--
A nonzero mode in a positive symmetric centered pencil has real spectral
parameter.  This is the Hilbert--Polya step in its minimal algebraic form.
-/
theorem spectralParameter_im_eq_zero_of_symmetric_mode
    {gauge gaugedGenerator : Domain →ₗ[ℂ] Carrier}
    {alpha : ℂ}
    {mode : Domain}
    (hsymmetric :
      IsSymmetricCenteredPencil gauge gaugedGenerator)
    (hmode :
      IsCenteredPencilMode gauge gaugedGenerator alpha mode)
    (hvisible : gauge mode ≠ 0) :
    alpha.im = 0 := by
  have hscale :=
    gauge_scale_eq_neg_smul_of_mode hmode
  have hinner := hsymmetric mode mode
  rw [hscale, inner_smul_left,
    inner_smul_right,
    inner_self_eq_norm_sq_to_K] at hinner
  have hnormReal : ‖gauge mode‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hvisible
  have hnormComplex :
      ((‖gauge mode‖ : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2
      (Complex.ofReal_ne_zero.mpr hnormReal)
  have hcoefficient :
      starRingEnd ℂ (-alpha) = -alpha :=
    mul_right_cancel₀ hnormComplex hinner
  have himag := congrArg Complex.im hcoefficient
  simp at himag
  linarith

/-! ## The exact CAP/theta completion interface -/

/--
A complete centered theta/CAP pencil.

The first four fields construct modes from the intrinsic Euler boundary.  The
last field is the substantive positive metric statement: the same gauge and
scale generator are symmetric in the declared Hilbert structure.
-/
structure CenteredThetaCAPPencil where
  Domain : Type*
  addCommGroup : AddCommGroup Domain
  module : Module ℂ Domain
  Carrier : Type*
  normedAddCommGroup : NormedAddCommGroup Carrier
  innerProductSpace : InnerProductSpace ℂ Carrier
  gauge : Domain →ₗ[ℂ] Carrier
  gaugedGenerator : Domain →ₗ[ℂ] Carrier
  mode : ℝ → ℝ → Domain
  mode_equation :
    ∀ sigma tau : ℝ,
      nativeXiEEP sigma tau = 0 →
        IsCenteredPencilMode gauge gaugedGenerator
          (centeredSpectralParameter sigma tau)
          (mode sigma tau)
  visible_nonzero :
    ∀ sigma tau : ℝ,
      nativeXiEEP sigma tau = 0 →
        gauge (mode sigma tau) ≠ 0
  symmetric :
    @IsSymmetricCenteredPencil Domain Carrier
      addCommGroup module normedAddCommGroup innerProductSpace
      gauge gaugedGenerator

attribute [instance]
  CenteredThetaCAPPencil.addCommGroup
  CenteredThetaCAPPencil.module
  CenteredThetaCAPPencil.normedAddCommGroup
  CenteredThetaCAPPencil.innerProductSpace

/-- A complete centered theta/CAP pencil forces the native critical-line law. -/
theorem CenteredThetaCAPPencil.nativeXiCriticalLine
    (pencil : CenteredThetaCAPPencil) :
    NativeXiCriticalLineLaw := by
  intro sigma tau hzero
  have himag :
      (centeredSpectralParameter sigma tau).im = 0 :=
    spectralParameter_im_eq_zero_of_symmetric_mode
      pencil.symmetric
      (pencil.mode_equation sigma tau hzero)
      (pencil.visible_nonzero sigma tau hzero)
  exact
    (centeredSpectralParameter_im_eq_zero_iff
      sigma tau).mp himag

/-- A complete centered theta/CAP pencil proves Mathlib's exact RH statement. -/
theorem CenteredThetaCAPPencil.riemannHypothesis
    (pencil : CenteredThetaCAPPencil) :
    RiemannHypothesis :=
  riemannHypothesis_of_nativeXiCriticalLine
    pencil.nativeXiCriticalLine

/-! ## Why the gauge quotient does not automatically carry the generator -/

variable {Visible : Type*}
  [NormedAddCommGroup Visible]
  [NormedSpace ℂ Visible]

/-- A visible operator through which the scale generator genuinely descends. -/
structure GaugeDescendedScaleOperator
    (gauge : Carrier →L[ℂ] Visible)
    (scaleGenerator : Carrier →L[ℂ] Carrier) where
  visibleOperator : Visible →L[ℂ] Visible
  intertwines :
    visibleOperator.comp gauge =
      gauge.comp scaleGenerator

/-- Descent forces the scale generator to preserve the gauge kernel. -/
theorem kernel_invariant_of_gaugeDescendedScaleOperator
    {gauge : Carrier →L[ℂ] Visible}
    {scaleGenerator : Carrier →L[ℂ] Carrier}
    (descent :
      GaugeDescendedScaleOperator gauge scaleGenerator)
    {hidden : Carrier}
    (hhidden : gauge hidden = 0) :
    gauge (scaleGenerator hidden) = 0 := by
  have hintertwines :=
    congrArg (fun operator => operator hidden)
      descent.intertwines
  simpa [hhidden] using hintertwines.symm

/--
If one gauge-kernel direction is moved visibly by the scale generator, no
operator on the quotient/image can realize the required evolution.
-/
theorem no_gaugeDescendedScaleOperator_of_kernel_escape
    {gauge : Carrier →L[ℂ] Visible}
    {scaleGenerator : Carrier →L[ℂ] Carrier}
    {hidden : Carrier}
    (hhidden : gauge hidden = 0)
    (hescape : gauge (scaleGenerator hidden) ≠ 0) :
    ¬ Nonempty
      (GaugeDescendedScaleOperator gauge scaleGenerator) := by
  rintro ⟨descent⟩
  exact hescape
    (kernel_invariant_of_gaugeDescendedScaleOperator
      descent hhidden)

end

end NativeCenteredThetaGaugePencil
end AnalyticEEP
end HatHull
end EEPRH
