import EEPRH.AnalyticEEP.NativeContinuousThetaThreeRoleAssembly
import EEPRH.AnalyticEEP.NativeContinuousThetaVisibility

/-!
# The exact generalized theta mode and its admission boundary

The primitive affine theta equation becomes a homogeneous, division-free
operator pencil after applying the native kernel gauge.  This file packages
that object as the correct generalized mode:

`L_K(Du) + alpha L_K(u) = 0`,

with nonzero gauge image.  Both lower and upper theta completions satisfy it
for every complex parameter.  At a centered Xi zero they additionally glue
into one bilateral CAP seam.

This proves the generalized mode exists.  It also proves why existence alone
cannot yield spectral reality: the same nonzero generalized mode exists for
nonreal parameters.  The remaining RH-strength statement must therefore be
an independently constructed positive symmetric/self-adjoint completion that
admits the *closed Xi-zero* mode, not merely the pointwise pencil equation.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaGeneralizedSpectralMode

open NativeDivisionFreeThetaCAPPencil
open NativeContinuousThetaVisibility
open NativeBilateralThetaCAPSeam
open NativeHedenmalmThetaGaugeCandidate
open NativeContinuousThetaBilateralSourcePort

noncomputable section

/-- A genuine generalized mode of the division-free theta pencil.  The gauge
visibility clause prevents the homogeneous equation from being satisfied
only because the state lies in the kernel of the gauge. -/
structure IsGeneralizedDivisionFreeThetaMode
    (alpha : ℂ) (state : ℝ → ℂ) : Prop where
  equation : ∀ x : ℝ,
    divisionFreeThetaPencilResidual alpha state x = 0
  visible : divisionFreeThetaGauge state ≠ 0

/-- The lower completion is a nonzero generalized mode for every complex
spectral parameter. -/
theorem lower_isGeneralizedDivisionFreeThetaMode (alpha : ℂ) :
    IsGeneralizedDivisionFreeThetaMode alpha
      (centeredThetaMode alpha) where
  equation := lowerMode_divisionFreeThetaPencil alpha
  visible := lowerMode_divisionFreeThetaGauge_ne_zero alpha

/-- The upper completion is the second generalized mode for every complex
spectral parameter. -/
theorem upper_isGeneralizedDivisionFreeThetaMode (alpha : ℂ) :
    IsGeneralizedDivisionFreeThetaMode alpha
      (centeredThetaUpperMode alpha) where
  equation := upperMode_divisionFreeThetaPencil alpha
  visible := upperMode_divisionFreeThetaGauge_ne_zero alpha

/-- Bilateral generalized mode with the additional global seam condition. -/
structure IsClosedBilateralGeneralizedThetaMode (alpha : ℂ) : Prop where
  lower : IsGeneralizedDivisionFreeThetaMode alpha
    (centeredThetaMode alpha)
  upper : IsGeneralizedDivisionFreeThetaMode alpha
    (centeredThetaUpperMode alpha)
  seam : ∀ x : ℝ,
    centeredThetaMode alpha x = centeredThetaUpperMode alpha x

/-- A centered Xi zero constructs the complete closed bilateral generalized
mode.  The zero premise is used only for the seam field. -/
theorem closedBilateralGeneralizedThetaMode_of_centeredXi
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    IsClosedBilateralGeneralizedThetaMode alpha where
  lower := lower_isGeneralizedDivisionFreeThetaMode alpha
  upper := upper_isGeneralizedDivisionFreeThetaMode alpha
  seam := by
    intro x
    have hseam :
        bilateralThetaSourceReturnSeam 0 alpha x = 0 :=
      bilateralThetaSourceReturnSeam_eq_zero_of_centeredXi
        0 alpha x hzero
    exact
      (bilateralThetaSourceReturnSeam_eq_zero_iff 0 alpha x).mp hseam

/-- The generalized equation by itself cannot force a real parameter: it
has a visible solution even at the explicitly nonreal parameter `I`. -/
theorem nonreal_generalizedMode_exists :
    IsGeneralizedDivisionFreeThetaMode Complex.I
        (centeredThetaMode Complex.I) ∧
      Complex.I.im ≠ 0 := by
  exact ⟨lower_isGeneralizedDivisionFreeThetaMode Complex.I, by norm_num⟩

/-- Consequently no theorem can infer parameter reality from the bare
generalized-mode predicate alone. -/
theorem not_every_generalizedDivisionFreeThetaMode_has_real_parameter :
    ¬ (∀ (alpha : ℂ) (state : ℝ → ℂ),
      IsGeneralizedDivisionFreeThetaMode alpha state → alpha.im = 0) := by
  intro hall
  have him := hall Complex.I (centeredThetaMode Complex.I)
    (lower_isGeneralizedDivisionFreeThetaMode Complex.I)
  norm_num at him

/-- Abstract interface of a genuinely positive generalized spectral domain.

The first field is only membership.  The second is the spectral-reality
theorem that a concrete symmetric/self-adjoint completion must prove.  The
two fields are deliberately separated so that admitting the explicit theta
mode does not silently include the desired conclusion in the admission
predicate. -/
structure PositiveGeneralizedSpectralDomain where
  admissible : ℂ → (ℝ → ℂ) → Prop
  spectral_reality : ∀ {alpha : ℂ} {state : ℝ → ℂ},
    admissible alpha state →
      IsGeneralizedDivisionFreeThetaMode alpha state →
        alpha.im = 0

/-- A positive domain admits the closed Xi-zero mode when it admits both
chiral representatives.  Seam closure itself is already unconditional under
the zero premise and therefore is not repeated inside this definition. -/
def AdmitsClosedXiModes
    (domain : PositiveGeneralizedSpectralDomain) : Prop :=
  ∀ alpha : ℂ,
    centeredXiEEP alpha = 0 →
      domain.admissible alpha (centeredThetaMode alpha) ∧
        domain.admissible alpha (centeredThetaUpperMode alpha)

/-- A positive generalized domain that independently admits every closed
Xi-zero mode forces the centered parameter to be real. -/
theorem centeredXi_im_eq_zero_of_positiveAdmission
    (domain : PositiveGeneralizedSpectralDomain)
    (hadmission : AdmitsClosedXiModes domain)
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    alpha.im = 0 :=
  domain.spectral_reality
    (hadmission alpha hzero).1
    (lower_isGeneralizedDivisionFreeThetaMode alpha)

/-- No positive spectral domain can admit every bare generalized mode.  The
explicit mode at `I` is the obstruction.  Thus a successful domain theorem
must use genuine global domain/boundary information. -/
theorem no_positiveDomain_admits_every_generalizedMode
    (domain : PositiveGeneralizedSpectralDomain) :
    ¬ (∀ (alpha : ℂ) (state : ℝ → ℂ),
      IsGeneralizedDivisionFreeThetaMode alpha state →
        domain.admissible alpha state) := by
  intro hall
  have hadmissible := hall Complex.I (centeredThetaMode Complex.I)
    (lower_isGeneralizedDivisionFreeThetaMode Complex.I)
  have him := domain.spectral_reality hadmissible
    (lower_isGeneralizedDivisionFreeThetaMode Complex.I)
  norm_num at him

end

end NativeContinuousThetaGeneralizedSpectralMode
end AnalyticEEP
end HatHull
end EEPRH
