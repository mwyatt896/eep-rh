import EEPRH.AnalyticEEP.NativeClassicalXiGlobalAgreement
import EEPRH.AnalyticEEP.NativeEulerDeterminantProfile

/-!
# Boundary between the current Euler determinant profile and native Xi

The current Euler-coupled determinant profile is an exact, strictly positive
product of local marked-scale block determinants.  The completed native Xi
function is a different global object.

This file proves that distinction at one exact normalization point.  At the
removed pole `s = 0`, the faithful native Xi norm is `1/2`, whereas the
current determinant profile is at least `1` everywhere.  Consequently the
present determinant profile cannot itself be the globally completed Xi
profile.

This rules out one concrete identification.  It does not rule out a different
EEP operator family whose normalized determinant is native Xi.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerDeterminantXiBoundary

open NativeSpectralEulerHalfPlane
open NativeEulerDeterminantProfile
open NativeCompletedXiEEP
open NativeClassicalXiGlobalAgreement
open NativeClassicalEulerAgreement
open ClassicalAnalyticLegalHierarchyState

noncomputable section

/-- The faithful real norm profile of the completed native Xi value. -/
def nativeXiNormProfile :
    SpectralPoint → ℝ :=
  fun point =>
    ‖nativeXiEEP point.1 point.2‖

/-- The pole-removed native Xi norm at the origin is exactly `1/2`. -/
theorem nativeXiNormProfile_zero :
    nativeXiNormProfile (0, 0) = (1 / 2 : ℝ) := by
  rw [nativeXiNormProfile,
    nativeXiEEP_eq_complexToNativePhase_eepXi]
  rw [show classicalSpectralPoint 0 0 = 0 by
    apply Complex.ext <;> simp [classicalSpectralPoint]]
  rw [EEPRH.Hat.eepXi_zero]
  norm_num [complexToNativePhase_apply, phaseNorm_eq]

/--
The existing everywhere-defined marked-scale determinant product is not the
faithful completed native Xi norm profile.
-/
theorem nativeEulerDeterminant_ne_nativeXiNormProfile :
    nativeEulerDeterminant ≠ nativeXiNormProfile := by
  intro heq
  have hpoint :=
    congrFun heq ((0, 0) : SpectralPoint)
  have hlower :=
    one_le_nativeEulerDeterminant ((0, 0) : SpectralPoint)
  rw [hpoint, nativeXiNormProfile_zero] at hlower
  norm_num at hlower

end

end NativeEulerDeterminantXiBoundary
end AnalyticEEP
end HatHull
end EEPRH
