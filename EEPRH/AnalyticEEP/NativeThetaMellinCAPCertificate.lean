import EEPRH.AnalyticEEP.NativeGeneratedCompleteEEP

/-!
# Positive theta--Mellin CAP certificate boundary

This module states the exact five-cell positive certificate requested by the
complete EEP construction and audits its logical strength.  The certificate
is deliberately tied to the intrinsic generated Euler program: its visible
energy is the parameter-weighted Mellin transfer and its residual energy is
partitioned over the five native CAP cell kinds.

The reverse construction below uses the scalar norm deficit and is labelled
`diagnosticResidualCertificate`; it is not claimed to be a primitive
geometric construction.  Its purpose is to prove that existence of such a
positive certificate is exactly the missing forward inequality.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeThetaMellinCAPCertificate

open scoped BigOperators
open NativeCompletedXiEEP
open NativeEulerCAPTileFirst
open NativeGeneratedCompleteEEP
open NativeIntrinsicEulerCAPCurrent
open NativeRiemannReduction
open NativeSpectralEulerHalfPlane
open NativeXiMellinEnergy
open NativeXiMellinSelectionBoundary

noncomputable section

/-- The parameter-weighted visible energy of the intrinsic Euler Mellin mode. -/
def visibleMellinEnergy (sigma tau : ℝ) : ℝ :=
  ‖spectralForwardHierarchyTransfer (sigma, tau)
      (intrinsicCAPMellinMode sigma tau)‖ ^ 2

/-- The root energy before one parameter-weighted hierarchy step. -/
def rootMellinEnergy (sigma tau : ℝ) : ℝ :=
  ‖intrinsicCAPMellinMode sigma tau‖ ^ 2

/--
A positive five-cell CAP ledger for one closed intrinsic Euler current.
No critical-line statement occurs in the fields.  Every residual contribution
is attached to one of the native prime, Archimedean, pole, collar, or boundary
cells.
-/
structure ThetaMellinCAPCertificate (sigma tau : ℝ) where
  closed : nativeXiEEP sigma tau = 0
  residualCellEnergy : EulerCAPCellKind → ℝ
  residual_nonnegative :
    ∀ kind, 0 ≤ residualCellEnergy kind
  lossless :
    visibleMellinEnergy sigma tau +
        ∑ kind, residualCellEnergy kind =
      rootMellinEnergy sigma tau

/-- A positive certificate immediately supplies one-step forward completion. -/
theorem forwardAdmission_of_certificate
    {sigma tau : ℝ}
    (certificate : ThetaMellinCAPCertificate sigma tau) :
    ‖spectralForwardHierarchyTransfer (sigma, tau)
        (intrinsicCAPMellinMode sigma tau)‖ ≤
      ‖intrinsicCAPMellinMode sigma tau‖ := by
  have hresidual :
      0 ≤ ∑ kind, certificate.residualCellEnergy kind :=
    Finset.sum_nonneg fun kind _ =>
      certificate.residual_nonnegative kind
  have hvisible :
      0 ≤ ‖spectralForwardHierarchyTransfer (sigma, tau)
        (intrinsicCAPMellinMode sigma tau)‖ :=
    norm_nonneg _
  have hroot : 0 ≤ ‖intrinsicCAPMellinMode sigma tau‖ :=
    norm_nonneg _
  have hledger := certificate.lossless
  unfold visibleMellinEnergy rootMellinEnergy at hledger
  nlinarith

/-- Every positive certificate constructs the complete intrinsic EEP subtype. -/
def completeEEPStateOfCertificate
    {sigma tau : ℝ}
    (certificate : ThetaMellinCAPCertificate sigma tau) :
    IntrinsicEulerCompleteEEPState sigma tau := by
  have hmode : intrinsicCAPMellinMode sigma tau ≠ 0 := by
    rw [intrinsicCAPMellinMode_eq]
    exact pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero
      certificate.closed
  have hsigma : sigma ≤ (1 / 2 : ℝ) :=
    (norm_spectralForwardHierarchyTransfer_le_iff
      (sigma, tau) hmode).1
      (forwardAdmission_of_certificate certificate)
  exact intrinsicEulerCompleteEEPStateOfLeft sigma tau hsigma

/-! ## Diagnostic reverse construction -/

/-- Put a scalar norm deficit into the prime cell and zero in the other cells. -/
def diagnosticResidualCellEnergy
    (sigma tau : ℝ)
    (kind : EulerCAPCellKind) : ℝ :=
  if kind = primeCell then
    rootMellinEnergy sigma tau - visibleMellinEnergy sigma tau
  else 0

theorem diagnosticResidualCellEnergy_sum
    (sigma tau : ℝ) :
    ∑ kind, diagnosticResidualCellEnergy sigma tau kind =
      rootMellinEnergy sigma tau - visibleMellinEnergy sigma tau := by
  classical
  simp [diagnosticResidualCellEnergy]

/--
Diagnostic certificate obtained from a previously proved forward inequality.
This theorem must not be used as the primitive geometric construction: its
input is precisely the inequality the intended CAP ledger is meant to derive.
-/
def diagnosticResidualCertificate
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0)
    (hforward :
      ‖spectralForwardHierarchyTransfer (sigma, tau)
          (intrinsicCAPMellinMode sigma tau)‖ ≤
        ‖intrinsicCAPMellinMode sigma tau‖) :
    ThetaMellinCAPCertificate sigma tau where
  closed := hzero
  residualCellEnergy := diagnosticResidualCellEnergy sigma tau
  residual_nonnegative kind := by
    classical
    by_cases hkind : kind = primeCell
    · rw [diagnosticResidualCellEnergy, if_pos hkind]
      unfold rootMellinEnergy visibleMellinEnergy
      have hvisible :
          0 ≤ ‖spectralForwardHierarchyTransfer (sigma, tau)
            (intrinsicCAPMellinMode sigma tau)‖ := norm_nonneg _
      have hroot : 0 ≤ ‖intrinsicCAPMellinMode sigma tau‖ := norm_nonneg _
      nlinarith
    · rw [diagnosticResidualCellEnergy, if_neg hkind]
  lossless := by
    rw [diagnosticResidualCellEnergy_sum]
    ring

/-- At a closed boundary, positive five-cell certificates exist exactly on the forward half-plane. -/
theorem nonempty_thetaMellinCAPCertificate_iff
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    Nonempty (ThetaMellinCAPCertificate sigma tau) ↔
      sigma ≤ (1 / 2 : ℝ) := by
  constructor
  · rintro ⟨certificate⟩
    have hmode : intrinsicCAPMellinMode sigma tau ≠ 0 := by
      rw [intrinsicCAPMellinMode_eq]
      exact pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero hzero
    exact
      (norm_spectralForwardHierarchyTransfer_le_iff
        (sigma, tau) hmode).1
        (forwardAdmission_of_certificate certificate)
  · intro hsigma
    have hmode : intrinsicCAPMellinMode sigma tau ≠ 0 := by
      rw [intrinsicCAPMellinMode_eq]
      exact pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero hzero
    have hforward :
        ‖spectralForwardHierarchyTransfer (sigma, tau)
            (intrinsicCAPMellinMode sigma tau)‖ ≤
          ‖intrinsicCAPMellinMode sigma tau‖ :=
      (norm_spectralForwardHierarchyTransfer_le_iff
        (sigma, tau) hmode).2 hsigma
    exact ⟨diagnosticResidualCertificate hzero hforward⟩

/-- A positive certificate is impossible at a hypothetical strict-right-half zero. -/
theorem no_thetaMellinCAPCertificate_at_right_zero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0)
    (hsigma : (1 / 2 : ℝ) < sigma) :
    IsEmpty (ThetaMellinCAPCertificate sigma tau) := by
  constructor
  intro certificate
  have hle : sigma ≤ (1 / 2 : ℝ) :=
    (nonempty_thetaMellinCAPCertificate_iff hzero).1
      ⟨certificate⟩
  linarith

/-- Universal positive certificates have exactly the native critical-line strength. -/
theorem universal_thetaMellinCAPCertificate_iff_criticalLine :
    (∀ sigma tau : ℝ,
      nativeXiEEP sigma tau = 0 →
        Nonempty (ThetaMellinCAPCertificate sigma tau)) ↔
      NativeXiCriticalLineLaw := by
  constructor
  · intro hcert sigma tau hzero
    have hforward : sigma ≤ (1 / 2 : ℝ) :=
      (nonempty_thetaMellinCAPCertificate_iff hzero).1
        (hcert sigma tau hzero)
    have hreflectedZero :
        nativeXiEEP (NativeSplitMellinContinuation.reflectedSigma sigma)
          (-tau) = 0 := by
      rw [nativeXiEEP_reflection]
      exact hzero
    have hreflected :
        NativeSplitMellinContinuation.reflectedSigma sigma ≤
          (1 / 2 : ℝ) :=
      (nonempty_thetaMellinCAPCertificate_iff hreflectedZero).1
        (hcert _ _ hreflectedZero)
    change 1 - sigma ≤ (1 / 2 : ℝ) at hreflected
    linarith
  · intro hcritical sigma tau hzero
    exact
      (nonempty_thetaMellinCAPCertificate_iff hzero).2
        (hcritical sigma tau hzero).le

/-- Universal primitive certificates would finish the verified RH chain. -/
theorem riemannHypothesis_of_universal_thetaMellinCAPCertificate
    (hcert : ∀ sigma tau : ℝ,
      nativeXiEEP sigma tau = 0 →
        Nonempty (ThetaMellinCAPCertificate sigma tau)) :
    RiemannHypothesis := by
  exact riemannHypothesis_of_nativeXiCriticalLine
    (universal_thetaMellinCAPCertificate_iff_criticalLine.1 hcert)

end

end NativeThetaMellinCAPCertificate
end AnalyticEEP
end HatHull
end EEPRH
