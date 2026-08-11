import EEPRH.AnalyticEEP.NativeThetaMellinCAPCertificate
import EEPRH.AnalyticEEP.NativeCAPMellinFiniteBoundaryAudit

/-!
# Primitive normalized CAP routing audit

This module tests the direct primitive construction suggested by the complete
EEP interface:

1. take the surviving contracting component of the occurrence-derived CAP
   current;
2. apply one legal CAP substitution;
3. divide out the fixed geometric contraction so that normalized Hat
   refinement is lossless; and
4. apply the parameter-dependent theta--Mellin weight.

The first three steps return the source component exactly.  Consequently the
fourth step has energy multiplier `etaReal ^ (2 * (sigma - 1/2))`.  A
nonnegative residual CAP channel can complete it to the source energy exactly
on the forward half-plane and cannot do so at a strict-right-half zero.

Thus normalization of the authenticated CAP substitution does not supply the
missing selection theorem.  Any successful primitive construction must add a
new arithmetic routing identity; it cannot be obtained by reinterpreting the
existing raw CAP contraction as the parameter-weighted Mellin transfer.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePrimitiveThetaMellinCAPNoGo

open NativeCompletedXiEEP
open NativeEulerCAPClosingRoute
open NativeEulerCAPTileFirst
open NativeEulerCAPTileFirstLedger
open NativeHatFrequencyModule
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralHatCoupling
open NativeThetaMellinCAPCertificate
open NativeXiMellinSelectionBoundary

noncomputable section

/-- Remove the fixed conjugate-scale contraction from one CAP substitution. -/
def normalizedContractingCAPTransport
    (current : CAPReciprocalCurrent) : SpectralHatHilbert :=
  etaConjReal⁻¹ •
    contractingCAPComponent (reciprocalCAPSubstitution current)

/-- The normalized primitive CAP transport is exactly the identity channel. -/
@[simp]
theorem normalizedContractingCAPTransport_eq
    (current : CAPReciprocalCurrent) :
    normalizedContractingCAPTransport current =
      contractingCAPComponent current := by
  rw [normalizedContractingCAPTransport,
    contractingCAPComponent_substitution, smul_smul]
  rw [inv_mul_cancel₀ (ne_of_gt etaConjReal_pos), one_smul]

/-- On the intrinsic closed Euler current, normalized CAP transport returns the native Mellin mode. -/
theorem normalizedIntrinsicCAPTransport_eq_mellinMode
    (sigma tau : ℝ) :
    normalizedContractingCAPTransport
        (intrinsicCAPSpectralCurrentAt sigma tau 0) =
      intrinsicCAPMellinMode sigma tau := by
  rw [normalizedContractingCAPTransport_eq,
    intrinsicCAPSpectralCurrentAt_zero_contracting,
    intrinsicCAPMellinMode_eq]

/-- The direct primitive candidate is normalized CAP transport followed by the Mellin weight. -/
def primitiveWeightedCAPVisible
    (sigma tau : ℝ) : SpectralHatHilbert :=
  spectralForwardHierarchyTransfer (sigma, tau)
    (normalizedContractingCAPTransport
      (intrinsicCAPSpectralCurrentAt sigma tau 0))

/-- The direct primitive candidate is exactly the already-audited weighted Mellin channel. -/
theorem primitiveWeightedCAPVisible_eq
    (sigma tau : ℝ) :
    primitiveWeightedCAPVisible sigma tau =
      spectralForwardHierarchyTransfer (sigma, tau)
        (intrinsicCAPMellinMode sigma tau) := by
  rw [primitiveWeightedCAPVisible,
    normalizedIntrinsicCAPTransport_eq_mellinMode]

/-- Its exact visible energy is therefore the existing parameter-weighted energy. -/
theorem primitiveWeightedCAPVisible_energy
    (sigma tau : ℝ) :
    ‖primitiveWeightedCAPVisible sigma tau‖ ^ 2 =
      visibleMellinEnergy sigma tau := by
  rw [primitiveWeightedCAPVisible_eq]
  rfl

/-- At a closed zero, primitive normalized CAP routing is contractive exactly for `sigma <= 1/2`. -/
theorem primitiveWeightedCAPVisible_contractive_iff
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    ‖primitiveWeightedCAPVisible sigma tau‖ ≤
        ‖intrinsicCAPMellinMode sigma tau‖ ↔
      sigma ≤ (1 / 2 : ℝ) := by
  rw [primitiveWeightedCAPVisible_eq]
  exact tileDerivedMellin_forward_contractive_iff sigma tau hzero

/--
No family of nonnegative five-cell residual energies can turn the direct
primitive normalized CAP route into a lossless positive ledger at a
hypothetical strict-right-half zero.
-/
theorem no_primitivePositiveResidualLedger_at_right_zero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0)
    (hsigma : (1 / 2 : ℝ) < sigma) :
    ¬ ∃ residualCellEnergy : EulerCAPCellKind → ℝ,
        (∀ kind, 0 ≤ residualCellEnergy kind) ∧
        ‖primitiveWeightedCAPVisible sigma tau‖ ^ 2 +
            ∑ kind, residualCellEnergy kind =
          rootMellinEnergy sigma tau := by
  rintro ⟨residual, hnonnegative, hledger⟩
  have hsum : 0 ≤ ∑ kind, residual kind :=
    Finset.sum_nonneg fun kind _ => hnonnegative kind
  have hvisible :
      ‖intrinsicCAPMellinMode sigma tau‖ <
        ‖primitiveWeightedCAPVisible sigma tau‖ := by
    have hnotle :
        ¬ ‖primitiveWeightedCAPVisible sigma tau‖ ≤
          ‖intrinsicCAPMellinMode sigma tau‖ := by
      rw [primitiveWeightedCAPVisible_contractive_iff hzero]
      linarith
    exact lt_of_not_ge hnotle
  unfold rootMellinEnergy at hledger
  have hroot : 0 ≤ ‖intrinsicCAPMellinMode sigma tau‖ := norm_nonneg _
  have hvis : 0 ≤ ‖primitiveWeightedCAPVisible sigma tau‖ := norm_nonneg _
  nlinarith

end

end NativePrimitiveThetaMellinCAPNoGo
end AnalyticEEP
end HatHull
end EEPRH
