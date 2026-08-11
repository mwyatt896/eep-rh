import EEPRH.AnalyticEEP.NativeXiMellinMarkedBoundaryLedger
import EEPRH.AnalyticEEP.NativeXiMellinSelectionBoundary

/-!
# Selection boundary for the marked Xi--Mellin mode

The genuine marked Xi--Mellin mode constructed in
`NativeXiMellinMarkedMode` is supported entirely at one-sided depth zero.
The native forward bilateral shift therefore moves the entire mode into the
explicit marked scale `-1` boundary channel.

This file proves the resulting sharp selection boundary:

* the retained one-sided compression of the forward transfer is identically
  zero, for every spectral point;
* hence any “passivity” test that discards the escaped boundary is vacuous;
* the escaped boundary is orthogonal and carries the complete incoming norm;
* retaining the boundary restores exactly the original hierarchy multiplier,
  so contractivity is precisely the centered left-half-plane condition.

Thus the marked carrier gives a nontrivial exact conservation ledger, but
not a new sign or arithmetic-selection theorem.  Throwing away the boundary
loses all information; keeping it recovers the already-known RH-strength
selection condition.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiMellinMarkedSelectionBoundary

open scoped Classical ENNReal lp RealInnerProductSpace
open NativeSpectralEulerHalfPlane
open NativeHatThetaChannelHilbert
open NativeSpectralHatCoupling
open NativeSpectralHatMarkedCompression
open NativeCriticalStripDependency
open NativeXiMellinEnergy
open NativeXiMellinMarkedMode
open NativeXiMellinMarkedBoundaryLedger
open NativeXiMellinSelectionBoundary
open NativeCompletedXiEEP

noncomputable section

/-! ## Exact localization in the escaped boundary -/

/--
The full parameter-weighted forward transfer of the marked mode is exactly
the escaped scale-`-1` boundary, multiplied by the hierarchy multiplier.
-/
theorem spectralForwardHierarchyTransfer_markedMode_eq_boundary
    (σ τ : ℝ) :
    spectralForwardHierarchyTransfer (σ, τ)
        (markedPairedMellinHatMode σ τ) =
      hierarchyMultiplier (σ, τ) •
        spectralMarkedBoundary
          (markedPairedMellinThetaMode σ τ) := by
  rw [spectralForwardHierarchyTransfer_apply]
  change
    hierarchyMultiplier (σ, τ) •
        coupledHatScaleShiftOperator
          (markedPairedMellinHatMode σ τ) =
      _
  rw [coupledHatScaleShift_markedPairedMellinHatMode]

/--
Compression discards the complete forward output of the depth-zero marked
mode.  This holds at every point and uses no zero condition.
-/
@[simp]
theorem compressed_spectralForwardHierarchyTransfer_markedMode
    (σ τ : ℝ) :
    spectralMarkedHalfspaceCompression
        (spectralForwardHierarchyTransfer (σ, τ)
          (markedPairedMellinHatMode σ τ)) =
      0 := by
  rw [
    spectralForwardHierarchyTransfer_markedMode_eq_boundary,
    map_smul,
    spectralMarkedHalfspaceCompression_boundary,
    smul_zero]

/--
The escaped boundary carries exactly the norm of the incoming marked Mellin
mode; no energy is destroyed by the bilateral shift.
-/
theorem norm_spectralMarkedBoundary_markedMode
    (σ τ : ℝ) :
    ‖spectralMarkedBoundary
        (markedPairedMellinThetaMode σ τ)‖ =
      ‖markedPairedMellinHatMode σ τ‖ := by
  rw [←
    coupledHatScaleShift_markedPairedMellinHatMode]
  rw [coupledHatScaleShiftOperator_apply,
    norm_coupledHatScaleShiftAction]

/-! ## The compressed test is vacuous -/

/--
Forward passivity tested only after marked compression.

This is deliberately named separately from the full bilateral selection
predicate: it ignores the escaped boundary channel.
-/
def NativeXiMarkedCompressedForwardSelection : Prop :=
  ∀ σ τ : ℝ,
    nativeXiEEP σ τ = 0 →
      ‖spectralMarkedHalfspaceCompression
          (spectralForwardHierarchyTransfer (σ, τ)
            (markedPairedMellinHatMode σ τ))‖ ≤
        ‖markedPairedMellinHatMode σ τ‖

/--
The compressed-forward selection predicate is unconditionally true.  It
cannot constrain zero location because its observed output is always zero.
-/
theorem nativeXiMarkedCompressedForwardSelection :
    NativeXiMarkedCompressedForwardSelection := by
  intro σ τ _hXi
  rw [compressed_spectralForwardHierarchyTransfer_markedMode]
  simp

/-- Logical normal form: compressed-forward selection carries no content. -/
theorem nativeXiMarkedCompressedForwardSelection_iff_true :
    NativeXiMarkedCompressedForwardSelection ↔ True :=
  ⟨fun _ => trivial,
    fun _ => nativeXiMarkedCompressedForwardSelection⟩

/-! ## Retaining the boundary restores the original half-plane test -/

/--
At a native Xi zero, full boundary-inclusive forward passivity is exactly
the centered left-half-plane condition.
-/
theorem norm_forward_markedMode_le_iff_leftHalfPlane
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    ‖spectralForwardHierarchyTransfer (σ, τ)
          (markedPairedMellinHatMode σ τ)‖ ≤
        ‖markedPairedMellinHatMode σ τ‖ ↔
      σ ≤ (1 / 2 : ℝ) := by
  exact
    norm_spectralForwardHierarchyTransfer_le_iff
      (σ, τ)
      (markedPairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero
        hXi)

/--
The same full passivity law expressed through the explicit escaped boundary.
Keeping the boundary does not create a new contraction: it recovers exactly
the hierarchy-multiplier condition.
-/
theorem norm_scaled_boundary_le_iff_leftHalfPlane
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    ‖hierarchyMultiplier (σ, τ) •
          spectralMarkedBoundary
            (markedPairedMellinThetaMode σ τ)‖ ≤
        ‖markedPairedMellinHatMode σ τ‖ ↔
      σ ≤ (1 / 2 : ℝ) := by
  rw [←
    spectralForwardHierarchyTransfer_markedMode_eq_boundary]
  exact
    norm_forward_markedMode_le_iff_leftHalfPlane hXi

/-! ## What reflected orientation contributes -/

/--
At a native Xi zero, the reflected reverse transfer on the same nonzero
marked mode supplies exactly the opposite, centered right-half-plane test.
This is the ordinary unitary multiplier law; no boundary term is involved in
this orientation.
-/
theorem norm_reflectedReverse_markedMode_le_iff_rightHalfPlane
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    ‖spectralReflectedReverseHierarchyTransfer (σ, τ)
          (markedPairedMellinHatMode σ τ)‖ ≤
        ‖markedPairedMellinHatMode σ τ‖ ↔
      (1 / 2 : ℝ) ≤ σ := by
  exact
    norm_spectralReflectedReverseHierarchyTransfer_le_iff
      (σ, τ)
      (markedPairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero
        hXi)

/--
If the forward escaped boundary is discarded but the reflected reverse
output is retained, the resulting two-part test selects only the right
half-plane, not the critical line.

This is the precise no-go statement for trying to obtain a nontrivial
selection law from compression plus reflected orientation alone.
-/
theorem compressedForward_and_reflectedReverse_iff_rightHalfPlane
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0) :
    (‖spectralMarkedHalfspaceCompression
          (spectralForwardHierarchyTransfer (σ, τ)
            (markedPairedMellinHatMode σ τ))‖ ≤
        ‖markedPairedMellinHatMode σ τ‖ ∧
      ‖spectralReflectedReverseHierarchyTransfer (σ, τ)
          (markedPairedMellinHatMode σ τ)‖ ≤
        ‖markedPairedMellinHatMode σ τ‖) ↔
      (1 / 2 : ℝ) ≤ σ := by
  rw [
    compressed_spectralForwardHierarchyTransfer_markedMode,
    norm_reflectedReverse_markedMode_le_iff_rightHalfPlane
      hXi]
  simp

end

end NativeXiMellinMarkedSelectionBoundary
end AnalyticEEP
end HatHull
end EEPRH
