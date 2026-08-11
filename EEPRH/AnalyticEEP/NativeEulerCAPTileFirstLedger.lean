import EEPRH.AnalyticEEP.NativeIntrinsicEulerCAPCurrent
import EEPRH.AnalyticEEP.NativeAnalyticEEPBoundaryFirewall
import EEPRH.AnalyticEEP.NativeEulerCAPClosingRoute

/-!
# The exact ledger of the tile-first Euler CAP current

This file performs the ledger calculation only after constructing the
inverse-limit CAP current.  It separates two scale laws that must not be
identified silently:

* the occurrence-derived CAP substitution has reciprocal geometric scales
  `etaReal` and `etaConjReal`; and
* the Euler--Mellin observation has the parameter-dependent scale
  `etaReal ^ (sigma - 1/2)`.

The first law is derived from the authenticated CAP occurrence table.  At a
closed outer boundary it leaves only the contracting CAP channel, which
strictly contracts.  The second law is the RH-strength analytic admission
law.  The theorems below make their precise relationship machine-checkable.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPTileFirstLedger

open scoped RealInnerProductSpace
open NativeAnalyticEEPBoundaryFirewall
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeEulerCAPClosingRoute
open NativeEulerCAPTileFirst
open NativeHatFrequencyModule
open NativeIntrinsicEulerCAPCurrent
open NativeParameterizedHierarchyTransfer
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeSplitMellinContinuation
open NativeXiHatOperator
open NativeXiMellinEnergy
open NativeXiMellinSelectionBoundary
open NativeRiemannReduction

noncomputable section

/-- Spectral realization of the two aggregate reciprocal CAP channels. -/
def intrinsicCAPSpectralCurrentAt
    (sigma tau : ℝ)
    (depth : ℕ) : CAPReciprocalCurrent :=
  ![
    spectralHatMultiplicationOperator
      (intrinsicCAPReciprocalAt sigma tau depth 0)
      xiOperatorTestState,
    spectralHatMultiplicationOperator
      (intrinsicCAPReciprocalAt sigma tau depth 1)
      xiOperatorTestState
  ]

/-- Real Hat scale multiplication commutes with spectral phase action. -/
theorem spectralHatMultiplication_phaseRealScale
    (scale : ℝ)
    (value : PhaseScalar) :
    spectralHatMultiplicationOperator
        (phaseRealScale scale * value) xiOperatorTestState =
      scale • spectralHatMultiplicationOperator
        value xiOperatorTestState := by
  apply spectralHat_ext <;>
    simp [spectralHatMultiplicationOperator,
      spectralHatMultiplicationLinear, spectralHatAction,
      phaseRealScale, realToPhaseHom_apply, phaseMk_mul] <;>
    module

/-- The spectral current refines by the occurrence-derived reciprocal map. -/
theorem intrinsicCAPSpectralCurrentAt_succ
    (sigma tau : ℝ)
    (depth : ℕ) :
    intrinsicCAPSpectralCurrentAt sigma tau (depth + 1) =
      reciprocalCAPSubstitution
        (intrinsicCAPSpectralCurrentAt sigma tau depth) := by
  rw [intrinsicCAPSpectralCurrentAt,
    intrinsicCAPReciprocalAt_succ]
  funext channel
  fin_cases channel
  · change
      spectralHatMultiplicationOperator
          (phaseRealScale etaReal *
            intrinsicCAPReciprocalAt sigma tau depth 0)
          xiOperatorTestState =
        etaReal • spectralHatMultiplicationOperator
          (intrinsicCAPReciprocalAt sigma tau depth 0)
          xiOperatorTestState
    exact spectralHatMultiplication_phaseRealScale _ _
  · change
      spectralHatMultiplicationOperator
          (phaseRealScale etaConjReal *
            intrinsicCAPReciprocalAt sigma tau depth 1)
          xiOperatorTestState =
        etaConjReal • spectralHatMultiplicationOperator
          (intrinsicCAPReciprocalAt sigma tau depth 1)
          xiOperatorTestState
    exact spectralHatMultiplication_phaseRealScale _ _

/-- At depth zero the expanding spectral CAP channel is the intrinsic Xi. -/
@[simp]
theorem intrinsicCAPSpectralCurrentAt_zero_expanding
    (sigma tau : ℝ) :
    expandingCAPComponent
        (intrinsicCAPSpectralCurrentAt sigma tau 0) =
      spectralHatMultiplicationOperator
        (nativeXiEEP sigma tau) xiOperatorTestState := by
  change spectralHatMultiplicationOperator
      (intrinsicCAPReciprocalAt sigma tau 0 0)
      xiOperatorTestState = _
  rw [show intrinsicCAPReciprocalAt sigma tau 0 0 =
      nativeXiEEP sigma tau by
    exact intrinsicCAPOuterBoundary_eq_nativeXiEEP sigma tau]

/-- At depth zero the contracting spectral CAP channel is the Mellin mode. -/
@[simp]
theorem intrinsicCAPSpectralCurrentAt_zero_contracting
    (sigma tau : ℝ) :
    contractingCAPComponent
        (intrinsicCAPSpectralCurrentAt sigma tau 0) =
      pairedMellinHatMode sigma tau := by
  change intrinsicCAPMellinMode sigma tau =
    pairedMellinHatMode sigma tau
  exact intrinsicCAPMellinMode_eq sigma tau

/-- CAP closure removes the expanding aggregate channel at an intrinsic zero. -/
theorem intrinsic_zero_annihilates_expandingCAP
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    expandingCAPComponent
        (intrinsicCAPSpectralCurrentAt sigma tau 0) = 0 := by
  rw [intrinsicCAPSpectralCurrentAt_zero_expanding, hzero,
    spectralHatMultiplicationOperator_zero]
  rfl

/-- The same zero retains a nonzero contracting Mellin channel. -/
theorem intrinsic_zero_preserves_contractingCAP
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    contractingCAPComponent
        (intrinsicCAPSpectralCurrentAt sigma tau 0) ≠ 0 := by
  rw [intrinsicCAPSpectralCurrentAt_zero_contracting]
  exact pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero hzero

/-- The occurrence-derived next layer is purely contracting at a zero. -/
theorem intrinsicCAPSpectralCurrentAt_one_of_zero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    intrinsicCAPSpectralCurrentAt sigma tau 1 =
      etaConjReal • intrinsicCAPSpectralCurrentAt sigma tau 0 := by
  rw [show 1 = 0 + 1 by omega,
    intrinsicCAPSpectralCurrentAt_succ]
  have hprojector :
      intrinsicCAPSpectralCurrentAt sigma tau 0 =
        contractingCAPProjector
          (intrinsicCAPSpectralCurrentAt sigma tau 0) := by
    funext channel
    fin_cases channel
    · simpa [contractingCAPProjector, expandingCAPComponent,
        contractingCAPComponent] using
        intrinsic_zero_annihilates_expandingCAP hzero
    · simp [contractingCAPProjector, contractingCAPComponent]
  rw [hprojector, reciprocalCAPSubstitution_contractingProjector]

/-- Positive energy of the two aggregate CAP channels at one depth. -/
def aggregateCAPEnergy
    (current : CAPReciprocalCurrent) : ℝ :=
  ‖expandingCAPComponent current‖ ^ 2 +
    ‖contractingCAPComponent current‖ ^ 2

/-- Exact positive-energy evolution under raw CAP substitution. -/
theorem aggregateCAPEnergy_reciprocalCAPSubstitution
    (current : CAPReciprocalCurrent) :
    aggregateCAPEnergy (reciprocalCAPSubstitution current) =
      etaReal ^ 2 * ‖expandingCAPComponent current‖ ^ 2 +
        etaConjReal ^ 2 * ‖contractingCAPComponent current‖ ^ 2 := by
  rw [aggregateCAPEnergy, reciprocalCAPSubstitution]
  simp [expandingCAPComponent, contractingCAPComponent,
    norm_smul, Real.norm_eq_abs,
    abs_of_pos etaReal_pos, abs_of_pos etaConjReal_pos]
  ring

/-- At a zero the raw positive CAP energy contracts by `etaConjReal²`. -/
theorem aggregateCAPEnergy_one_at_zero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0) :
    aggregateCAPEnergy (intrinsicCAPSpectralCurrentAt sigma tau 1) =
      etaConjReal ^ 2 *
        aggregateCAPEnergy (intrinsicCAPSpectralCurrentAt sigma tau 0) := by
  rw [intrinsicCAPSpectralCurrentAt_succ]
  rw [aggregateCAPEnergy_reciprocalCAPSubstitution]
  rw [intrinsic_zero_annihilates_expandingCAP hzero]
  rw [aggregateCAPEnergy,
    intrinsic_zero_annihilates_expandingCAP hzero]
  simp

/-! ## The remaining arithmetic normalization boundary -/

/--
The parameter-dependent Mellin transfer applied to the tile-derived mode is
contractive exactly when the real part is at most one half.  This is a direct
comparison theorem; no hierarchy serializer appears.
-/
theorem tileDerivedMellin_forward_contractive_iff
    (sigma tau : ℝ)
    (hzero : nativeXiEEP sigma tau = 0) :
    ‖spectralForwardHierarchyTransfer (sigma, tau)
        (intrinsicCAPMellinMode sigma tau)‖ ≤
        ‖intrinsicCAPMellinMode sigma tau‖ ↔
      sigma ≤ (1 / 2 : ℝ) := by
  rw [intrinsicCAPMellinMode_eq]
  exact norm_spectralForwardHierarchyTransfer_le_iff
    (sigma, tau)
    (pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero hzero)

/--
At a hypothetical zero strictly to the right of the critical line, the
parameter-weighted Euler--Mellin transfer cannot be the raw CAP contraction.
This pins down the exact missing intertwining theorem after the dependency
inversion.
-/
theorem weightedMellin_ne_rawCAP_at_right_zero
    {sigma tau : ℝ}
    (hzero : nativeXiEEP sigma tau = 0)
    (hsigma : (1 / 2 : ℝ) < sigma) :
    spectralForwardHierarchyTransfer (sigma, tau)
        (contractingCAPComponent
          (intrinsicCAPSpectralCurrentAt sigma tau 0)) ≠
      contractingCAPComponent
        (intrinsicCAPSpectralCurrentAt sigma tau 1) := by
  intro heq
  have hmode :
      contractingCAPComponent
          (intrinsicCAPSpectralCurrentAt sigma tau 0) ≠ 0 :=
    intrinsic_zero_preserves_contractingCAP hzero
  have hweightedNotLe :
      ¬ ‖spectralForwardHierarchyTransfer (sigma, tau)
            (contractingCAPComponent
              (intrinsicCAPSpectralCurrentAt sigma tau 0))‖ ≤
          ‖contractingCAPComponent
            (intrinsicCAPSpectralCurrentAt sigma tau 0)‖ := by
    rw [norm_spectralForwardHierarchyTransfer_le_iff
      (sigma, tau) hmode]
    linarith
  have hrawLe :
      ‖contractingCAPComponent
          (intrinsicCAPSpectralCurrentAt sigma tau 1)‖ ≤
        ‖contractingCAPComponent
          (intrinsicCAPSpectralCurrentAt sigma tau 0)‖ := by
    rw [intrinsicCAPSpectralCurrentAt_one_of_zero hzero]
    change
      ‖etaConjReal • intrinsicCAPSpectralCurrentAt sigma tau 0 1‖ ≤
        ‖intrinsicCAPSpectralCurrentAt sigma tau 0 1‖
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos etaConjReal_pos]
    have hnorm :
        0 ≤ ‖intrinsicCAPSpectralCurrentAt sigma tau 0 1‖ :=
      norm_nonneg _
    have heta : etaConjReal ≤ 1 :=
      (etaConjReal_lt_one_for_CAP).le
    nlinarith
  apply hweightedNotLe
  rw [heq]
  exact hrawLe

/--
Consequently, universal forward passivity for the completed tile-first Euler
current at all of its closed boundaries is exactly the native critical-line
law, not a consequence of the raw reciprocal CAP energy calculation alone.
-/
theorem tileFirst_forwardAdmission_iff_criticalLine :
    (∀ sigma tau : ℝ,
      nativeXiEEP sigma tau = 0 →
        ‖spectralForwardHierarchyTransfer (sigma, tau)
            (intrinsicCAPMellinMode sigma tau)‖ ≤
          ‖intrinsicCAPMellinMode sigma tau‖) ↔
      NativeXiCriticalLineLaw := by
  constructor
  · intro hadmission sigma tau hzero
    have hle : sigma ≤ (1 / 2 : ℝ) :=
      (tileDerivedMellin_forward_contractive_iff
        sigma tau hzero).mp (hadmission sigma tau hzero)
    have hreflectedZero :
        nativeXiEEP (reflectedSigma sigma) (-tau) = 0 := by
      rw [nativeXiEEP_reflection]
      exact hzero
    have hreflectedLe :
        reflectedSigma sigma ≤ (1 / 2 : ℝ) :=
      (tileDerivedMellin_forward_contractive_iff
        (reflectedSigma sigma) (-tau) hreflectedZero).mp
        (hadmission (reflectedSigma sigma) (-tau) hreflectedZero)
    change 1 - sigma ≤ (1 / 2 : ℝ) at hreflectedLe
    linarith
  · intro hcritical sigma tau hzero
    apply (tileDerivedMellin_forward_contractive_iff
      sigma tau hzero).mpr
    exact (hcritical sigma tau hzero).le

end

end NativeEulerCAPTileFirstLedger
end AnalyticEEP
end HatHull
end EEPRH
