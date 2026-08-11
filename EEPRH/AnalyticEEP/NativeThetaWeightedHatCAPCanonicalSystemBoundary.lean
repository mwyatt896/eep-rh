import EEPRH.AnalyticEEP.NativeCenteredThetaKernelRegularity
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceAwareEndpointAdmission

/-!
# The theta-weighted Hat/CAP canonical-system boundary

The finite marked Hat/CAP packets carry a fixed, parameter-independent
unitary hierarchy transport.  A natural next canonical-system attempt is to
weight their positive energy by the strictly positive centered theta kernel
`K(x)`.

This file performs that construction exactly.  It proves:

* the theta-weighted energy is strictly positive on every nonzero full
  source-aware Hat/CAP state;
* the fixed hierarchy transport preserves the complete multichannel state,
  and changes theta energy only through the external kernel weight;
* at one fixed logarithmic cut, the same positive weight multiplies packet
  and endpoint energy and therefore cancels from their relative leakage;
* consequently universal theta-weighted endpoint admission is still
  equivalent to the native critical-line law.

Thus a positive scalar theta density is a valid parameter-independent
Hamiltonian weight, but it is not yet the missing canonical Hamiltonian.  A
successful construction must contain a nontrivial cross-scale/cross-role
positive connection; multiplying the existing endpoint calculation by
`K(x)` cannot create spectral selection.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeThetaWeightedHatCAPCanonicalSystemBoundary

open Filter
open NativeCenteredThetaKernelRegularity
open NativeHedenmalmThetaGaugeCandidate
open NativeProfileFaithfulHatThetaScaleMemoryUnitary
open NativeProfileFaithfulHatThetaSourceMemoryHilbert
open NativeProfileFaithfulHatThetaSourceAwareScaleUnitary
open NativeProfileFaithfulHatThetaSourceAwareMarkedSynthesis
open NativeProfileFaithfulHatThetaSourceAwareMarkedCayleyPackets
open NativeProfileFaithfulHatThetaSourceAwareEndpointEnergy
open NativeProfileFaithfulHatThetaSourceAwareEndpointAdmission
open NativeProfileFaithfulHatThetaSourceAwareCanonicalTransfer
open NativeFullScaleEulerThetaPencil
open NativeCompletedXiEEP
open NativeCenteredThetaGaugePencil
open NativeRiemannReduction

noncomputable section

/-! ## A fixed positive theta energy -/

/-- The parameter-independent positive theta energy on the complete local
source-aware Hat/CAP carrier.  No spectral parameter and no Xi zero occurs in
this definition. -/
def thetaWeightedLocalEnergy
    {E : Type*} [Norm E]
    (x : ℝ) (state : E) : ℝ :=
  centeredThetaLogKernel x * ‖state‖ ^ 2

/-- Theta-weighted energy is nonnegative. -/
theorem thetaWeightedLocalEnergy_nonneg
    {E : Type*} [Norm E]
    (x : ℝ) (state : E) :
    0 ≤ thetaWeightedLocalEnergy x state := by
  exact mul_nonneg (centeredThetaLogKernel_pos x).le (sq_nonneg _)

/-- Theta-weighted energy is strictly positive on every nonzero complete
local carrier. -/
theorem thetaWeightedLocalEnergy_pos
    {E : Type*} [NormedAddGroup E]
    (x : ℝ) {state : E} (hstate : state ≠ 0) :
    0 < thetaWeightedLocalEnergy x state := by
  exact mul_pos (centeredThetaLogKernel_pos x)
    (sq_pos_of_pos (norm_pos_iff.mpr hstate))

/-- The fixed Hat hierarchy unitary preserves every multichannel local norm,
so the theta weights are the only change between two logarithmic cuts.  The
cross-multiplied statement avoids choosing a quotient coordinate. -/
theorem thetaWeightedLocalEnergy_scale_balance
    (x y : ℝ) (state : SourceAwareLocalCarrier) :
    centeredThetaLogKernel x *
        thetaWeightedLocalEnergy y
          (thetaProfileScaleMemoryUnitary 0 state) =
      centeredThetaLogKernel y *
        thetaWeightedLocalEnergy x state := by
  rw [thetaWeightedLocalEnergy, thetaWeightedLocalEnergy,
    (thetaProfileScaleMemoryUnitary 0).norm_map]
  ring

/-! ## The weighted endpoint calculation -/

/-- Relative endpoint leakage measured in the fixed positive theta energy at
one logarithmic cut. -/
def thetaWeightedRelativeEndpointEnergy
    (x : ℝ) (phase : ℂ) (base : SourceAwareLocalCarrier)
    (length : ℕ) : ℝ :=
  thetaWeightedLocalEnergy x
      (sourceAwareMarkedEndpointResidual phase base length) /
    thetaWeightedLocalEnergy x
      (sourceAwareMarkedCayleyPacket phase base (length + 1))

/-- A positive scalar theta weight cancels exactly from the normalized
endpoint calculation.  This is the decisive finite canonical-system audit. -/
theorem thetaWeightedRelativeEndpointEnergy_eq_unweighted
    (x : ℝ) (phase : ℂ) {base : SourceAwareLocalCarrier}
    (hbase : base ≠ 0) (length : ℕ) :
    thetaWeightedRelativeEndpointEnergy x phase base length =
      sourceAwareMarkedRelativeEndpointEnergy phase base length := by
  have hk : centeredThetaLogKernel x ≠ 0 :=
    (centeredThetaLogKernel_pos x).ne'
  have hpacket :
      sourceAwareMarkedCayleyPacket phase base (length + 1) ≠ 0 :=
    sourceAwareMarkedCayleyPacket_ne_zero phase hbase length
  have hden :
      ‖sourceAwareMarkedCayleyPacket phase base (length + 1)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hpacket)
  unfold thetaWeightedRelativeEndpointEnergy thetaWeightedLocalEnergy
    sourceAwareMarkedRelativeEndpointEnergy
  field_simp

/-- Theta-weighted endpoint admission at a fixed logarithmic cut. -/
def ThetaWeightedEndpointAdmission
    (x : ℝ) (phase : ℂ) (base : SourceAwareLocalCarrier) : Prop :=
  Tendsto (thetaWeightedRelativeEndpointEnergy x phase base)
    atTop (nhds 0)

/-- Fixed-cut theta-weighted admission is exactly the already proved
unweighted endpoint admission. -/
theorem thetaWeightedEndpointAdmission_iff_endpointAdmission
    (x : ℝ) (phase : ℂ) {base : SourceAwareLocalCarrier}
    (hbase : base ≠ 0) :
    ThetaWeightedEndpointAdmission x phase base ↔
      SourceAwareMarkedEndpointAdmission phase base := by
  constructor <;> intro h
  · have henergy :
        Tendsto (sourceAwareMarkedRelativeEndpointEnergy phase base)
          atTop (nhds 0) :=
      h.congr'
        (Filter.Eventually.of_forall fun length =>
          thetaWeightedRelativeEndpointEnergy_eq_unweighted
            x phase hbase length)
    have hsqrt :=
      Real.continuous_sqrt.continuousAt.tendsto.comp henergy
    change Tendsto (sourceAwareMarkedRelativeEndpointNorm phase base)
      atTop (nhds 0)
    simpa only [Real.sqrt_zero] using
      hsqrt.congr'
        (Filter.Eventually.of_forall fun length =>
          (sourceAwareMarkedRelativeEndpointNorm_eq_sqrt_energy
            phase base length).symm)
  · have hphase : ‖phase‖ = 1 :=
      norm_phase_eq_one_of_endpointAdmission phase hbase h
    have henergy :=
      sourceAwareMarkedRelativeEndpointEnergy_tendsto_zero
        phase base hphase hbase
    exact henergy.congr'
      (Filter.Eventually.of_forall fun length =>
        (thetaWeightedRelativeEndpointEnergy_eq_unweighted
          x phase hbase length).symm)

/-- Exact finite characterization: adding the positive theta weight does not
alter the unit-circle selection boundary. -/
theorem thetaWeightedEndpointAdmission_iff_norm_phase_eq_one
    (x : ℝ) (phase : ℂ) {base : SourceAwareLocalCarrier}
    (hbase : base ≠ 0) :
    ThetaWeightedEndpointAdmission x phase base ↔ ‖phase‖ = 1 := by
  rw [thetaWeightedEndpointAdmission_iff_endpointAdmission x phase hbase,
    endpointAdmission_iff_norm_phase_eq_one phase hbase]

/-- For the canonical inverse-Cayley phase, theta-weighted endpoint
admission is exactly reality of the centered spectral parameter. -/
theorem canonical_thetaWeightedEndpointAdmission_iff_im_eq_zero
    (x : ℝ) (alpha : ℂ) {base : SourceAwareLocalCarrier}
    (hbase : base ≠ 0) :
    ThetaWeightedEndpointAdmission x
        (sourceAwareCayleyPhase alpha) base ↔
      alpha.im = 0 := by
  rw [thetaWeightedEndpointAdmission_iff_endpointAdmission
      x (sourceAwareCayleyPhase alpha) hbase,
    canonical_endpointAdmission_iff_im_eq_zero alpha hbase]

/-! ## Exact universal boundary -/

/-- Universal theta-weighted endpoint admission for the canonical centered
parameter at every native Xi zero. -/
def EveryNativeXiZeroHasThetaWeightedEndpointAdmission : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      ∃ x : ℝ, ∃ base : SourceAwareLocalCarrier,
        base ≠ 0 ∧
          ThetaWeightedEndpointAdmission x
            (sourceAwareCayleyPhase
              (centeredSpectralParameter sigma tau)) base

/-- Universal theta-weighted endpoint admission forces the native
critical-line law. -/
theorem nativeXiCriticalLine_of_thetaWeightedEndpointAdmission
    (hadmission : EveryNativeXiZeroHasThetaWeightedEndpointAdmission) :
    NativeXiCriticalLineLaw := by
  intro sigma tau hzero
  rcases hadmission sigma tau hzero with ⟨x, base, hbase, hweighted⟩
  apply (centeredSpectralParameter_im_eq_zero_iff sigma tau).mp
  exact (canonical_thetaWeightedEndpointAdmission_iff_im_eq_zero
    x (centeredSpectralParameter sigma tau) hbase).mp hweighted

/-- Conversely, the native critical-line law gives the weighted endpoint
admission using the already constructed nonzero canonical theta carrier. -/
theorem thetaWeightedEndpointAdmission_of_nativeXiCriticalLine
    (hcritical : NativeXiCriticalLineLaw) :
    EveryNativeXiZeroHasThetaWeightedEndpointAdmission := by
  have hunweighted :
      EveryNativeXiZeroHasSourceAwareMarkedEndpointAdmission :=
    sourceAwareMarkedEndpointAdmission_of_nativeXiCriticalLine hcritical
  intro sigma tau hzero
  rcases hunweighted sigma tau hzero with ⟨base, hbase, hadmission⟩
  refine ⟨0, base, hbase, ?_⟩
  exact (thetaWeightedEndpointAdmission_iff_endpointAdmission
    0 (sourceAwareCayleyPhase
      (centeredSpectralParameter sigma tau)) hbase).mpr hadmission

/-- The completed audit: a fixed positive scalar theta weighting does not
weaken the missing theorem.  Universal admission remains equivalent to the
native critical-line law itself. -/
theorem everyNativeXiZero_thetaWeightedAdmission_iff_criticalLine :
    EveryNativeXiZeroHasThetaWeightedEndpointAdmission ↔
      NativeXiCriticalLineLaw := by
  exact ⟨nativeXiCriticalLine_of_thetaWeightedEndpointAdmission,
    thetaWeightedEndpointAdmission_of_nativeXiCriticalLine⟩

/-- Conditional endpoint into Mathlib's exact RH statement.  The theorem
contains no hidden inhabitant of the universal admission predicate. -/
theorem riemannHypothesis_of_thetaWeightedEndpointAdmission
    (hadmission : EveryNativeXiZeroHasThetaWeightedEndpointAdmission) :
    RiemannHypothesis :=
  riemannHypothesis_of_nativeXiCriticalLine
    (nativeXiCriticalLine_of_thetaWeightedEndpointAdmission hadmission)

end

end NativeThetaWeightedHatCAPCanonicalSystemBoundary
end AnalyticEEP
end HatHull
end EEPRH
