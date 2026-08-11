import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceAwareEndpointEnergy
import EEPRH.AnalyticEEP.NativeFullScaleEulerThetaPencil

/-!
# Endpoint admission for source-aware marked Cayley packets

This file separates the geometric finite-packet calculation from the
spectral conclusion.  For any unitary transport, a sequence whose relative
eigenphase defect tends to zero can only approximate a scalar on the unit
circle.  Applying that general fact to the exact two-collar residual of the
marked Hat packets proves that endpoint admission forces the inverse-Cayley
phase to have unit modulus, and hence forces the centered parameter to be
real.

No Xi-zero admission statement is assumed or hidden in the definitions.
The final predicate records exactly the remaining bridge: a canonical Xi
zero must produce the already-constructed marked endpoint admission.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaSourceAwareEndpointAdmission

open Filter
open NativeProfileFaithfulHatThetaSourceAwareScaleUnitary
open NativeProfileFaithfulHatThetaSourceAwareMarkedSynthesis
open NativeProfileFaithfulHatThetaSourceAwareMarkedCayleyPackets
open NativeProfileFaithfulHatThetaSourceAwareCanonicalTransfer
open NativeProfileFaithfulHatThetaSourceAwareEndpointEnergy
open NativeProfileFaithfulHatThetaSynthesis
open NativeProfileFaithfulHatThetaSourceMemoryHilbert
open NativeHedenmalmThetaGaugeCandidate
open NativeFullScaleEulerThetaPencil
open NativeCompletedXiEEP
open NativeCenteredThetaGaugePencil
open NativeRiemannReduction

noncomputable section

/-- Relative norm (rather than squared-energy) defect of one finite marked
packet. -/
def sourceAwareMarkedRelativeEndpointNorm
    (phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ) : ℝ :=
  ‖sourceAwareMarkedEndpointResidual phase base length‖ /
    ‖sourceAwareMarkedCayleyPacket phase base (length + 1)‖

/-- The norm ratio is exactly the nonnegative square root of the positive
endpoint-energy ratio.  This is the bridge between the finite Pythagorean
calculation and the Weyl-sequence formulation. -/
theorem sourceAwareMarkedRelativeEndpointNorm_eq_sqrt_energy
    (phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ) :
    sourceAwareMarkedRelativeEndpointNorm phase base length =
      Real.sqrt
        (sourceAwareMarkedRelativeEndpointEnergy phase base length) := by
  let numerator := ‖sourceAwareMarkedEndpointResidual phase base length‖
  let denominator :=
    ‖sourceAwareMarkedCayleyPacket phase base (length + 1)‖
  have hnonneg : 0 ≤ numerator / denominator :=
    div_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [sourceAwareMarkedRelativeEndpointNorm,
    sourceAwareMarkedRelativeEndpointEnergy]
  change numerator / denominator =
    Real.sqrt (numerator ^ 2 / denominator ^ 2)
  rw [← div_pow]
  exact (Real.sqrt_sq hnonneg).symm

/-- A nonzero local seed gives a nonzero marked packet at every positive
length. -/
theorem sourceAwareMarkedCayleyPacket_ne_zero
    (phase : ℂ) {base : SourceAwareLocalCarrier} (hbase : base ≠ 0)
    (length : ℕ) :
    sourceAwareMarkedCayleyPacket phase base (length + 1) ≠ 0 := by
  intro hzero
  have henergy :=
    norm_sq_sourceAwareMarkedCayleyPacket phase base (length + 1)
  rw [hzero, norm_zero] at henergy
  norm_num at henergy
  have hmem : 0 ∈ Finset.range (length + 1) := by simp
  have hle :
      ‖sourceAwareCayleyCoefficient phase base 0‖ ^ 2 ≤
        ∑ depth ∈ Finset.range (length + 1),
          ‖sourceAwareCayleyCoefficient phase base depth‖ ^ 2 := by
    exact Finset.single_le_sum
      (fun depth hdepth => sq_nonneg
        ‖sourceAwareCayleyCoefficient phase base depth‖)
      hmem
  rw [← henergy] at hle
  simp only [sourceAwareCayleyCoefficient_zero] at hle
  have hnorm : 0 < ‖base‖ := norm_pos_iff.mpr hbase
  nlinarith [sq_nonneg ‖base‖]

/-- Reverse-triangle lower bound for the relative defect of any unitary
eigenphase packet.  This is the non-circular spectral test: approximate
unitary transport itself forces the scalar phase toward the unit circle. -/
theorem unitary_relative_defect_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (unitary : E ≃ₗᵢ[ℂ] E) (phase : ℂ) {state : E}
    (hstate : state ≠ 0) :
    |1 - ‖phase‖| ≤ ‖unitary state - phase • state‖ / ‖state‖ := by
  have hnorm : 0 < ‖state‖ := norm_pos_iff.mpr hstate
  have hreverse := abs_norm_sub_norm_le (unitary state) (phase • state)
  rw [unitary.norm_map, norm_smul] at hreverse
  have hfactor :
      |‖state‖ - ‖phase‖ * ‖state‖| =
        |1 - ‖phase‖| * ‖state‖ := by
    rw [show ‖state‖ - ‖phase‖ * ‖state‖ =
        (1 - ‖phase‖) * ‖state‖ by ring,
      abs_mul, abs_of_nonneg (norm_nonneg state)]
  rw [hfactor] at hreverse
  have hdiv := div_le_div_of_nonneg_right hreverse (le_of_lt hnorm)
  simpa [hnorm.ne'] using hdiv

/-- The exact two-collar formula is the actual unitary defect of the finite
marked packet. -/
theorem sourceAwareMarkedEndpointResidual_eq_unitary_defect
    (phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ) :
    sourceAwareMarkedEndpointResidual phase base length =
      thetaSourceAwareScaleUnitary
          (sourceAwareMarkedCayleyPacket phase base (length + 1)) -
        phase • sourceAwareMarkedCayleyPacket phase base (length + 1) := by
  exact
    (thetaSourceAwareScaleUnitary_packet_residual phase base length).symm

/-- Every finite marked packet obeys the universal lower bound: its
normalized endpoint leakage cannot be smaller than the distance of the
requested phase from the unit circle. -/
theorem abs_one_sub_norm_phase_le_relativeEndpointNorm
    (phase : ℂ) {base : SourceAwareLocalCarrier} (hbase : base ≠ 0)
    (length : ℕ) :
    |1 - ‖phase‖| ≤
      sourceAwareMarkedRelativeEndpointNorm phase base length := by
  rw [sourceAwareMarkedRelativeEndpointNorm,
    sourceAwareMarkedEndpointResidual_eq_unitary_defect]
  exact unitary_relative_defect_lower_bound
    thetaSourceAwareScaleUnitary phase
    (sourceAwareMarkedCayleyPacket_ne_zero phase hbase length)

/-- Endpoint admission means that the two exposed collars become negligible
relative to the complete multichannel packet. -/
def SourceAwareMarkedEndpointAdmission
    (phase : ℂ) (base : SourceAwareLocalCarrier) : Prop :=
  Tendsto (sourceAwareMarkedRelativeEndpointNorm phase base)
    atTop (nhds 0)

/-- Unit-modulus transport is sufficient for endpoint admission: the packet
bulk grows while its two exposed collars retain constant total energy. -/
theorem endpointAdmission_of_norm_phase_eq_one
    (phase : ℂ) {base : SourceAwareLocalCarrier} (hbase : base ≠ 0)
    (hphase : ‖phase‖ = 1) :
    SourceAwareMarkedEndpointAdmission phase base := by
  change Tendsto (sourceAwareMarkedRelativeEndpointNorm phase base)
    atTop (nhds 0)
  have henergy :=
    sourceAwareMarkedRelativeEndpointEnergy_tendsto_zero
      phase base hphase hbase
  have hsqrt :=
    Real.continuous_sqrt.continuousAt.tendsto.comp henergy
  simpa only [Real.sqrt_zero] using
    hsqrt.congr'
      (Filter.Eventually.of_forall fun length =>
        (sourceAwareMarkedRelativeEndpointNorm_eq_sqrt_energy
          phase base length).symm)

/-- A nonzero admitted packet can only carry a unit-modulus phase. -/
theorem norm_phase_eq_one_of_endpointAdmission
    (phase : ℂ) {base : SourceAwareLocalCarrier} (hbase : base ≠ 0)
    (hadmission : SourceAwareMarkedEndpointAdmission phase base) :
    ‖phase‖ = 1 := by
  have hle : |1 - ‖phase‖| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hadmission
      (fun length =>
        abs_one_sub_norm_phase_le_relativeEndpointNorm
          phase hbase length)
  have hzero : |1 - ‖phase‖| = 0 :=
    le_antisymm hle (abs_nonneg _)
  have hzero' : |‖phase‖ - 1| = 0 := by
    rw [abs_sub_comm]
    exact hzero
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero')

/-- Exact characterization of the cutoff construction.  A nonzero marked
packet has vanishing relative endpoint collars exactly for unit-modulus
transfer phase. -/
theorem endpointAdmission_iff_norm_phase_eq_one
    (phase : ℂ) {base : SourceAwareLocalCarrier} (hbase : base ≠ 0) :
    SourceAwareMarkedEndpointAdmission phase base ↔ ‖phase‖ = 1 := by
  constructor
  · exact norm_phase_eq_one_of_endpointAdmission phase hbase
  · exact endpointAdmission_of_norm_phase_eq_one phase hbase

/-- Unit modulus of the inverse-Cayley phase is exactly reality of the
centered spectral parameter (away from the projective pole). -/
theorem im_eq_zero_of_norm_sourceAwareCayleyPhase_eq_one
    {alpha : ℂ} (halpha : alpha + Complex.I ≠ 0)
    (hphase : ‖sourceAwareCayleyPhase alpha‖ = 1) :
    alpha.im = 0 := by
  have hdenom : ‖alpha + Complex.I‖ ≠ 0 :=
    norm_ne_zero_iff.mpr halpha
  have hnorm : ‖alpha - Complex.I‖ = ‖alpha + Complex.I‖ := by
    rw [sourceAwareCayleyPhase, norm_div] at hphase
    apply (div_eq_one_iff_eq hdenom).mp
    exact hphase
  have hsq : Complex.normSq (alpha - Complex.I) =
      Complex.normSq (alpha + Complex.I) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm]
  simp [Complex.normSq] at hsq
  nlinarith

/-- The marked endpoint theorem: a nonzero canonical inverse-Cayley packet
with vanishing relative endpoint defect forces the centered parameter to be
real. -/
theorem im_eq_zero_of_canonical_endpointAdmission
    {alpha : ℂ}
    {base : SourceAwareLocalCarrier} (hbase : base ≠ 0)
    (hadmission : SourceAwareMarkedEndpointAdmission
      (sourceAwareCayleyPhase alpha) base) :
    alpha.im = 0 := by
  have hphase := norm_phase_eq_one_of_endpointAdmission
    (sourceAwareCayleyPhase alpha) hbase hadmission
  have halpha : alpha + Complex.I ≠ 0 := by
    intro hpole
    have hzero : sourceAwareCayleyPhase alpha = 0 := by
      simp [sourceAwareCayleyPhase, hpole]
    rw [hzero, norm_zero] at hphase
    norm_num at hphase
  exact im_eq_zero_of_norm_sourceAwareCayleyPhase_eq_one halpha hphase

/-- For a fixed nonzero full local carrier, canonical endpoint admission is
exactly reality of the centered spectral parameter.  This theorem is the
formal non-circularity boundary of the cutoff construction. -/
theorem canonical_endpointAdmission_iff_im_eq_zero
    (alpha : ℂ) {base : SourceAwareLocalCarrier} (hbase : base ≠ 0) :
    SourceAwareMarkedEndpointAdmission
        (sourceAwareCayleyPhase alpha) base ↔
      alpha.im = 0 := by
  constructor
  · exact im_eq_zero_of_canonical_endpointAdmission hbase
  · intro halpha
    exact endpointAdmission_of_norm_phase_eq_one
      (sourceAwareCayleyPhase alpha) hbase
      (norm_sourceAwareCayleyPhase halpha)

/-! ## The exact native-Xi endpoint -/

/-- Universal endpoint admission for the *canonical* centered parameter at
every native Xi zero.  The witness is still a complete local Hat/CAP port;
only the transfer phase is scalar.

This definition is deliberately not inhabited here.  Constructing it from
the independent analytic theta cutoff and the marked geometric synthesis is
the remaining cross-carrier theorem. -/
def EveryNativeXiZeroHasSourceAwareMarkedEndpointAdmission : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      ∃ base : SourceAwareLocalCarrier,
        base ≠ 0 ∧
          SourceAwareMarkedEndpointAdmission
            (sourceAwareCayleyPhase
              (centeredSpectralParameter sigma tau)) base

/-- Universal marked endpoint admission forces the native critical-line
law.  The proof uses only the fixed source-aware unitary and the exact
two-collar estimate above. -/
theorem nativeXiCriticalLine_of_sourceAwareMarkedEndpointAdmission
    (hadmission :
      EveryNativeXiZeroHasSourceAwareMarkedEndpointAdmission) :
    NativeXiCriticalLineLaw := by
  intro sigma tau hzero
  rcases hadmission sigma tau hzero with ⟨base, hbase, hendpoint⟩
  apply (centeredSpectralParameter_im_eq_zero_iff sigma tau).mp
  exact im_eq_zero_of_canonical_endpointAdmission hbase hendpoint

/-- Conversely, the native critical-line law supplies endpoint admission for
the canonical nonzero theta carrier at every native Xi zero.  This direction
does not claim the critical-line law; it exposes the exact logical strength
of the universal admission predicate. -/
theorem sourceAwareMarkedEndpointAdmission_of_nativeXiCriticalLine
    (hcritical : NativeXiCriticalLineLaw) :
    EveryNativeXiZeroHasSourceAwareMarkedEndpointAdmission := by
  intro sigma tau hzero
  let alpha := centeredSpectralParameter sigma tau
  have hcentered : centeredXiEEP alpha = 0 := by
    exact centeredXiEEP_eq_zero_of_nativeXiEEP_eq_zero hzero
  let profile := canonicalThetaCoefficientProfile alpha hcentered
  let base : SourceAwareLocalCarrier :=
    normalizedThetaSourceMemoryInjection profile
  have hprofile : profile ≠ 0 := by
    intro hzeroProfile
    have hstate :=
      canonicalThetaProfileHatTower_state_ne_zero alpha hcentered 0
    apply hstate
    simp [canonicalThetaProfileHatTower, thetaProfileHatTowerOf,
      profile, hzeroProfile]
  have hbase : base ≠ 0 := by
    intro hzeroBase
    have hnorm := congrArg norm hzeroBase
    rw [show ‖base‖ = ‖profile‖ by
      exact normalizedThetaSourceMemoryInjection.norm_map profile,
      norm_zero] at hnorm
    exact hprofile (norm_eq_zero.mp hnorm)
  have halpha : alpha.im = 0 :=
    (centeredSpectralParameter_im_eq_zero_iff sigma tau).mpr
      (hcritical sigma tau hzero)
  refine ⟨base, hbase, ?_⟩
  exact endpointAdmission_of_norm_phase_eq_one
    (sourceAwareCayleyPhase alpha) hbase
    (norm_sourceAwareCayleyPhase halpha)

/-- The universal marked-endpoint statement is not weaker than the desired
zero-location law: after the exact finite calculation it is equivalent to
the native critical-line theorem itself. -/
theorem everyNativeXiZero_endpointAdmission_iff_criticalLine :
    EveryNativeXiZeroHasSourceAwareMarkedEndpointAdmission ↔
      NativeXiCriticalLineLaw := by
  exact ⟨nativeXiCriticalLine_of_sourceAwareMarkedEndpointAdmission,
    sourceAwareMarkedEndpointAdmission_of_nativeXiCriticalLine⟩

/-- Closed conditional endpoint into Mathlib's exact Riemann hypothesis.
No inhabitant of the endpoint-admission predicate is inserted. -/
theorem riemannHypothesis_of_sourceAwareMarkedEndpointAdmission
    (hadmission :
      EveryNativeXiZeroHasSourceAwareMarkedEndpointAdmission) :
    RiemannHypothesis :=
  riemannHypothesis_of_nativeXiCriticalLine
    (nativeXiCriticalLine_of_sourceAwareMarkedEndpointAdmission hadmission)

end

end NativeProfileFaithfulHatThetaSourceAwareEndpointAdmission
end AnalyticEEP
end HatHull
end EEPRH
