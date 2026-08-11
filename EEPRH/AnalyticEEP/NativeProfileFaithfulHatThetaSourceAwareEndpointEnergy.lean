import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceAwareCanonicalTransfer
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exact endpoint energy of the source-aware marked Cayley packets

The finite marked packet already satisfies an exact transfer equation whose
residual consists of two endpoint collars.  This file computes the positive
energy of both the packet and that residual.

For a unit-modulus transfer phase, the bulk energy grows linearly with the
number of marked collars while the two-endpoint energy stays constant.  The
normalized endpoint leakage therefore tends to zero.  No Xi zero, critical
line hypothesis, or admission predicate is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaSourceAwareEndpointEnergy

open scoped Classical BigOperators
open Filter

open NativeProfileFaithfulHatThetaScaleMemoryUnitary
open NativeProfileFaithfulHatThetaSourceMemoryHilbert
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeProfileFaithfulHatThetaSourceAwareScaleUnitary
open NativeProfileFaithfulHatThetaSourceAwareMarkedSynthesis
open NativeProfileFaithfulHatThetaSourceAwareMarkedCayleyPackets
open NativeProfileFaithfulHatThetaSourceAwareCanonicalTransfer

noncomputable section

/-- Finite marked packets are literally the orthogonal sum of their local
coefficients over the initial marked scale interval. -/
theorem sourceAwareMarkedCayleyPacket_eq_sum
    (phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ) :
    sourceAwareMarkedCayleyPacket phase base length =
      ∑ depth ∈ Finset.range length,
        sourceAwareMarkedScaleInsertion (depth : ℤ)
          (sourceAwareCayleyCoefficient phase base depth) := by
  induction length with
  | zero => simp
  | succ length ih =>
      rw [sourceAwareMarkedCayleyPacket_succ, ih]
      simp [Finset.sum_range_succ]

/-- General geometric norm law for the propagated local coefficients. -/
theorem norm_sourceAwareCayleyCoefficient_eq_pow
    (phase : ℂ) (base : SourceAwareLocalCarrier) (depth : ℕ) :
    ‖sourceAwareCayleyCoefficient phase base depth‖ =
      ‖phase‖ ^ depth * ‖base‖ := by
  induction depth with
  | zero => simp
  | succ depth ih =>
      rw [sourceAwareCayleyCoefficient_succ, norm_smul,
        (thetaProfileScaleMemoryUnitary 0).norm_map, ih]
      simp [pow_succ, mul_assoc, mul_left_comm]

/-- Exact positive packet-energy identity before specializing the transfer
phase. -/
theorem norm_sq_sourceAwareMarkedCayleyPacket
    (phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ) :
    ‖sourceAwareMarkedCayleyPacket phase base length‖ ^ 2 =
      ∑ depth ∈ Finset.range length,
        ‖sourceAwareCayleyCoefficient phase base depth‖ ^ 2 := by
  rw [sourceAwareMarkedCayleyPacket_eq_sum]
  exact (orthogonal_sourceAwareMarkedScaleInsertion.comp
      Int.ofNat_injective).norm_sum
    (fun depth => sourceAwareCayleyCoefficient phase base depth)
    (Finset.range length)

/-- On the unit circle every collar has the same complete local energy, so
the finite packet energy is exactly its number of collars times the base
energy. -/
theorem norm_sq_sourceAwareMarkedCayleyPacket_of_norm_phase_eq_one
    (phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ)
    (hphase : ‖phase‖ = 1) :
    ‖sourceAwareMarkedCayleyPacket phase base length‖ ^ 2 =
      (length : ℝ) * ‖base‖ ^ 2 := by
  rw [norm_sq_sourceAwareMarkedCayleyPacket]
  simp_rw [norm_sourceAwareCayleyCoefficient phase base hphase]
  simp

/-- The unscaled two-endpoint residual displayed by the finite transfer
theorem. -/
def sourceAwareMarkedEndpointResidual
    (phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ) :
    ThetaSourceAwareTwoSidedScaleHilbert :=
  sourceAwareMarkedScaleInsertion (-1)
      (thetaProfileScaleMemoryUnitary 0 base) -
    phase • sourceAwareMarkedScaleInsertion (length : ℤ)
      (sourceAwareCayleyCoefficient phase base length)

/-- The two endpoint collars are orthogonal, so their positive energies add
without a cross term. -/
theorem norm_sq_sourceAwareMarkedEndpointResidual
    (phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ) :
    ‖sourceAwareMarkedEndpointResidual phase base length‖ ^ 2 =
      ‖base‖ ^ 2 +
        ‖phase‖ ^ 2 *
          ‖sourceAwareCayleyCoefficient phase base length‖ ^ 2 := by
  let left := sourceAwareMarkedScaleInsertion (-1)
      (thetaProfileScaleMemoryUnitary 0 base)
  let right := phase • sourceAwareMarkedScaleInsertion (length : ℤ)
      (sourceAwareCayleyCoefficient phase base length)
  have hne : (-1 : ℤ) ≠ (length : ℤ) := by omega
  have hraw := orthogonal_sourceAwareMarkedScaleInsertion hne
    (thetaProfileScaleMemoryUnitary 0 base)
    (sourceAwareCayleyCoefficient phase base length)
  have horth : inner ℂ left (-right) = 0 := by
    dsimp [left, right]
    rw [inner_neg_right, inner_smul_right]
    exact neg_eq_zero.mpr (mul_eq_zero_of_right phase hraw)
  have hleftnorm : ‖left‖ = ‖base‖ := by
    calc
      ‖left‖ = ‖thetaProfileScaleMemoryUnitary 0 base‖ := by
        exact (sourceAwareMarkedScaleInsertion (-1)).norm_map _
      _ = ‖base‖ := (thetaProfileScaleMemoryUnitary 0).norm_map base
  have hrightnorm :
      ‖right‖ = ‖phase‖ *
        ‖sourceAwareCayleyCoefficient phase base length‖ := by
    calc
      ‖right‖ = ‖phase‖ *
          ‖sourceAwareMarkedScaleInsertion (length : ℤ)
            (sourceAwareCayleyCoefficient phase base length)‖ := by
              simp [right, norm_smul]
      _ = ‖phase‖ *
          ‖sourceAwareCayleyCoefficient phase base length‖ := by
              rw [(sourceAwareMarkedScaleInsertion (length : ℤ)).norm_map]
  change ‖left - right‖ ^ 2 = _
  simp only [pow_two]
  rw [sub_eq_add_neg,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero left (-right) horth]
  rw [norm_neg, hleftnorm, hrightnorm]
  ring

/-- For a unit-modulus transfer phase the total exposed endpoint energy is
exactly twice one collar's energy, independently of packet length. -/
theorem norm_sq_sourceAwareMarkedEndpointResidual_of_norm_phase_eq_one
    (phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ)
    (hphase : ‖phase‖ = 1) :
    ‖sourceAwareMarkedEndpointResidual phase base length‖ ^ 2 =
      2 * ‖base‖ ^ 2 := by
  rw [norm_sq_sourceAwareMarkedEndpointResidual,
    norm_sourceAwareCayleyCoefficient phase base hphase, hphase]
  ring

/-- Squared relative endpoint leakage.  This avoids choosing a square root
while retaining exactly the quantity needed for the Weyl-sequence test. -/
def sourceAwareMarkedRelativeEndpointEnergy
    (phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ) : ℝ :=
  ‖sourceAwareMarkedEndpointResidual phase base length‖ ^ 2 /
    ‖sourceAwareMarkedCayleyPacket phase base (length + 1)‖ ^ 2

/-- Exact inverse-length leakage law on the unit circle. -/
theorem sourceAwareMarkedRelativeEndpointEnergy_eq
    (phase : ℂ) (base : SourceAwareLocalCarrier) (length : ℕ)
    (hphase : ‖phase‖ = 1) (hbase : base ≠ 0) :
    sourceAwareMarkedRelativeEndpointEnergy phase base length =
      2 / (length + 1 : ℝ) := by
  rw [sourceAwareMarkedRelativeEndpointEnergy,
    norm_sq_sourceAwareMarkedEndpointResidual_of_norm_phase_eq_one
      phase base length hphase,
    norm_sq_sourceAwareMarkedCayleyPacket_of_norm_phase_eq_one
      phase base (length + 1) hphase]
  have hnorm : ‖base‖ ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hbase)
  field_simp
  norm_num [Nat.cast_add]

/-- The normalized positive endpoint energy vanishes along every nonzero
unit-modulus packet. -/
theorem sourceAwareMarkedRelativeEndpointEnergy_tendsto_zero
    (phase : ℂ) (base : SourceAwareLocalCarrier)
    (hphase : ‖phase‖ = 1) (hbase : base ≠ 0) :
    Tendsto
      (sourceAwareMarkedRelativeEndpointEnergy phase base)
      Filter.atTop (nhds 0) := by
  have hden : Tendsto (fun length : ℕ => (length + 1 : ℝ))
      Filter.atTop Filter.atTop := by
    simpa [Nat.cast_add] using
      (tendsto_atTop_add_const_right atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop)
  have hquot : Tendsto (fun length : ℕ => 2 / (length + 1 : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  exact hquot.congr'
    (Filter.Eventually.of_forall fun length =>
      (sourceAwareMarkedRelativeEndpointEnergy_eq
        phase base length hphase hbase).symm)

/-- The canonical theta-source packet has vanishing normalized endpoint
energy for every real centered spectral parameter. -/
theorem canonicalThetaSourceRelativeEndpointEnergy_tendsto_zero
    {alpha : ℂ} (halpha : alpha.im = 0) (radius : ℝ)
    (hsource : thetaKernelSourceCutoffProfile radius ≠ 0) :
    Tendsto
      (sourceAwareMarkedRelativeEndpointEnergy
        (sourceAwareCayleyPhase alpha)
        (canonicalThetaSourceLocalBase radius))
      Filter.atTop (nhds 0) := by
  apply sourceAwareMarkedRelativeEndpointEnergy_tendsto_zero
  · exact norm_sourceAwareCayleyPhase halpha
  · intro hzero
    have := congrArg norm hzero
    rw [canonicalThetaSourceLocalBase,
      normalizedThetaSourceMemoryInjection.norm_map,
      norm_zero] at this
    exact hsource (norm_eq_zero.mp this)

end

end NativeProfileFaithfulHatThetaSourceAwareEndpointEnergy
end AnalyticEEP
end HatHull
end EEPRH
