import EEPRH.AnalyticEEP.NativeCanonicalEulerAnalyticOccurrenceGreen
import EEPRH.AnalyticEEP.NativeSpectralGammaRecurrence

/-!
# Reflected-pair audit of the canonical occurrence Green residual

This audit isolates a concrete obstruction to interpreting the raw
Perron--Frobenius occurrence variance as the universally closing oriented
scale detail.  It compares the canonical carriers at `(sigma,tau) = (0,0)`
and `(1,0)`.

The two carriers have the same complete five-role source, occurrence seed,
occurrence detail, Mellin mode, and Xi boundary mode.  Their hierarchy
multipliers are nevertheless strictly ordered.  Consequently their explicit
finite Green--Euler--Mellin residuals have a strictly positive difference and
cannot both vanish.

No Xi-zero premise, critical-line law, admission predicate, RH statement, or
arbitrary current occurs below.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerAnalyticOccurrenceGreenObstructionAudit

open scoped BigOperators RealInnerProductSpace
open Set MeasureTheory
open MetaTile
open NativeCanonicalEulerAnalyticPacket
open NativeCanonicalEulerTileCarrier
open NativeCompletedXiEEP
open NativeCriticalStripDependency
open NativeInfinitePoissonRenormalization
open NativePhaseRationalReservoir
open NativeRenormalizedEulerThetaBridge
open NativeSpectralEulerHalfPlane
open NativeSpectralGammaRecurrence
open NativeSpectralThetaMellinBridge
open NativeSplitMellinContinuation
open NativeXiMellinEnergy
open NativeCanonicalEulerAnalyticOccurrenceGreen

noncomputable section

/-! ## Critical reflection preserves the complete analytic source -/

@[simp]
theorem analyticEulerMellinSource_reflection
    (sigma tau : ℝ) :
    analyticEulerMellinSource (reflectedSigma sigma) (-tau) =
      analyticEulerMellinSource sigma tau := by
  exact pairedMellinIntegral_reflection sigma tau

@[simp]
theorem analyticEulerWeightSource_reflection
    (sigma tau : ℝ) :
    analyticEulerWeightSource (reflectedSigma sigma) (-tau) =
      analyticEulerWeightSource sigma tau := by
  unfold analyticEulerWeightSource
  rw [show reflectedSigma sigma = 1 - sigma by rfl,
    nativePoleProduct_reflect]

@[simp]
theorem analyticEulerCollarSource_reflection
    (sigma tau : ℝ) :
    analyticEulerCollarSource (reflectedSigma sigma) (-tau) =
      analyticEulerCollarSource sigma tau := by
  simp [analyticEulerCollarSource]

@[simp]
theorem analyticEulerBoundarySource_reflection
    (sigma tau : ℝ) :
    analyticEulerBoundarySource (reflectedSigma sigma) (-tau) =
      analyticEulerBoundarySource sigma tau := by
  simp [analyticEulerBoundarySource]

/-- Reflection preserves all ten role/channel entries, not merely the final
scalar Xi boundary. -/
theorem canonicalEulerAnalyticSource_reflection
    (sigma tau : ℝ) :
    canonicalEulerAnalyticSource (reflectedSigma sigma) (-tau) =
      canonicalEulerAnalyticSource sigma tau := by
  funext kind channel
  fin_cases kind <;> fin_cases channel <;>
    simp [canonicalEulerAnalyticSource, nativeXiEEP_reflection]

/-! ## The reflected endpoint pair has identical finite carrier data -/

abbrev zeroCarrier : CanonicalEulerTileCarrier 0 0 :=
  canonicalCarrier 0 0

abbrev oneCarrier : CanonicalEulerTileCarrier 1 0 :=
  canonicalCarrier 1 0

theorem canonicalEulerAnalyticSource_one_zero_eq_zero_zero :
    canonicalEulerAnalyticSource 1 0 =
      canonicalEulerAnalyticSource 0 0 := by
  simpa [reflectedSigma] using
    canonicalEulerAnalyticSource_reflection 0 0

theorem rootSource_one_zero_eq_zero_zero :
    rootSource oneCarrier = rootSource zeroCarrier := by
  rw [rootSource_eq, rootSource_eq]
  exact canonicalEulerAnalyticSource_one_zero_eq_zero_zero

theorem canonicalOccurrenceField_one_zero_eq_zero_zero :
    canonicalOccurrenceField oneCarrier =
      canonicalOccurrenceField zeroCarrier := by
  funext slot
  unfold canonicalOccurrenceField
  rw [rootSource_one_zero_eq_zero_zero]

theorem canonicalOccurrenceMode_one_zero_eq_zero_zero
    (slot : ChildSlot H) :
    canonicalOccurrenceMode oneCarrier slot =
      canonicalOccurrenceMode zeroCarrier slot := by
  unfold canonicalOccurrenceMode
  rw [canonicalOccurrenceField_one_zero_eq_zero_zero]

theorem canonicalOccurrenceSeed_one_zero_eq_zero_zero :
    canonicalOccurrenceSeed oneCarrier =
      canonicalOccurrenceSeed zeroCarrier := by
  unfold canonicalOccurrenceSeed
  apply Finset.sum_congr rfl
  intro slot _
  rw [canonicalOccurrenceMode_one_zero_eq_zero_zero]

theorem canonicalOccurrenceParent_one_zero_eq_zero_zero :
    canonicalOccurrenceParent oneCarrier =
      canonicalOccurrenceParent zeroCarrier := by
  unfold canonicalOccurrenceParent
  apply Finset.sum_congr rfl
  intro slot _
  rw [canonicalOccurrenceMode_one_zero_eq_zero_zero]

theorem canonicalOccurrenceDetail_one_zero_eq_zero_zero :
    canonicalOccurrenceDetail oneCarrier =
      canonicalOccurrenceDetail zeroCarrier := by
  unfold canonicalOccurrenceDetail
  rw [canonicalOccurrenceSeed_one_zero_eq_zero_zero]

theorem canonicalConditionalGreenEnergy_one_zero_eq_zero_zero :
    canonicalConditionalGreenEnergy oneCarrier =
      canonicalConditionalGreenEnergy zeroCarrier := by
  unfold canonicalConditionalGreenEnergy
  rw [canonicalOccurrenceField_one_zero_eq_zero_zero]

theorem canonicalPFNormalizationSeam_one_zero_eq_zero_zero :
    canonicalPFNormalizationSeam oneCarrier =
      canonicalPFNormalizationSeam zeroCarrier := by
  unfold canonicalPFNormalizationSeam
  rw [canonicalOccurrenceField_one_zero_eq_zero_zero]

theorem canonicalCarrierMellinMode_one_zero_eq_zero_zero :
    canonicalCarrierMellinMode oneCarrier =
      canonicalCarrierMellinMode zeroCarrier := by
  rw [canonicalCarrierMellinMode_eq, canonicalCarrierMellinMode_eq]
  simpa [reflectedSigma] using pairedMellinHatMode_reflection 0 0

theorem canonicalCarrierBoundaryMode_one_zero_eq_zero_zero :
    canonicalCarrierBoundaryMode oneCarrier =
      canonicalCarrierBoundaryMode zeroCarrier := by
  rw [canonicalCarrierBoundaryMode_eq, canonicalCarrierBoundaryMode_eq]
  congr 1
  simpa [reflectedSigma] using nativeXiEEP_reflection 0 0

/-! ## The common endpoint Mellin mode is nonzero -/

/-- At zero phase, every normalized direct theta density has strictly
positive real coordinate on positive scale. -/
theorem phaseRe_normalizedThetaMellinDensity_zero_pos
    (sigma : ℝ) {scale : ℝ}
    (hscale : 0 < scale) :
    0 < phaseRe (normalizedThetaMellinDensity sigma 0 scale) := by
  unfold normalizedThetaMellinDensity
  simp only [zero_div, zero_mul, nativePhaseRotation_zero, mul_one,
    realToPhaseHom_apply, phaseRe_mk]
  exact mul_pos
    (Real.rpow_pos_of_pos hscale _)
    (renormalizedArithmeticTheta_pos
      (mul_pos Real.pi_pos hscale))

/-- Hence the real coordinate of the paired reflected density is strictly
positive on the whole integration ray. -/
theorem phaseRe_pairedLargeTimeDensity_zero_zero_pos
    {scale : ℝ}
    (hscale : 0 < scale) :
    0 < phaseRe (pairedLargeTimeDensity 0 0 scale) := by
  unfold pairedLargeTimeDensity
  rw [phaseRe_add]
  exact add_pos
    (phaseRe_normalizedThetaMellinDensity_zero_pos 0 hscale)
    (by
      simpa only [neg_zero] using
        phaseRe_normalizedThetaMellinDensity_zero_pos
          (reflectedSigma 0) hscale)

theorem phaseRe_pairedLargeTimeDensity_zero_zero_integrable :
    IntegrableOn
      (fun scale : ℝ =>
        phaseRe (pairedLargeTimeDensity 0 0 scale))
      (Ioi 1) := by
  have h :=
    phaseReContinuousLinearMap.integrable_comp
      (pairedMellinIntegral_integrable 0 0)
  change Integrable
    (fun scale : ℝ =>
      phaseRe (pairedLargeTimeDensity 0 0 scale))
    (volume.restrict (Ioi 1))
  simpa only [phaseReContinuousLinearMap_apply] using h

/-- The paired endpoint integral has strictly positive real coordinate. -/
theorem phaseRe_pairedMellinIntegral_zero_zero_pos :
    0 < phaseRe (pairedMellinIntegral 0 0) := by
  have hcomm :=
    phaseReContinuousLinearMap.integral_comp_comm
      (pairedMellinIntegral_integrable 0 0)
  have hre :
      phaseRe (pairedMellinIntegral 0 0) =
        ∫ scale : ℝ in Ioi 1,
          phaseRe (pairedLargeTimeDensity 0 0 scale) := by
    unfold pairedMellinIntegral
    simpa only [phaseReContinuousLinearMap_apply] using hcomm.symm
  rw [hre, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsubset :
        Ioc (2 : ℝ) 3 ⊆
          Function.support
              (fun scale : ℝ =>
                phaseRe (pairedLargeTimeDensity 0 0 scale)) ∩
            Ioi 1 := by
      intro scale hscale
      constructor
      · change phaseRe (pairedLargeTimeDensity 0 0 scale) ≠ 0
        exact ne_of_gt
          (phaseRe_pairedLargeTimeDensity_zero_zero_pos
            (lt_trans (by norm_num) hscale.1))
      · exact lt_trans (by norm_num) hscale.1
    have hmono :
        volume (Ioc (2 : ℝ) 3) ≤
          volume
            (Function.support
                (fun scale : ℝ =>
                  phaseRe (pairedLargeTimeDensity 0 0 scale)) ∩
              Ioi 1) :=
      measure_mono hsubset
    have hpositive : 0 < volume (Ioc (2 : ℝ) 3) := by norm_num
    exact lt_of_lt_of_le hpositive hmono
  · exact ae_restrict_of_forall_mem measurableSet_Ioi
      (fun scale hscale =>
        (phaseRe_pairedLargeTimeDensity_zero_zero_pos
          (lt_trans (by norm_num) hscale)).le)
  · exact phaseRe_pairedLargeTimeDensity_zero_zero_integrable

theorem pairedMellinIntegral_zero_zero_ne_zero :
    pairedMellinIntegral 0 0 ≠ 0 := by
  intro hzero
  have hre := congrArg phaseRe hzero
  rw [phaseRe_zero] at hre
  exact (ne_of_gt phaseRe_pairedMellinIntegral_zero_zero_pos) hre

theorem pairedMellinHatMode_zero_zero_ne_zero :
    pairedMellinHatMode 0 0 ≠ 0 := by
  rw [ne_eq, pairedMellinHatMode_eq_zero_iff]
  exact pairedMellinIntegral_zero_zero_ne_zero

theorem canonicalCarrierMellinMode_zero_zero_ne_zero :
    canonicalCarrierMellinMode zeroCarrier ≠ 0 := by
  rw [canonicalCarrierMellinMode_eq]
  exact pairedMellinHatMode_zero_zero_ne_zero

/-! ## Strict residual obstruction -/

theorem hierarchyMultiplier_zero_zero_lt_one_zero :
    hierarchyMultiplier ((0, 0) : SpectralPoint) <
      hierarchyMultiplier ((1, 0) : SpectralPoint) := by
  unfold hierarchyMultiplier
  exact
    (Real.strictMono_rpow_of_base_gt_one one_lt_etaReal)
      (by norm_num)

theorem hierarchyMultiplier_sq_zero_zero_lt_one_zero :
    hierarchyMultiplier ((0, 0) : SpectralPoint) ^ 2 <
      hierarchyMultiplier ((1, 0) : SpectralPoint) ^ 2 := by
  have h0 := hierarchyMultiplier_pos ((0, 0) : SpectralPoint)
  have h1 := hierarchyMultiplier_pos ((1, 0) : SpectralPoint)
  have hlt := hierarchyMultiplier_zero_zero_lt_one_zero
  nlinarith

/-- All reflection-invariant terms cancel.  The only surviving term is the
strictly oriented hierarchy multiplier. -/
theorem canonicalFiniteGreenEulerMellinResidual_reflected_difference :
    canonicalFiniteGreenEulerMellinResidual oneCarrier -
        canonicalFiniteGreenEulerMellinResidual zeroCarrier =
      (hierarchyMultiplier ((1, 0) : SpectralPoint) ^ 2 -
          hierarchyMultiplier ((0, 0) : SpectralPoint) ^ 2) *
        ‖canonicalCarrierMellinMode zeroCarrier‖ ^ 2 := by
  rw [canonicalFiniteGreenEulerMellinResidual_eq,
    canonicalFiniteGreenEulerMellinResidual_eq,
    canonicalOccurrenceDetail_one_zero_eq_zero_zero,
    canonicalCarrierMellinMode_one_zero_eq_zero_zero,
    canonicalCarrierBoundaryMode_one_zero_eq_zero_zero]
  ring

theorem canonicalFiniteGreenEulerMellinResidual_reflected_difference_pos :
    0 < canonicalFiniteGreenEulerMellinResidual oneCarrier -
      canonicalFiniteGreenEulerMellinResidual zeroCarrier := by
  rw [canonicalFiniteGreenEulerMellinResidual_reflected_difference]
  exact mul_pos
    (sub_pos.mpr hierarchyMultiplier_sq_zero_zero_lt_one_zero)
    (sq_pos_of_pos
      (norm_pos_iff.mpr canonicalCarrierMellinMode_zero_zero_ne_zero))

/-- The raw PF occurrence detail cannot close the desired Green ledger at
both reflected endpoints.  This is the concrete obstruction to universal
vanishing of the present residual. -/
theorem not_both_reflected_residuals_vanish :
    ¬ (canonicalFiniteGreenEulerMellinResidual zeroCarrier = 0 ∧
        canonicalFiniteGreenEulerMellinResidual oneCarrier = 0) := by
  rintro ⟨hzero, hone⟩
  have hpos :=
    canonicalFiniteGreenEulerMellinResidual_reflected_difference_pos
  rw [hzero, hone] at hpos
  norm_num at hpos

end

end NativeCanonicalEulerAnalyticOccurrenceGreenObstructionAudit
end AnalyticEEP
end HatHull
end EEPRH
