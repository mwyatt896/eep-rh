import EEPRH.AnalyticEEP.NativeCanonicalEulerThetaDuhamelEndpointCollars
import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaCutoffCompletion

/-!
# Completion of the two Duhamel endpoint collars

The finite coefficient-fibre partition has two exposed collars.  This file
bundles the complete partition in the same positive `L²` theta/CAP profile
used by the fused Hat carrier.  At a centered Xi zero, the already constructed
canonical theta profile is square integrable.  The interior Duhamel cutoffs
exhaust that completed scale defect, while the two endpoint collars converge
to zero in the full coefficient-profile norm.

The proof never projects to a scalar Mellin coordinate: both chiral channels
and every continuous CAP energy role remain in the `L²` value.  The Xi-zero
hypothesis is used only to obtain the canonical closed `L²` theta profile; no
zero location, critical-line, admission, passivity, or RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerThetaDuhamelEndpointCompletion

open Filter MeasureTheory Set Topology
open scoped ENNReal
open NativeCanonicalEulerThetaDuhamelEndpointCollars
open NativeCanonicalEulerThetaDuhamelScaleMemory
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeContinuousThetaXiZeroL2Mode
open NativeContinuousThetaXiZeroSourceCarrier
open NativeFiniteThetaMellinTranslationCovariance
open NativeHedenmalmThetaGaugeCandidate
open NativeProfileFaithfulHatThetaCutoffCompletion
open NativeProfileFaithfulHatThetaFiniteIntertwining
open NativeProfileFaithfulHatThetaSynthesis
open NativeThetaProfileLogShift

noncomputable section

/-! ## The completed Duhamel memory is the completed scale defect -/

theorem bilateralThetaEnergyFunction_eq_canonicalClosed
    (alpha : ℂ) (x : ℝ) (hzero : centeredXiEEP alpha = 0) :
    bilateralThetaEnergyFunction alpha x =
      canonicalClosedThetaCoefficientFunction alpha x := by
  exact erase_bilateralThetaSourceCoefficientState_of_centeredXi
    alpha x hzero

theorem thetaDuhamelEnergyFiber_eq_canonicalClosedDefect
    (alpha : ℂ) (a x : ℝ) (hzero : centeredXiEEP alpha = 0) :
    thetaDuhamelEnergyFiber alpha a x =
      canonicalClosedThetaCoefficientFunction alpha (x - a) -
        centeredThetaLogMellinMultiplier alpha a •
          canonicalClosedThetaCoefficientFunction alpha x := by
  rw [← bilateralThetaEnergyFunction_eq_canonicalClosed
      alpha (x - a) hzero,
    ← bilateralThetaEnergyFunction_eq_canonicalClosed alpha x hzero]
  exact (bilateralThetaEnergy_shift_sub_multiplier_eq_duhamel
    alpha a x).symm

theorem memLp_two_thetaDuhamelEnergyFiber
    (alpha : ℂ) (a : ℝ) (hzero : centeredXiEEP alpha = 0) :
    MemLp (thetaDuhamelEnergyFiber alpha a) 2
      (volume : Measure ℝ) := by
  have hbase :=
    memLp_two_canonicalClosedThetaCoefficientFunction alpha hzero
  have hshift :
      MemLp
        (fun x => canonicalClosedThetaCoefficientFunction alpha (x - a))
        2 (volume : Measure ℝ) := by
    simpa [Function.comp_def, logScaleTranslateMap] using
      hbase.comp_measurePreserving
        (logScaleTranslateMap_measurePreserving a)
  have hdefect := hshift.sub
    (hbase.const_smul (centeredThetaLogMellinMultiplier alpha a))
  exact hdefect.ae_eq
    (Filter.Eventually.of_forall fun x =>
      (thetaDuhamelEnergyFiber_eq_canonicalClosedDefect
        alpha a x hzero).symm)

/-- The completed full-profile Duhamel source memory. -/
def completedThetaDuhamelMemoryProfile
    (alpha : ℂ) (a : ℝ) (hzero : centeredXiEEP alpha = 0) :
    ContinuousThetaCAPCoefficientHilbert :=
  (memLp_two_thetaDuhamelEnergyFiber alpha a hzero).toLp
    (thetaDuhamelEnergyFiber alpha a)

theorem canonicalThetaCoefficientProfile_ae_eq_function
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    canonicalThetaCoefficientProfile alpha hzero =ᵐ[volume]
      canonicalClosedThetaCoefficientFunction alpha := by
  filter_upwards [
    ContinuousLinearMap.coeFn_compLpL
      closedThetaEnergyCoefficientFiberCLM
      (centeredThetaModeLp alpha hzero),
    (memLp_two_centeredThetaMode_of_centeredXi alpha hzero).coeFn_toLp]
      with x hembed hmode
  rw [show canonicalThetaCoefficientProfile alpha hzero x =
      closedThetaEnergyCoefficientFiberCLM
        (centeredThetaModeLp alpha hzero x) by
    simpa [canonicalThetaCoefficientProfile,
      closedThetaEnergyCoefficientHilbert] using hembed]
  change
    closedThetaEnergyCoefficientFiber
        (centeredThetaModeLp alpha hzero x) =
      closedThetaEnergyCoefficientFiber (centeredThetaMode alpha x)
  exact congrArg closedThetaEnergyCoefficientFiber hmode

/-- The bundled memory is exactly the translated completed theta current
minus its Mellin-scaled reference. -/
theorem completedThetaDuhamelMemoryProfile_eq_scaleDefect
    (alpha : ℂ) (a : ℝ) (hzero : centeredXiEEP alpha = 0) :
    completedThetaDuhamelMemoryProfile alpha a hzero =
      thetaProfileLogShift a
          (canonicalThetaCoefficientProfile alpha hzero) -
        centeredThetaLogMellinMultiplier alpha a •
          canonicalThetaCoefficientProfile alpha hzero := by
  apply Lp.ext (μ := volume)
  have hprofile := canonicalThetaCoefficientProfile_ae_eq_function
    alpha hzero
  have hprofileShift :
      ∀ᵐ x ∂(volume : Measure ℝ),
        canonicalThetaCoefficientProfile alpha hzero (x - a) =
          canonicalClosedThetaCoefficientFunction alpha (x - a) :=
    (logScaleTranslateMap_measurePreserving a).quasiMeasurePreserving.ae
      hprofile
  filter_upwards [
    (memLp_two_thetaDuhamelEnergyFiber alpha a hzero).coeFn_toLp,
    Lp.coeFn_sub
      (thetaProfileLogShift a
        (canonicalThetaCoefficientProfile alpha hzero))
      (centeredThetaLogMellinMultiplier alpha a •
        canonicalThetaCoefficientProfile alpha hzero),
    thetaProfileLogShift_ae a
      (canonicalThetaCoefficientProfile alpha hzero),
    hprofileShift,
    Lp.coeFn_smul (centeredThetaLogMellinMultiplier alpha a)
      (canonicalThetaCoefficientProfile alpha hzero),
    hprofile] with x hmemory hsub hshift hshiftProfile hsmul hroot
  calc
    completedThetaDuhamelMemoryProfile alpha a hzero x =
        thetaDuhamelEnergyFiber alpha a x := by
      simpa [completedThetaDuhamelMemoryProfile] using hmemory
    _ = canonicalClosedThetaCoefficientFunction alpha (x - a) -
          centeredThetaLogMellinMultiplier alpha a •
            canonicalClosedThetaCoefficientFunction alpha x :=
      thetaDuhamelEnergyFiber_eq_canonicalClosedDefect
        alpha a x hzero
    _ = canonicalThetaCoefficientProfile alpha hzero (x - a) -
          centeredThetaLogMellinMultiplier alpha a •
            canonicalThetaCoefficientProfile alpha hzero x := by
      rw [hshiftProfile, hroot]
    _ = thetaProfileLogShift a
          (canonicalThetaCoefficientProfile alpha hzero) x -
        (centeredThetaLogMellinMultiplier alpha a •
          canonicalThetaCoefficientProfile alpha hzero) x := by
      rw [hshift]
      simpa using hsmul.symm
    _ = (thetaProfileLogShift a
          (canonicalThetaCoefficientProfile alpha hzero) -
        centeredThetaLogMellinMultiplier alpha a •
          canonicalThetaCoefficientProfile alpha hzero) x := hsub.symm

/-! ## Interior cutoffs exhaust the completed Duhamel memory -/

/-- Natural interior overlap at cutoff depth `n` for a fixed positive Hat
step.  It is the concrete interval obtained from the two-cutoff
intersection. -/
def thetaDuhamelNaturalInteriorSet (a : ℝ) (n : ℕ) : Set ℝ :=
  Icc (-(n : ℝ) + a) (n : ℝ)

def thetaDuhamelNaturalInteriorFunction
    (n : ℕ) (alpha : ℂ) (a : ℝ) :
    ℝ → ContinuousThetaCAPCoefficientFiber :=
  (thetaDuhamelNaturalInteriorSet a n).indicator
    (thetaDuhamelEnergyFiber alpha a)

theorem thetaDuhamelNaturalInterior_aecover (a : ℝ) :
    AECover (volume : Measure ℝ) atTop
      (thetaDuhamelNaturalInteriorSet a) := by
  unfold thetaDuhamelNaturalInteriorSet
  have hlower : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  exact aecover_Icc
    (tendsto_atBot_add_const_right atTop a hlower)
    tendsto_natCast_atTop_atTop

theorem memLp_two_thetaDuhamelNaturalInteriorFunction
    (n : ℕ) (alpha : ℂ) (a : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    MemLp (thetaDuhamelNaturalInteriorFunction n alpha a) 2
      (volume : Measure ℝ) := by
  exact (memLp_two_thetaDuhamelEnergyFiber alpha a hzero).indicator
    measurableSet_Icc

theorem thetaDuhamelNaturalInteriorFunction_tendsto_ae
    (alpha : ℂ) (a : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto
        (fun n => thetaDuhamelNaturalInteriorFunction n alpha a x)
        atTop (nhds (thetaDuhamelEnergyFiber alpha a x)) := by
  exact (thetaDuhamelNaturalInterior_aecover a).ae_tendsto_indicator
    (thetaDuhamelEnergyFiber alpha a)

theorem thetaDuhamelNaturalInteriorFunction_unifIntegrable
    (alpha : ℂ) (a : ℝ) (hzero : centeredXiEEP alpha = 0) :
    UnifIntegrable
      (fun n => thetaDuhamelNaturalInteriorFunction n alpha a)
      2 (volume : Measure ℝ) := by
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ :=
    (unifIntegrable_const
      (p := (2 : ℝ≥0∞)) (ι := ℕ)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (memLp_two_thetaDuhamelEnergyFiber alpha a hzero)) hε
  refine ⟨δ, hδ, fun n s hs hμs => ?_⟩
  calc
    eLpNorm
        (s.indicator (thetaDuhamelNaturalInteriorFunction n alpha a))
        2 (volume : Measure ℝ) =
      eLpNorm
        ((thetaDuhamelNaturalInteriorSet a n).indicator
          (s.indicator (thetaDuhamelEnergyFiber alpha a)))
        2 (volume : Measure ℝ) := by
          congr 1
          funext x
          simp [thetaDuhamelNaturalInteriorFunction,
            indicator_indicator, inter_comm]
    _ ≤ eLpNorm
        (s.indicator (thetaDuhamelEnergyFiber alpha a))
        2 (volume : Measure ℝ) := eLpNorm_indicator_le _
    _ ≤ ENNReal.ofReal ε := hbound n s hs hμs

theorem thetaDuhamelNaturalInteriorFunction_unifTight
    (alpha : ℂ) (a : ℝ) (hzero : centeredXiEEP alpha = 0) :
    UnifTight
      (fun n => thetaDuhamelNaturalInteriorFunction n alpha a)
      2 (volume : Measure ℝ) := by
  intro ε hε
  obtain ⟨s, hμs, hbound⟩ :=
    (unifTight_const
      (p := (2 : ℝ≥0∞)) (ι := ℕ)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (memLp_two_thetaDuhamelEnergyFiber alpha a hzero)) hε
  refine ⟨s, hμs, fun n => ?_⟩
  calc
    eLpNorm
        (sᶜ.indicator (thetaDuhamelNaturalInteriorFunction n alpha a))
        2 (volume : Measure ℝ) =
      eLpNorm
        ((thetaDuhamelNaturalInteriorSet a n).indicator
          (sᶜ.indicator (thetaDuhamelEnergyFiber alpha a)))
        2 (volume : Measure ℝ) := by
          congr 1
          funext x
          simp [thetaDuhamelNaturalInteriorFunction,
            indicator_indicator, inter_comm]
    _ ≤ eLpNorm
        (sᶜ.indicator (thetaDuhamelEnergyFiber alpha a))
        2 (volume : Measure ℝ) := eLpNorm_indicator_le _
    _ ≤ ε := hbound n

theorem thetaDuhamelNaturalInteriorFunction_eLpNorm_tendsto
    (alpha : ℂ) (a : ℝ) (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n => eLpNorm
        (thetaDuhamelNaturalInteriorFunction n alpha a -
          thetaDuhamelEnergyFiber alpha a)
        2 (volume : Measure ℝ))
      atTop (nhds 0) := by
  exact tendsto_Lp_of_tendsto_ae
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun n =>
      (memLp_two_thetaDuhamelNaturalInteriorFunction
        n alpha a hzero).1)
    (memLp_two_thetaDuhamelEnergyFiber alpha a hzero)
    (thetaDuhamelNaturalInteriorFunction_unifIntegrable
      alpha a hzero)
    (thetaDuhamelNaturalInteriorFunction_unifTight alpha a hzero)
    (thetaDuhamelNaturalInteriorFunction_tendsto_ae alpha a)

def thetaDuhamelNaturalInteriorProfile
    (n : ℕ) (alpha : ℂ) (a : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    ContinuousThetaCAPCoefficientHilbert :=
  (memLp_two_thetaDuhamelNaturalInteriorFunction n alpha a hzero).toLp
    (thetaDuhamelNaturalInteriorFunction n alpha a)

theorem thetaDuhamelNaturalInteriorProfile_tendsto
    (alpha : ℂ) (a : ℝ) (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n => thetaDuhamelNaturalInteriorProfile n alpha a hzero)
      atTop (nhds (completedThetaDuhamelMemoryProfile alpha a hzero)) := by
  exact
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (thetaDuhamelNaturalInteriorFunction · alpha a)
      (fun n => memLp_two_thetaDuhamelNaturalInteriorFunction
        n alpha a hzero)
      (thetaDuhamelEnergyFiber alpha a)
      (memLp_two_thetaDuhamelEnergyFiber alpha a hzero)).2
        (thetaDuhamelNaturalInteriorFunction_eLpNorm_tendsto
          alpha a hzero)

/-! ## The full endpoint collars vanish in the same `L²` profile -/

def finiteThetaDuhamelScaleDefectProfile
    (n : ℕ) (alpha : ℂ) (a : ℝ) :
    ContinuousThetaCAPCoefficientHilbert :=
  thetaProfileLogShift a (finiteThetaEnergyProfile (n : ℝ) alpha) -
    centeredThetaLogMellinMultiplier alpha a •
      finiteThetaEnergyProfile (n : ℝ) alpha

theorem finiteThetaDuhamelScaleDefectProfile_tendsto
    (alpha : ℂ) (a : ℝ) (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n => finiteThetaDuhamelScaleDefectProfile n alpha a)
      atTop
      (nhds (completedThetaDuhamelMemoryProfile alpha a hzero)) := by
  have hprofile := finiteThetaEnergyProfile_nat_tendsto alpha hzero
  have hshift :=
    ((thetaProfileLogShift a).continuous.tendsto
      (canonicalThetaCoefficientProfile alpha hzero)).comp hprofile
  have hscaled := Tendsto.const_smul hprofile
    (centeredThetaLogMellinMultiplier alpha a)
  have hdefect := hshift.sub hscaled
  rw [completedThetaDuhamelMemoryProfile_eq_scaleDefect]
  exact hdefect

/-- The bundled endpoint collar is the difference between the full finite
scale defect and the interior Duhamel memory on the same coefficient
profile. -/
def finiteThetaDuhamelEndpointCollarProfile
    (n : ℕ) (alpha : ℂ) (a : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    ContinuousThetaCAPCoefficientHilbert :=
  finiteThetaDuhamelScaleDefectProfile n alpha a -
    thetaDuhamelNaturalInteriorProfile n alpha a hzero

/-- The two complete endpoint collars vanish in the full positive
coefficient-profile norm. -/
theorem finiteThetaDuhamelEndpointCollarProfile_tendsto_zero
    (alpha : ℂ) (a : ℝ) (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n => finiteThetaDuhamelEndpointCollarProfile n alpha a hzero)
      atTop (nhds 0) := by
  simpa [finiteThetaDuhamelEndpointCollarProfile] using
    (finiteThetaDuhamelScaleDefectProfile_tendsto alpha a hzero).sub
      (thetaDuhamelNaturalInteriorProfile_tendsto alpha a hzero)

theorem norm_finiteThetaDuhamelEndpointCollarProfile_tendsto_zero
    (alpha : ℂ) (a : ℝ) (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n => ‖finiteThetaDuhamelEndpointCollarProfile
        n alpha a hzero‖)
      atTop (nhds 0) := by
  simpa using
    (finiteThetaDuhamelEndpointCollarProfile_tendsto_zero
      alpha a hzero).norm

end

end NativeCanonicalEulerThetaDuhamelEndpointCompletion
end AnalyticEEP
end HatHull
end EEPRH
