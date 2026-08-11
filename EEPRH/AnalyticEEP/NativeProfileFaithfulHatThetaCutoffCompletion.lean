import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaFiniteIntertwining
import Mathlib.MeasureTheory.Function.UnifTight
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Completion of the canonical finite theta cutoffs

The finite source-aware construction is carried on compact logarithmic
windows.  This file proves that, at a centered Xi zero, those windows converge
in the actual positive `L²` coefficient carrier to the already constructed
canonical closed theta profile.  The proof uses only the independent
two-sided theta `L²` estimate, an almost-everywhere covering by symmetric
intervals, and Vitali convergence.

The completed spectral equation is therefore preserved by every fixed-depth
profile-faithful Hat insertion.  This is a completion theorem; it does not
identify the result with the graph of a separately defined self-adjoint
operator.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaCutoffCompletion

open Filter MeasureTheory Set Topology
open scoped ENNReal
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeContinuousThetaXiZeroL2Mode
open NativeHedenmalmThetaGaugeCandidate
open NativeProfileFaithfulHatThetaFiniteIntertwining
open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-- The complete closed-theta coefficient function before bundling. -/
def canonicalClosedThetaCoefficientFunction
    (alpha : ℂ) : ℝ → ContinuousThetaCAPCoefficientFiber :=
  fun x => closedThetaEnergyCoefficientFiber
    (centeredThetaMode alpha x)

/-- At a centered Xi zero the complete coefficient function is square
integrable. -/
theorem memLp_two_canonicalClosedThetaCoefficientFunction
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    MemLp (canonicalClosedThetaCoefficientFunction alpha) 2
      (volume : Measure ℝ) := by
  apply (Lp.memLp (canonicalThetaCoefficientProfile alpha hzero)).ae_eq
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

/-- Symmetric natural logarithmic cutoff. -/
def thetaNaturalCutoffSet (n : ℕ) : Set ℝ :=
  Icc (-(n : ℝ)) (n : ℝ)

/-- Canonical closed theta profile on one symmetric cutoff. -/
def canonicalClosedThetaCutoffFunction
    (n : ℕ) (alpha : ℂ) :
    ℝ → ContinuousThetaCAPCoefficientFiber :=
  (thetaNaturalCutoffSet n).indicator
    (canonicalClosedThetaCoefficientFunction alpha)

theorem memLp_two_canonicalClosedThetaCutoffFunction
    (n : ℕ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    MemLp (canonicalClosedThetaCutoffFunction n alpha) 2
      (volume : Measure ℝ) := by
  exact
    (memLp_two_canonicalClosedThetaCoefficientFunction alpha hzero).indicator
      measurableSet_Icc

/-- The symmetric intervals cover the real line almost everywhere. -/
theorem thetaNaturalCutoff_aecover :
    AECover (volume : Measure ℝ) atTop thetaNaturalCutoffSet := by
  unfold thetaNaturalCutoffSet
  exact aecover_Icc
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop

/-- Pointwise almost-everywhere convergence of the symmetric cutoffs. -/
theorem canonicalClosedThetaCutoffFunction_tendsto_ae
    (alpha : ℂ) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto
        (fun n => canonicalClosedThetaCutoffFunction n alpha x)
        atTop
        (nhds (canonicalClosedThetaCoefficientFunction alpha x)) := by
  exact thetaNaturalCutoff_aecover.ae_tendsto_indicator
    (canonicalClosedThetaCoefficientFunction alpha)

/-- The cutoff family is uniformly integrable because every member is a
restriction of one `L²` function. -/
theorem canonicalClosedThetaCutoffFunction_unifIntegrable
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    UnifIntegrable (fun n => canonicalClosedThetaCutoffFunction n alpha)
      2 (volume : Measure ℝ) := by
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ :=
    (unifIntegrable_const
      (p := (2 : ℝ≥0∞)) (ι := ℕ)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (memLp_two_canonicalClosedThetaCoefficientFunction alpha hzero)) hε
  refine ⟨δ, hδ, fun n s hs hμs => ?_⟩
  calc
    eLpNorm
        (s.indicator (canonicalClosedThetaCutoffFunction n alpha))
        2 (volume : Measure ℝ) =
      eLpNorm
        ((thetaNaturalCutoffSet n).indicator
          (s.indicator (canonicalClosedThetaCoefficientFunction alpha)))
        2 (volume : Measure ℝ) := by
          congr 1
          funext x
          simp [canonicalClosedThetaCutoffFunction,
            indicator_indicator, inter_comm]
    _ ≤ eLpNorm
        (s.indicator (canonicalClosedThetaCoefficientFunction alpha))
        2 (volume : Measure ℝ) := eLpNorm_indicator_le _
    _ ≤ ENNReal.ofReal ε := hbound n s hs hμs

/-- The cutoff family is uniformly tight for the same domination reason. -/
theorem canonicalClosedThetaCutoffFunction_unifTight
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    UnifTight (fun n => canonicalClosedThetaCutoffFunction n alpha)
      2 (volume : Measure ℝ) := by
  intro ε hε
  obtain ⟨s, hμs, hbound⟩ :=
    (unifTight_const
      (p := (2 : ℝ≥0∞)) (ι := ℕ)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (memLp_two_canonicalClosedThetaCoefficientFunction alpha hzero)) hε
  refine ⟨s, hμs, fun n => ?_⟩
  calc
    eLpNorm
        (sᶜ.indicator (canonicalClosedThetaCutoffFunction n alpha))
        2 (volume : Measure ℝ) =
      eLpNorm
        ((thetaNaturalCutoffSet n).indicator
          (sᶜ.indicator (canonicalClosedThetaCoefficientFunction alpha)))
        2 (volume : Measure ℝ) := by
          congr 1
          funext x
          simp [canonicalClosedThetaCutoffFunction,
            indicator_indicator, inter_comm]
    _ ≤ eLpNorm
        (sᶜ.indicator (canonicalClosedThetaCoefficientFunction alpha))
        2 (volume : Measure ℝ) := eLpNorm_indicator_le _
    _ ≤ ε := hbound n

/-- The explicit symmetric cutoffs converge in the `L²` seminorm. -/
theorem canonicalClosedThetaCutoffFunction_eLpNorm_tendsto
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n => eLpNorm
        (canonicalClosedThetaCutoffFunction n alpha -
          canonicalClosedThetaCoefficientFunction alpha)
        2 (volume : Measure ℝ))
      atTop (nhds 0) := by
  exact tendsto_Lp_of_tendsto_ae
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun n =>
      (memLp_two_canonicalClosedThetaCutoffFunction n alpha hzero).1)
    (memLp_two_canonicalClosedThetaCoefficientFunction alpha hzero)
    (canonicalClosedThetaCutoffFunction_unifIntegrable alpha hzero)
    (canonicalClosedThetaCutoffFunction_unifTight alpha hzero)
    (canonicalClosedThetaCutoffFunction_tendsto_ae alpha)

/-- Bundled symmetric cutoff in the positive coefficient Hilbert carrier. -/
def canonicalClosedThetaCutoffProfile
    (n : ℕ) (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    ContinuousThetaCAPCoefficientHilbert :=
  (memLp_two_canonicalClosedThetaCutoffFunction n alpha hzero).toLp
    (canonicalClosedThetaCutoffFunction n alpha)

/-- The bundled cutoffs converge to the canonical completed coefficient
profile. -/
theorem canonicalClosedThetaCutoffProfile_tendsto
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n => canonicalClosedThetaCutoffProfile n alpha hzero)
      atTop
      (nhds (canonicalThetaCoefficientProfile alpha hzero)) := by
  have htendsto :
      Tendsto
        (fun n => canonicalClosedThetaCutoffProfile n alpha hzero)
        atTop
        (nhds
          ((memLp_two_canonicalClosedThetaCoefficientFunction alpha hzero).toLp
            (canonicalClosedThetaCoefficientFunction alpha))) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (canonicalClosedThetaCutoffFunction · alpha)
      (fun n => memLp_two_canonicalClosedThetaCutoffFunction n alpha hzero)
      (canonicalClosedThetaCoefficientFunction alpha)
      (memLp_two_canonicalClosedThetaCoefficientFunction alpha hzero)).2
        (canonicalClosedThetaCutoffFunction_eLpNorm_tendsto alpha hzero)
  have hlimit :
      (memLp_two_canonicalClosedThetaCoefficientFunction alpha hzero).toLp
          (canonicalClosedThetaCoefficientFunction alpha) =
        canonicalThetaCoefficientProfile alpha hzero := by
    apply Lp.ext (μ := volume)
    filter_upwards [
      (memLp_two_canonicalClosedThetaCoefficientFunction alpha hzero).coeFn_toLp,
      ContinuousLinearMap.coeFn_compLpL
        closedThetaEnergyCoefficientFiberCLM
        (centeredThetaModeLp alpha hzero),
      (memLp_two_centeredThetaMode_of_centeredXi alpha hzero).coeFn_toLp]
        with x hleft hright hmode
    rw [show
      (memLp_two_canonicalClosedThetaCoefficientFunction alpha hzero).toLp
          (canonicalClosedThetaCoefficientFunction alpha) x =
        canonicalClosedThetaCoefficientFunction alpha x by
          simpa using hleft]
    rw [show canonicalThetaCoefficientProfile alpha hzero x =
        closedThetaEnergyCoefficientFiberCLM
          (centeredThetaModeLp alpha hzero x) by
      simpa [canonicalThetaCoefficientProfile,
        closedThetaEnergyCoefficientHilbert] using hright]
    change
      closedThetaEnergyCoefficientFiber (centeredThetaMode alpha x) =
        closedThetaEnergyCoefficientFiber
          (centeredThetaModeLp alpha hzero x)
    exact congrArg closedThetaEnergyCoefficientFiber hmode.symm
  rwa [hlimit] at htendsto

/-- Every fixed-depth authenticated Hat synthesis preserves the completed
cutoff limit. -/
theorem thetaProfileHatJ_canonicalClosedThetaCutoff_tendsto
    (depth : ℕ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n => thetaProfileHatJ depth
        (canonicalClosedThetaCutoffProfile n alpha hzero))
      atTop
      (nhds (thetaProfileHatJ depth
        (canonicalThetaCoefficientProfile alpha hzero))) := by
  exact
    ((thetaProfileHatJ depth).continuous.tendsto
      (canonicalThetaCoefficientProfile alpha hzero)).comp
        (canonicalClosedThetaCutoffProfile_tendsto alpha hzero)

/-! ## Completion of the finite source-separated spectral equation -/

/-- The finite current constructed from the affine source port is exactly
the canonical symmetric cutoff when the Xi seam closes. -/
theorem finiteThetaEnergyFunction_nat_eq_canonicalCutoff
    (n : ℕ) (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    finiteThetaEnergyFunction (n : ℝ) alpha =
      canonicalClosedThetaCutoffFunction n alpha := by
  change
    finiteThetaEnergyFunction (n : ℝ) alpha =
      (Icc (-(n : ℝ)) (n : ℝ)).indicator
        (fun x => closedThetaEnergyCoefficientFiber
          (centeredThetaMode alpha x))
  exact finiteThetaEnergyFunction_eq_closed_of_centeredXi
    (n : ℝ) alpha hzero

/-- Equality of the corresponding bundled `L²` cutoff states. -/
theorem finiteThetaEnergyProfile_nat_eq_canonicalCutoff
    (n : ℕ) (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    finiteThetaEnergyProfile (n : ℝ) alpha =
      canonicalClosedThetaCutoffProfile n alpha hzero := by
  apply Lp.ext (μ := volume)
  filter_upwards [
    (memLp_two_finiteThetaEnergyFunction (n : ℝ) alpha).coeFn_toLp,
    (memLp_two_canonicalClosedThetaCutoffFunction n alpha hzero).coeFn_toLp]
      with x hfinite hcanonical
  rw [show finiteThetaEnergyProfile (n : ℝ) alpha x =
      finiteThetaEnergyFunction (n : ℝ) alpha x by
    simpa [finiteThetaEnergyProfile] using hfinite]
  rw [show canonicalClosedThetaCutoffProfile n alpha hzero x =
      canonicalClosedThetaCutoffFunction n alpha x by
    simpa [canonicalClosedThetaCutoffProfile] using hcanonical]
  exact congrFun
    (finiteThetaEnergyFunction_nat_eq_canonicalCutoff n alpha hzero) x

/-- The actual finite source-erased energy states converge to the canonical
completed theta current. -/
theorem finiteThetaEnergyProfile_nat_tendsto
    (alpha : ℂ) (hzero : centeredXiEEP alpha = 0) :
    Tendsto (fun n : ℕ => finiteThetaEnergyProfile (n : ℝ) alpha)
      atTop (nhds (canonicalThetaCoefficientProfile alpha hzero)) := by
  exact
    (canonicalClosedThetaCutoffProfile_tendsto alpha hzero).congr'
      (Filter.Eventually.of_forall fun n =>
        (finiteThetaEnergyProfile_nat_eq_canonicalCutoff
          n alpha hzero).symm)

/-- The finite generators converge to `-alpha` times the completed canonical
theta current. -/
theorem finiteThetaGeneratorProfile_nat_tendsto
    (pairDerivative : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n : ℕ =>
        finiteThetaGeneratorProfile pairDerivative (n : ℝ) alpha)
      atTop
      (nhds ((-alpha) • canonicalThetaCoefficientProfile alpha hzero)) := by
  have hscaled :=
    Tendsto.const_smul
      (finiteThetaEnergyProfile_nat_tendsto alpha hzero) (-alpha)
  exact hscaled.congr'
    (Filter.Eventually.of_forall fun n =>
      (finiteThetaGeneratorProfile_eq
        pairDerivative (n : ℝ) alpha).symm)

/-- The completed finite spectral equation remains exact after any fixed
authenticated Hat insertion depth. -/
theorem thetaProfileHatJ_finiteThetaGenerator_nat_tendsto
    (depth : ℕ) (pairDerivative : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    Tendsto
      (fun n : ℕ => thetaProfileHatJ depth
        (finiteThetaGeneratorProfile pairDerivative (n : ℝ) alpha))
      atTop
      (nhds (thetaProfileHatJ depth
        ((-alpha) • canonicalThetaCoefficientProfile alpha hzero))) := by
  exact
    ((thetaProfileHatJ depth).continuous.tendsto
      ((-alpha) • canonicalThetaCoefficientProfile alpha hzero)).comp
        (finiteThetaGeneratorProfile_nat_tendsto
          pairDerivative alpha hzero)

end

end NativeProfileFaithfulHatThetaCutoffCompletion
end AnalyticEEP
end HatHull
end EEPRH
