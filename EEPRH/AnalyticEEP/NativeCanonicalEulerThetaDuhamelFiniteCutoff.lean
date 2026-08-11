import EEPRH.AnalyticEEP.NativeCanonicalEulerThetaDuhamelEndpointCompletion

/-!
# Zero-free finite Duhamel profiles

The pointwise finite Duhamel partition is unconditional, but the first
bundling of its interior profile reused whole-line `L²` integrability at a
centered Xi zero.  A finite cutoff does not need that hypothesis: its
interior is supported in the compact root interval and its coefficient
function is continuous.

This file supplies the missing finite-level separation.  The interior and
endpoint profiles are defined for every spectral parameter.  At a positive
scale step they agree exactly with the earlier zero-specialized profiles;
the zero hypothesis is used only later, for the completed whole-line limit.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerThetaDuhamelFiniteCutoff

open MeasureTheory Set
open NativeCanonicalEulerThetaDuhamelEndpointCollars
open NativeCanonicalEulerThetaDuhamelEndpointCompletion
open NativeCanonicalEulerThetaDuhamelScaleMemory
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaXiZeroSourceCarrier
open NativeFiniteThetaMellinTranslationCovariance
open NativeProfileFaithfulHatThetaFiniteIntertwining
open NativeThetaProfileLogShift

noncomputable section

/-! ## Continuity and compact-cutoff integrability -/

theorem continuous_bilateralThetaEnergyFunction (alpha : ℂ) :
    Continuous (bilateralThetaEnergyFunction alpha) := by
  unfold bilateralThetaEnergyFunction
  exact
    (LinearMap.continuous_of_finiteDimensional
      eraseThetaSourceCoefficientFiber).comp
        (continuous_bilateralThetaSourceCoefficientState alpha)

theorem continuous_thetaDuhamelEnergyFiber (alpha : ℂ) (a : ℝ) :
    Continuous (thetaDuhamelEnergyFiber alpha a) := by
  have hfun :
      thetaDuhamelEnergyFiber alpha a =
        fun x => bilateralThetaEnergyFunction alpha (x - a) -
          centeredThetaLogMellinMultiplier alpha a •
            bilateralThetaEnergyFunction alpha x := by
    funext x
    exact (bilateralThetaEnergy_shift_sub_multiplier_eq_duhamel
      alpha a x).symm
  rw [hfun]
  exact
    ((continuous_bilateralThetaEnergyFunction alpha).comp
      (continuous_id.sub continuous_const)).sub
        ((continuous_bilateralThetaEnergyFunction alpha).const_smul
          (centeredThetaLogMellinMultiplier alpha a))

/-- A reusable finite-support `L²` lemma.  The set may be smaller than the
root cutoff; only measurability and containment in that compact interval are
needed. -/
theorem memLp_two_indicator_of_continuous_of_subset_Icc
    (s : Set ℝ) (hs : MeasurableSet s) (radius : ℝ)
    (hsubset : s ⊆ Icc (-radius) radius)
    (profile : ℝ → ContinuousThetaCAPCoefficientFiber)
    (hprofile : Continuous profile) :
    MemLp (s.indicator profile) 2 (volume : Measure ℝ) := by
  have hbig :=
    memLp_two_indicator_Icc_of_continuous radius profile hprofile
  have hsmall := hbig.indicator hs
  exact hsmall.ae_eq (Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ s
    · simp [hx, hsubset hx]
    · simp [hx])

theorem memLp_two_finiteThetaDuhamelInteriorFunction
    (radius : ℝ) (alpha : ℂ) (a : ℝ) :
    MemLp (finiteThetaDuhamelInteriorFunction radius alpha a) 2
      (volume : Measure ℝ) := by
  unfold finiteThetaDuhamelInteriorFunction
  exact memLp_two_indicator_of_continuous_of_subset_Icc
    (thetaDuhamelInteriorSet radius a)
    (measurableSet_thetaDuhamelInteriorSet radius a) radius
    (fun _ hx => hx.1) (thetaDuhamelEnergyFiber alpha a)
    (continuous_thetaDuhamelEnergyFiber alpha a)

/-! ## Zero-free finite profiles -/

/-- The genuine finite interval Duhamel memory, bundled without a zero
hypothesis. -/
def finiteThetaDuhamelInteriorProfile
    (radius : ℝ) (alpha : ℂ) (a : ℝ) :
    ContinuousThetaCAPCoefficientHilbert :=
  (memLp_two_finiteThetaDuhamelInteriorFunction radius alpha a).toLp
    (finiteThetaDuhamelInteriorFunction radius alpha a)

/-- The exposed endpoint collar is defined as the exact remainder of the
unconditional finite scale defect after removing the unconditional finite
interior. -/
def finiteThetaDuhamelEndpointProfile
    (n : ℕ) (alpha : ℂ) (a : ℝ) :
    ContinuousThetaCAPCoefficientHilbert :=
  finiteThetaDuhamelScaleDefectProfile n alpha a -
    finiteThetaDuhamelInteriorProfile (n : ℝ) alpha a

theorem finiteThetaDuhamelScaleDefectProfile_eq_interior_add_endpoint
    (n : ℕ) (alpha : ℂ) (a : ℝ) :
    finiteThetaDuhamelScaleDefectProfile n alpha a =
      finiteThetaDuhamelInteriorProfile (n : ℝ) alpha a +
        finiteThetaDuhamelEndpointProfile n alpha a := by
  unfold finiteThetaDuhamelEndpointProfile
  abel

/-! ## Agreement with the earlier zero-specialized carrier -/

theorem thetaDuhamelNaturalInteriorSet_eq_finiteInterior
    (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    thetaDuhamelNaturalInteriorSet a n =
      thetaDuhamelInteriorSet (n : ℝ) a := by
  ext x
  simp only [thetaDuhamelNaturalInteriorSet, thetaDuhamelInteriorSet,
    mem_Icc, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hlower, hupper⟩
    constructor
    · constructor <;> linarith
    · constructor <;> linarith
  · rintro ⟨⟨hlower, hupper⟩, hshiftLower, hshiftUpper⟩
    constructor <;> linarith

theorem finiteThetaDuhamelInteriorProfile_eq_natural
    (n : ℕ) (alpha : ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hzero : NativeHedenmalmThetaGaugeCandidate.centeredXiEEP alpha = 0) :
    finiteThetaDuhamelInteriorProfile (n : ℝ) alpha a =
      thetaDuhamelNaturalInteriorProfile n alpha a hzero := by
  apply Lp.ext (μ := volume)
  filter_upwards [
    (memLp_two_finiteThetaDuhamelInteriorFunction (n : ℝ) alpha a).coeFn_toLp,
    (memLp_two_thetaDuhamelNaturalInteriorFunction
      n alpha a hzero).coeFn_toLp] with x hfinite hnatural
  rw [show finiteThetaDuhamelInteriorProfile (n : ℝ) alpha a x =
      finiteThetaDuhamelInteriorFunction (n : ℝ) alpha a x by
    simpa [finiteThetaDuhamelInteriorProfile] using hfinite]
  rw [show thetaDuhamelNaturalInteriorProfile n alpha a hzero x =
      thetaDuhamelNaturalInteriorFunction n alpha a x by
    simpa [thetaDuhamelNaturalInteriorProfile] using hnatural]
  rw [thetaDuhamelNaturalInteriorFunction,
    thetaDuhamelNaturalInteriorSet_eq_finiteInterior n a ha]
  rfl

theorem finiteThetaDuhamelEndpointProfile_eq_zeroSpecialized
    (n : ℕ) (alpha : ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hzero : NativeHedenmalmThetaGaugeCandidate.centeredXiEEP alpha = 0) :
    finiteThetaDuhamelEndpointProfile n alpha a =
      finiteThetaDuhamelEndpointCollarProfile n alpha a hzero := by
  unfold finiteThetaDuhamelEndpointProfile
    finiteThetaDuhamelEndpointCollarProfile
  rw [finiteThetaDuhamelInteriorProfile_eq_natural n alpha a ha hzero]

end

end NativeCanonicalEulerThetaDuhamelFiniteCutoff
end AnalyticEEP
end HatHull
end EEPRH
