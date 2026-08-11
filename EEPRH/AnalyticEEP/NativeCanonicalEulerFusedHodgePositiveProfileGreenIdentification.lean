import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgePositiveOccurrenceProfileReduction

/-!
# Identify the positive profile pairing with the concrete CAP Green form

The fused positive occurrence correlation has already been reduced to one
pairing of complete logarithmic-scale profiles.  Here that pairing is
identified with the integral of the independently constructed cross-role
CAP Green form.  The identification is pointwise and finite-cutoff: the
theta source occupies the source coordinate, the Euler--theta scale defect
occupies the source-erased energy coordinates, and the fixed cross-role
injection converts their positive CAP pairing into the Green boundary form.

No Xi zero, endpoint admission, sign assertion, critical-line statement, or
RH premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerFusedHodgePositiveProfileGreenIdentification

open MeasureTheory Set
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeFullThetaSourceOccurrenceGreen
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeCanonicalEulerFusedHodgePositiveOccurrenceProfileReduction
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFullHodgeThetaProfileBridge
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCrossRoleBoundaryPort
open NativeContinuousThetaXiZeroSourceCarrier
open NativeChiralCAPFiberHilbertLift
open NativeProfileFaithfulHatThetaCanonicalSourceCutoff
open NativeProfileFaithfulHatThetaFiniteIntertwining
open NativeThetaProfileLogShift

noncomputable section

/-! ## Explicit finite-cutoff scale defect -/

/-- Pointwise representative of the completed finite theta scale defect. -/
def fusedThetaScaleDefectFunction
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) (x : ℝ) :
    ContinuousThetaCAPCoefficientFiber :=
  finiteThetaEnergyFunction cutoff.radius
        (cutoffCenteredParameter cutoff.toThetaCutoff) (x - a) -
    scalar • finiteThetaEnergyFunction cutoff.radius
      (cutoffCenteredParameter cutoff.toThetaCutoff) x

/-- The bundled profile defect represents the explicit pointwise defect
almost everywhere. -/
theorem fusedThetaProfileScaleDefect_ae
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) :
    fusedThetaProfileScaleDefect cutoff a scalar =ᵐ[volume]
      fusedThetaScaleDefectFunction cutoff a scalar := by
  let alpha := cutoffCenteredParameter cutoff.toThetaCutoff
  have henergy :
      finiteThetaEnergyProfile cutoff.radius alpha =ᵐ[volume]
        finiteThetaEnergyFunction cutoff.radius alpha :=
    (memLp_two_finiteThetaEnergyFunction
      cutoff.radius alpha).coeFn_toLp
  have henergyShift :
      ∀ᵐ x ∂(volume : Measure ℝ),
        finiteThetaEnergyProfile cutoff.radius alpha (x - a) =
          finiteThetaEnergyFunction cutoff.radius alpha (x - a) :=
    (logScaleTranslateMap_measurePreserving a).quasiMeasurePreserving.ae
      henergy
  filter_upwards [
      Lp.coeFn_sub
        (thetaProfileLogShift a
          (finiteThetaEnergyProfile cutoff.radius alpha))
        (scalar • finiteThetaEnergyProfile cutoff.radius alpha),
      thetaProfileLogShift_ae a
        (finiteThetaEnergyProfile cutoff.radius alpha),
      henergyShift,
      Lp.coeFn_smul scalar
        (finiteThetaEnergyProfile cutoff.radius alpha),
      henergy] with x hsub hshift hshiftEnergy hsmul hxEnergy
  unfold fusedThetaProfileScaleDefect fusedThetaEnergyProfile
    NativeCanonicalEulerFullHodgeThetaProfileBridge.cutoffThetaEnergyProfile
    fusedThetaScaleDefectFunction
  change
    (thetaProfileLogShift a
          (finiteThetaEnergyProfile cutoff.radius alpha) -
        scalar • finiteThetaEnergyProfile cutoff.radius alpha) x = _
  rw [hsub]
  change
    (thetaProfileLogShift a
        (finiteThetaEnergyProfile cutoff.radius alpha)) x -
      (scalar • finiteThetaEnergyProfile cutoff.radius alpha) x = _
  rw [hshift, hshiftEnergy, hsmul]
  change
    finiteThetaEnergyFunction cutoff.radius alpha (x - a) -
        scalar • finiteThetaEnergyProfile cutoff.radius alpha x = _
  rw [hxEnergy]

/-- The fused source profile has the canonical explicit source-cutoff
representative. -/
theorem fusedThetaSourceProfile_ae
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau) :
    fusedThetaSourceProfile cutoff =ᵐ[volume]
      thetaKernelSourceCutoffFunction cutoff.radius := by
  unfold fusedThetaSourceProfile
    NativeCanonicalEulerFullHodgeThetaProfileBridge.cutoffThetaSourceProfile
  exact thetaKernelSourceCutoffProfile_ae cutoff.radius

/-- Applying the fixed cross-role injection to the fused source profile has
the corresponding explicit pointwise representative. -/
theorem fusedCrossRoleThetaSourceProfile_ae
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau) :
    fusedCrossRoleThetaSourceProfile cutoff =ᵐ[volume]
      fun x => crossRoleSourceInjection
        (thetaKernelSourceCutoffFunction cutoff.radius x) := by
  filter_upwards [
      crossRoleSourceInjectionProfileCLM_ae
        (fusedThetaSourceProfile cutoff),
      fusedThetaSourceProfile_ae cutoff] with x hinjection hsource
  unfold fusedCrossRoleThetaSourceProfile
  rw [hinjection, hsource]

/-! ## Pointwise source/energy separation -/

@[simp]
theorem eraseThetaSourceCoefficientFiber_thetaKernelSourceCutoffFunction
    (radius x : ℝ) :
    eraseThetaSourceCoefficientFiber
        (thetaKernelSourceCutoffFunction radius x) = 0 := by
  by_cases hx : x ∈ Icc (-radius) radius
  · simp [thetaKernelSourceCutoffFunction,
      thetaKernelSourceCoefficientFiber, thetaKernelSourceRoleFiber,
      eraseThetaSourceCoefficientFiber, eraseThetaSourceRoleFiber, hx]
  · simp [thetaKernelSourceCutoffFunction, hx]

@[simp]
theorem eraseThetaSourceCoefficientFiber_finiteThetaEnergyFunction
    (radius : ℝ) (alpha : ℂ) (x : ℝ) :
    eraseThetaSourceCoefficientFiber
        (finiteThetaEnergyFunction radius alpha x) =
      finiteThetaEnergyFunction radius alpha x := by
  by_cases hx : x ∈ Icc (-radius) radius
  · simp [finiteThetaEnergyFunction, eraseThetaSourceCoefficientFiber,
      eraseThetaSourceRoleFiber, hx]
  · simp [finiteThetaEnergyFunction, hx]

@[simp]
theorem eraseThetaSourceCoefficientFiber_fusedThetaScaleDefectFunction
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) (x : ℝ) :
    eraseThetaSourceCoefficientFiber
        (fusedThetaScaleDefectFunction cutoff a scalar x) =
      fusedThetaScaleDefectFunction cutoff a scalar x := by
  simp [fusedThetaScaleDefectFunction, map_sub, map_smul]

/-! ## The pointwise positive Green identity -/

/-- The real positive pairing between the source-erased scale defect and the
injected theta source is exactly the real cross-role Green boundary form. -/
theorem positivePairing_fusedThetaDefect_crossRoleSource_eq_green
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) (x : ℝ) :
    (inner ℂ
      (continuousThetaCAPPositiveFiberCLM
        (fusedThetaScaleDefectFunction cutoff a scalar x))
      (continuousThetaCAPPositiveFiberCLM
        (crossRoleSourceInjection
          (thetaKernelSourceCutoffFunction cutoff.radius x)))).re =
      (crossRoleBoundaryGreenForm
        (thetaKernelSourceCutoffFunction cutoff.radius x)
        (fusedThetaScaleDefectFunction cutoff a scalar x)).re := by
  have hgreen := sourceInjection_green_eq_crossRoleBoundaryGreenForm
    (thetaKernelSourceCutoffFunction cutoff.radius x)
    (fusedThetaScaleDefectFunction cutoff a scalar x)
  simp only [
    eraseThetaSourceCoefficientFiber_thetaKernelSourceCutoffFunction,
    eraseThetaSourceCoefficientFiber_fusedThetaScaleDefectFunction,
    map_zero, inner_zero_left, sub_zero] at hgreen
  change
    (inner ℂ
      (capFiberPositiveEmbedding ContinuousThetaRoleFiber
        (fusedThetaScaleDefectFunction cutoff a scalar x))
      (capFiberPositiveEmbedding ContinuousThetaRoleFiber
        (crossRoleSourceInjection
          (thetaKernelSourceCutoffFunction cutoff.radius x)))).re = _
  rw [← inner_conj_symm]
  rw [Complex.conj_re, hgreen]

/-! ## The finite Green integral -/

/-- Concrete same-current finite CAP Green boundary response. -/
def fusedCrossRoleThetaGreenIntegral
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) : ℝ :=
  ∫ x : ℝ,
    (crossRoleBoundaryGreenForm
      (thetaKernelSourceCutoffFunction cutoff.radius x)
      (fusedThetaScaleDefectFunction cutoff a scalar x)).re

/-- The positive continuous-profile correlation is exactly the integral of
the concrete cross-role Green form. -/
theorem positiveProfileCorrelation_eq_greenIntegral
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) :
    (inner ℂ
      (continuousThetaCAPPositiveEmbedding
        (fusedThetaProfileScaleDefect cutoff a scalar))
      (continuousThetaCAPPositiveEmbedding
        (fusedCrossRoleThetaSourceProfile cutoff))).re =
      fusedCrossRoleThetaGreenIntegral cutoff a scalar := by
  rw [MeasureTheory.L2.inner_def]
  have hintegrable := MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
    (continuousThetaCAPPositiveEmbedding
      (fusedThetaProfileScaleDefect cutoff a scalar))
    (continuousThetaCAPPositiveEmbedding
      (fusedCrossRoleThetaSourceProfile cutoff))
  change
    RCLike.re
      (∫ x : ℝ,
        inner ℂ
          ((continuousThetaCAPPositiveEmbedding
            (fusedThetaProfileScaleDefect cutoff a scalar)) x)
          ((continuousThetaCAPPositiveEmbedding
            (fusedCrossRoleThetaSourceProfile cutoff)) x)) = _
  rw [← integral_re hintegrable]
  unfold fusedCrossRoleThetaGreenIntegral
  apply integral_congr_ae
  filter_upwards [
      continuousThetaCAPPositiveEmbedding_ae
        (fusedThetaProfileScaleDefect cutoff a scalar),
      continuousThetaCAPPositiveEmbedding_ae
        (fusedCrossRoleThetaSourceProfile cutoff),
      fusedThetaProfileScaleDefect_ae cutoff a scalar,
      fusedCrossRoleThetaSourceProfile_ae cutoff] with
      x hpositiveDefect hpositiveSource hdefect hsource
  rw [hpositiveDefect, hpositiveSource, hdefect, hsource]
  exact positivePairing_fusedThetaDefect_crossRoleSource_eq_green
    cutoff a scalar x

/-- Hence the full occurrence-level normal correlation is the stationary-H
incidence coefficient times the concrete CAP Green integral. -/
theorem fusedPositiveCrossRoleThetaSourceNormalCorrelation_eq_greenIntegral
    {sigma tau : ℝ}
    (cutoff : NativeCanonicalEulerFusedHodgeCarrier.FusedHodgeThetaCutoff
      sigma tau)
    (a : ℝ) (scalar : ℂ) :
    fusedPositiveCrossRoleThetaSourceNormalCorrelation cutoff a scalar =
      4 * stationaryHSourceIncidenceCoefficient *
        fusedCrossRoleThetaGreenIntegral cutoff a scalar := by
  rw [fusedPositiveCrossRoleThetaSourceNormalCorrelation_eq_profile,
    positiveProfileCorrelation_eq_greenIntegral]

end

end NativeCanonicalEulerFusedHodgePositiveProfileGreenIdentification
end AnalyticEEP
end HatHull
end EEPRH
