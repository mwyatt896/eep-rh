import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedThetaRouter
import EEPRH.AnalyticEEP.NativeEulerMellinCAPAnalyticCompletion
import EEPRH.AnalyticEEP.NativeClassicalXiGlobalAgreement
import EEPRH.AnalyticEEP.NativeCenteredThetaXiNormalization

/-!
# Bilateral analytic completion of the authenticated theta/CAP router

This file completes the unconditional two-chart analytic construction at the
integral Hat hierarchy cuts.

* the lower primitive is normalized at `-infinity`;
* the upper primitive is normalized at `+infinity`;
* both primitives have the same finite cell increment;
* both tails vanish at their native ends;
* their cut-independent mismatch is the full centered-theta Mellin transform;
* the already proved weighted `L²` Hat collars converge independently to the
  completed native Xi readout.

The final cross-carrier comparison is explicit.  It is exactly the identity
saying that the differentiated centered-theta transform equals the completed
Euler/Xi boundary.  `NativeCenteredThetaXiNormalization` now proves that
identity from primitive theta reciprocity, genuine bilateral convergence,
the Euler-half-plane calculation, and analytic uniqueness.  The older
`CenteredThetaGaugeAnalyticLaws` interface remains only for compatibility
with the other gauge and boundary-mode fields.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPAnalyticCompletion

open scoped Topology QuadraticAlgebra
open Filter MeasureTheory Set
open ClassicalAnalyticLegalHierarchyState
open NativeBilateralThetaCAPSeam
open NativeClassicalXiGlobalAgreement
open NativeCenteredThetaGaugePencil
open NativeCenteredThetaXiNormalization
open NativeCompletedXiEEP
open NativeEulerCAPThetaTailGluing
open NativeEulerMellinCAPAnalyticCompletion
open NativeHedenmalmThetaGaugeCandidate
open NativeInfinitePoissonRenormalization
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane
open NativeXiMellinWeightedReadout

noncomputable section

/-- The centered theta seam is genuinely integrable for every complex
parameter; no analytic-law package is needed. -/
theorem centeredThetaMellinIntegrable_all
    (alpha : ℂ) :
    CenteredThetaMellinIntegrable alpha := by
  unfold CenteredThetaMellinIntegrable centeredThetaMellinIntegrand
  exact integrable_centeredThetaMellinDensity alpha

/-! ## Exact hierarchy cuts and analytic cells -/

/-- Logarithmic heat-time coordinate of an integral Hat hierarchy level. -/
def thetaCAPLogScale (level : ℤ) : ℝ :=
  Real.log (thetaHierarchyTime level)

/-- The logarithmic Hat clock is an affine function of the integral
hierarchy coordinate. -/
theorem thetaCAPLogScale_eq_affine (level : ℤ) :
    thetaCAPLogScale level =
      Real.log Real.pi +
        (2 * Real.log etaReal) * (level : ℝ) := by
  unfold thetaCAPLogScale thetaHierarchyTime thetaHierarchyScale
  rw [Real.log_mul (ne_of_gt Real.pi_pos)
    (ne_of_gt (Real.rpow_pos_of_pos etaReal_pos _))]
  rw [Real.log_rpow etaReal_pos]
  ring

/-- The integral Hat cuts exhaust positive logarithmic scale. -/
theorem thetaCAPLogScale_tendsto_atTop :
    Tendsto thetaCAPLogScale atTop atTop := by
  have hcoefficient : 0 < 2 * Real.log etaReal :=
    mul_pos (by norm_num) (Real.log_pos one_lt_etaReal)
  have hcast :
      Tendsto (fun level : ℤ => (level : ℝ)) atTop atTop :=
    tendsto_intCast_atTop_atTop
  have hscaled := hcast.const_mul_atTop hcoefficient
  have htranslated :=
    (tendsto_const_nhds : Tendsto
      (fun _level : ℤ => Real.log Real.pi) atTop
      (nhds (Real.log Real.pi))).add_atTop hscaled
  convert htranslated using 1
  funext level
  rw [thetaCAPLogScale_eq_affine]

/-- The same integral Hat cuts exhaust negative logarithmic scale. -/
theorem thetaCAPLogScale_tendsto_atBot :
    Tendsto thetaCAPLogScale atBot atBot := by
  have hcoefficient : 0 < 2 * Real.log etaReal :=
    mul_pos (by norm_num) (Real.log_pos one_lt_etaReal)
  have hcast :
      Tendsto (fun level : ℤ => (level : ℝ)) atBot atBot :=
    tendsto_intCast_atBot_iff.mpr tendsto_id
  have hscaled := hcast.const_mul_atBot hcoefficient
  have htranslated :=
    (tendsto_const_nhds : Tendsto
      (fun _level : ℤ => Real.log Real.pi) atBot
      (nhds (Real.log Real.pi))).add_atBot hscaled
  convert htranslated using 1
  funext level
  rw [thetaCAPLogScale_eq_affine]

/-- One oriented analytic hierarchy cell. -/
def centeredThetaCAPCellIntegral
    (alpha : ℂ) (level : ℤ) : ℂ :=
  ∫ x : ℝ in thetaCAPLogScale level..thetaCAPLogScale (level + 1),
    centeredThetaMellinIntegrand alpha x

/-- The lower primitive changes across one hierarchy cell by exactly the
cell integral. -/
theorem lowerPrimitive_succ_sub_eq_cellIntegral
    {alpha : ℂ}
    (hintegrable : CenteredThetaMellinIntegrable alpha)
    (level : ℤ) :
    centeredThetaLowerSeamPrimitive alpha
          (thetaCAPLogScale (level + 1)) -
        centeredThetaLowerSeamPrimitive alpha
          (thetaCAPLogScale level) =
      centeredThetaCAPCellIntegral alpha level := by
  unfold centeredThetaLowerSeamPrimitive centeredThetaCAPCellIntegral
  exact intervalIntegral.integral_Iic_sub_Iic
    hintegrable.integrableOn hintegrable.integrableOn

/-- The upper primitive has the same cell increment with the opposite
endpoint orientation. -/
theorem upperPrimitive_sub_succ_eq_cellIntegral
    {alpha : ℂ}
    (hintegrable : CenteredThetaMellinIntegrable alpha)
    (level : ℤ) :
    centeredThetaUpperPrimitive alpha
          (thetaCAPLogScale level) -
        centeredThetaUpperPrimitive alpha
          (thetaCAPLogScale (level + 1)) =
      centeredThetaCAPCellIntegral alpha level := by
  unfold centeredThetaUpperPrimitive centeredThetaCAPCellIntegral
  exact intervalIntegral.integral_Ioi_sub_Ioi'
    hintegrable.integrableOn hintegrable.integrableOn

/-! ## The two CAP collar charts -/

/-- Lower analytic collar chart, faithfully inserted into the native phase
carrier. -/
def lowerCAPCollarPrimitive
    (alpha : ℂ) (level : ℤ) : PhaseScalar :=
  complexToNativePhase
    (centeredThetaLowerSeamPrimitive alpha (thetaCAPLogScale level))

/-- Upper analytic collar chart, faithfully inserted into the native phase
carrier. -/
def upperCAPCollarPrimitive
    (alpha : ℂ) (level : ℤ) : PhaseScalar :=
  complexToNativePhase
    (centeredThetaUpperPrimitive alpha (thetaCAPLogScale level))

/-- Native phase value of one analytic hierarchy-cell integral. -/
def centeredThetaCAPCellPhase
    (alpha : ℂ) (level : ℤ) : PhaseScalar :=
  complexToNativePhase (centeredThetaCAPCellIntegral alpha level)

/-- The lower CAP chart realizes the analytic cell phase by a finite
difference. -/
theorem lowerCAPCollarPrimitive_succ_sub
    {alpha : ℂ}
    (hintegrable : CenteredThetaMellinIntegrable alpha)
    (level : ℤ) :
    lowerCAPCollarPrimitive alpha (level + 1) -
        lowerCAPCollarPrimitive alpha level =
      centeredThetaCAPCellPhase alpha level := by
  unfold lowerCAPCollarPrimitive centeredThetaCAPCellPhase
  rw [← map_sub]
  rw [lowerPrimitive_succ_sub_eq_cellIntegral hintegrable]

/-- The upper CAP chart realizes the same analytic cell phase in the reverse
endpoint orientation. -/
theorem upperCAPCollarPrimitive_sub_succ
    {alpha : ℂ}
    (hintegrable : CenteredThetaMellinIntegrable alpha)
    (level : ℤ) :
    upperCAPCollarPrimitive alpha level -
        upperCAPCollarPrimitive alpha (level + 1) =
      centeredThetaCAPCellPhase alpha level := by
  unfold upperCAPCollarPrimitive centeredThetaCAPCellPhase
  rw [← map_sub]
  rw [upperPrimitive_sub_succ_eq_cellIntegral hintegrable]

/-! ## Tail vanishing -/

/-- The lower native CAP chart vanishes at the negative hierarchy tail. -/
theorem lowerCAPCollarPrimitive_tendsto_zero
    (alpha : ℂ) :
    Tendsto (lowerCAPCollarPrimitive alpha) atBot (nhds 0) := by
  have hprimitive :=
    (centeredThetaLowerSeamPrimitive_tendsto_zero alpha).comp
      thetaCAPLogScale_tendsto_atBot
  have hmap :=
    (NativeClassicalXiAgreement.complexToNativePhaseCLM.continuous.tendsto 0).comp
      hprimitive
  change Tendsto
    (fun level => complexToNativePhase
      (centeredThetaLowerSeamPrimitive alpha
        (thetaCAPLogScale level))) atBot (nhds 0)
  convert hmap using 1
  · funext level
    simp only [Function.comp_apply,
      NativeClassicalXiAgreement.complexToNativePhaseCLM_apply]
  · simp

/-- The upper native CAP chart vanishes at the positive hierarchy tail. -/
theorem upperCAPCollarPrimitive_tendsto_zero
    (alpha : ℂ) :
    Tendsto (upperCAPCollarPrimitive alpha) atTop (nhds 0) := by
  have hprimitive :=
    (centeredThetaUpperPrimitive_tendsto_zero alpha).comp
      thetaCAPLogScale_tendsto_atTop
  have hmap :=
    (NativeClassicalXiAgreement.complexToNativePhaseCLM.continuous.tendsto 0).comp
      hprimitive
  change Tendsto
    (fun level => complexToNativePhase
      (centeredThetaUpperPrimitive alpha
        (thetaCAPLogScale level))) atTop (nhds 0)
  convert hmap using 1
  · funext level
    simp only [Function.comp_apply,
      NativeClassicalXiAgreement.complexToNativePhaseCLM_apply]
  · simp

/-! ## The cut-independent exterior seam -/

/-- Mismatch between the lower and upper analytic CAP charts at one cut. -/
def analyticCAPExteriorMismatch
    (alpha : ℂ) (level : ℤ) : PhaseScalar :=
  lowerCAPCollarPrimitive alpha level +
    upperCAPCollarPrimitive alpha level

/-- At every cut the exterior mismatch is the full bilateral centered-theta
Mellin transform. -/
theorem analyticCAPExteriorMismatch_eq_mellinTransform
    {alpha : ℂ}
    (hintegrable : CenteredThetaMellinIntegrable alpha)
    (level : ℤ) :
    analyticCAPExteriorMismatch alpha level =
      complexToNativePhase (centeredThetaMellinTransform alpha) := by
  unfold analyticCAPExteriorMismatch lowerCAPCollarPrimitive
    upperCAPCollarPrimitive
  rw [← map_add]
  rw [centeredThetaLowerSeamPrimitive_eq]
  rw [← centeredThetaMellinTransform_eq_lower_add_upper
    hintegrable (thetaCAPLogScale level)]

/-- The exterior mismatch is independent of the hierarchy cut. -/
theorem analyticCAPExteriorMismatch_cut_independent
    {alpha : ℂ}
    (hintegrable : CenteredThetaMellinIntegrable alpha)
    (left right : ℤ) :
    analyticCAPExteriorMismatch alpha left =
      analyticCAPExteriorMismatch alpha right := by
  rw [analyticCAPExteriorMismatch_eq_mellinTransform hintegrable,
    analyticCAPExteriorMismatch_eq_mellinTransform hintegrable]

/-! ## Comparison with the independently constructed Euler/Xi boundary -/

/-- Native centered Xi boundary in the phase carrier. -/
def centeredXiCAPBoundary (alpha : ℂ) : PhaseScalar :=
  complexToNativePhase (centeredXiEEP alpha)

/-- The centered Xi boundary at the spectral parameter `(sigma,tau)` is the
outer boundary projected from the intrinsic Euler CAP current. -/
theorem centeredXiCAPBoundary_eq_intrinsicCAPOuterBoundary
    (sigma tau : ℝ) :
    centeredXiCAPBoundary (centeredSpectralParameter sigma tau) =
      intrinsicCAPOuterBoundary sigma tau := by
  unfold centeredXiCAPBoundary
  rw [centeredXiEEP_centeredSpectralParameter]
  rw [intrinsicCAPOuterBoundary_eq_nativeXiEEP]
  rw [nativeXiEEP_eq_complexToNativePhase_eepXi]
  congr 2
  unfold NativeClassicalEulerAgreement.classicalSpectralPoint
  ring

/-- Under the explicit centered-theta Mellin identity, the analytic mismatch
is exactly the intrinsic Euler/Xi CAP boundary at every hierarchy cut. -/
theorem analyticCAPExteriorMismatch_eq_intrinsicCAPOuterBoundary
    (laws : CenteredThetaGaugeAnalyticLaws)
    (sigma tau : ℝ)
    (hintegrable :
      CenteredThetaMellinIntegrable
        (centeredSpectralParameter sigma tau))
    (level : ℤ) :
    2 * analyticCAPExteriorMismatch
        (centeredSpectralParameter sigma tau) level =
      intrinsicCAPOuterBoundary sigma tau := by
  rw [analyticCAPExteriorMismatch_eq_mellinTransform hintegrable]
  rw [← centeredXiCAPBoundary_eq_intrinsicCAPOuterBoundary]
  unfold centeredXiCAPBoundary
  have hmap := congrArg complexToNativePhase
    (laws.mellin_identity
      (centeredSpectralParameter sigma tau))
  simpa [normalizedCenteredThetaMellinTransform,
    map_mul, map_ofNat] using hmap

/-- The two-chart analytic CAP seam equals the intrinsic Euler/Xi boundary
unconditionally.  The former `CenteredThetaGaugeAnalyticLaws.mellin_identity`
premise has been discharged by the explicit centered theta normalization
theorem. -/
theorem analyticCAPExteriorMismatch_eq_intrinsicCAPOuterBoundary_unconditional
    (sigma tau : ℝ)
    (level : ℤ) :
    2 * analyticCAPExteriorMismatch
        (centeredSpectralParameter sigma tau) level =
      intrinsicCAPOuterBoundary sigma tau := by
  rw [analyticCAPExteriorMismatch_eq_mellinTransform
    (centeredThetaMellinIntegrable_all
      (centeredSpectralParameter sigma tau))]
  rw [← centeredXiCAPBoundary_eq_intrinsicCAPOuterBoundary]
  unfold centeredXiCAPBoundary
  have hmap := congrArg complexToNativePhase
    (normalizedCenteredThetaMellinTransform_eq_centeredXiEEP_apply
      (centeredSpectralParameter sigma tau))
  simpa [normalizedCenteredThetaMellinTransform,
    map_mul, map_ofNat] using hmap

/-- The exact cross-carrier comparison required to close the intended
analytic router without assuming any zero or critical-line statement. -/
def CenteredThetaXiCAPComparison : Prop :=
  ∀ alpha : ℂ,
    normalizedCenteredThetaMellinTransform alpha = centeredXiEEP alpha

/-- The formerly bundled analytic law supplies the exact comparison and no
stronger zero-location conclusion is needed for this implication. -/
theorem centeredThetaXiCAPComparison_of_analyticLaws
    (laws : CenteredThetaGaugeAnalyticLaws) :
    CenteredThetaXiCAPComparison :=
  laws.mellin_identity

/-- The exact cross-carrier comparison is now a proved theorem rather than
an analytic-law premise. -/
theorem centeredThetaXiCAPComparison_proved :
    CenteredThetaXiCAPComparison :=
  normalizedCenteredThetaMellinTransform_eq_centeredXiEEP_apply

/-- Conversely, a direct proof of the cross-carrier comparison is exactly
the Mellin field needed by the existing analytic-law interface. -/
theorem centeredThetaXiCAPComparison_iff_mellinIdentity :
    CenteredThetaXiCAPComparison ↔
      (∀ alpha : ℂ,
        normalizedCenteredThetaMellinTransform alpha = centeredXiEEP alpha) := by
  rfl

/-! ## Independent weighted L2 completion -/

/-- The weighted Mellin Hat collars already give an unconditional analytic
completion to the native Xi readout.  This theorem records it beside the
two-chart seam so the remaining boundary is a comparison of two completed
constructions, not a missing convergence theorem. -/
theorem weightedHatCompletion_is_unconditional
    (sigma tau : ℝ) :
    Tendsto (finiteHatMellinCollarState sigma tau) atTop
        (nhds (weightedPairedMellinL2State sigma tau)) ∧
      Tendsto (finiteHatMellinTailState sigma tau) atTop (nhds 0) ∧
      Tendsto (finiteHatNativeXiReadout sigma tau) atTop
        (nhds (nativeXiEEP sigma tau)) := by
  exact ⟨
    finiteHatMellinCollarState_tendsto sigma tau,
    finiteHatMellinTailState_tendsto_zero sigma tau,
    finiteHatNativeXiReadout_tendsto sigma tau⟩

end

end NativeEulerCAPAnalyticCompletion
end AnalyticEEP
end HatHull
end EEPRH
