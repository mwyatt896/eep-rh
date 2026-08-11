import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceSystemNode
import EEPRH.AnalyticEEP.NativeCenteredThetaKernelRegularity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Canonical finite theta source in the profile-faithful Hat port

The source-aware Hat system node is defined on the positive logarithmic
`L²` carrier.  This file puts the *actual* affine theta source `K` into that
port at every finite logarithmic cutoff.  The construction uses only the
published differentiated-theta kernel and the authenticated stationary `H`
occurrence; it is independent of the spectral parameter and of any Xi-zero
hypothesis.

The key identity proves that the source component of the explicit bilateral
theta state is exactly this cutoff profile.  Thus the source inserted into
the Hat detail channel is not a freely chosen witness.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaCanonicalSourceCutoff

open MeasureTheory Set
open NativeCenteredThetaKernelRegularity
open NativeContinuousThetaBilateralSourcePort
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaOffDiagonalSourcePort
open NativeContinuousThetaSeamCompression
open NativeContinuousThetaXiZeroSourceCarrier
open NativeDivisionFreeThetaCAPPencil
open NativeProfileFaithfulHatThetaSynthesis
open NativeProfileFaithfulHatThetaScaleMemoryColligation
open NativeProfileFaithfulHatThetaSourceSystemNode

noncomputable section

/-! ## The parameter-independent theta source profile -/

/-- One source-only role fibre. -/
def thetaKernelSourceRoleFiber (x : ℝ) : ContinuousThetaRoleFiber :=
  WithLp.toLp 2 ![0, centeredThetaKernelComplex x, 0]

/-- The same affine theta source in the two oppositely oriented CAP
channels. -/
def thetaKernelSourceCoefficientFiber
    (x : ℝ) : ContinuousThetaCAPCoefficientFiber :=
  WithLp.toLp 2 ![
    thetaKernelSourceRoleFiber x,
    thetaKernelSourceRoleFiber x]

@[simp] theorem thetaKernelSourceRoleFiber_apply_zero (x : ℝ) :
    WithLp.ofLp (thetaKernelSourceRoleFiber x) 0 = 0 := by
  rfl

@[simp] theorem thetaKernelSourceRoleFiber_apply_one (x : ℝ) :
    WithLp.ofLp (thetaKernelSourceRoleFiber x) 1 =
      centeredThetaKernelComplex x := by
  rfl

@[simp] theorem thetaKernelSourceRoleFiber_apply_two (x : ℝ) :
    WithLp.ofLp (thetaKernelSourceRoleFiber x) 2 = 0 := by
  rfl

@[simp] theorem thetaKernelSourceCoefficientFiber_apply_zero (x : ℝ) :
    WithLp.ofLp (thetaKernelSourceCoefficientFiber x) 0 =
      thetaKernelSourceRoleFiber x := by
  rfl

@[simp] theorem thetaKernelSourceCoefficientFiber_apply_one (x : ℝ) :
    WithLp.ofLp (thetaKernelSourceCoefficientFiber x) 1 =
      thetaKernelSourceRoleFiber x := by
  rfl

/-- The genuine theta source varies continuously in logarithmic scale. -/
theorem continuous_thetaKernelSourceCoefficientFiber :
    Continuous thetaKernelSourceCoefficientFiber := by
  have hkernel : Continuous centeredThetaKernelComplex :=
    differentiable_centeredThetaKernelComplex.continuous
  unfold thetaKernelSourceCoefficientFiber thetaKernelSourceRoleFiber
  fun_prop

/-- Finite logarithmic cutoff of the genuine theta source. -/
def thetaKernelSourceCutoffFunction (radius : ℝ) :
    ℝ → ContinuousThetaCAPCoefficientFiber :=
  (Icc (-radius) radius).indicator
    thetaKernelSourceCoefficientFiber

/-- Every finite cutoff of the genuine theta source is square-integrable.
This is a compact-support theorem, not a spectral-admission premise. -/
theorem memLp_two_thetaKernelSourceCutoffFunction
    (radius : ℝ) :
    MemLp (thetaKernelSourceCutoffFunction radius) 2
      (volume : Measure ℝ) := by
  have hcontinuous :
      Continuous thetaKernelSourceCoefficientFiber :=
    continuous_thetaKernelSourceCoefficientFiber
  have hbounded :
      BddAbove
        ((fun x => ‖thetaKernelSourceCoefficientFiber x‖) ''
          Icc (-radius) radius) := by
    exact isCompact_Icc.bddAbove_image
      hcontinuous.norm.continuousOn
  obtain ⟨bound, hbound⟩ := hbounded
  have hrestricted :
      MemLp thetaKernelSourceCoefficientFiber 2
        ((volume : Measure ℝ).restrict (Icc (-radius) radius)) := by
    apply MemLp.of_bound hcontinuous.aestronglyMeasurable.restrict bound
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hbound ⟨x, hx, rfl⟩
  exact
    (memLp_indicator_iff_restrict measurableSet_Icc).2 hrestricted

/-- Bundled finite-cutoff theta source in the exact profile Hilbert space
used by the Hat system node. -/
def thetaKernelSourceCutoffProfile (radius : ℝ) :
    ContinuousThetaCAPCoefficientHilbert :=
  (memLp_two_thetaKernelSourceCutoffFunction radius).toLp
    (thetaKernelSourceCutoffFunction radius)

/-- The bundled cutoff represents its explicit source function almost
everywhere. -/
theorem thetaKernelSourceCutoffProfile_ae
    (radius : ℝ) :
    thetaKernelSourceCutoffProfile radius =ᵐ[volume]
      thetaKernelSourceCutoffFunction radius :=
  (memLp_two_thetaKernelSourceCutoffFunction radius).coeFn_toLp

/-- Every cutoff with positive radius contains a genuinely nonzero theta
source.  This is an `L²` statement: if the bundled profile vanished, then
its explicit representative would vanish almost everywhere on the open
interior of the cutoff.  Continuity and positivity of the theta kernel
would then force its central value to vanish, a contradiction. -/
theorem thetaKernelSourceCutoffProfile_ne_zero
    {radius : ℝ} (hradius : 0 < radius) :
    thetaKernelSourceCutoffProfile radius ≠ 0 := by
  intro hzero
  have hprofileZero :
      (thetaKernelSourceCutoffProfile radius :
          ℝ → ContinuousThetaCAPCoefficientFiber) =ᵐ[volume]
        (0 : ℝ → ContinuousThetaCAPCoefficientFiber) := by
    rw [hzero]
    exact Lp.coeFn_zero _ _ _
  have hfunctionZero :
      thetaKernelSourceCutoffFunction radius =ᵐ[volume]
        (0 : ℝ → ContinuousThetaCAPCoefficientFiber) :=
    (thetaKernelSourceCutoffProfile_ae radius).symm.trans hprofileZero
  have hkernelZeroAE :
      thetaKernelSourceCoefficientFiber =ᵐ[
          (volume : Measure ℝ).restrict (Ioo (-radius) radius)]
        (0 : ℝ → ContinuousThetaCAPCoefficientFiber) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hfunctionZero] with x hx hzeroAt
    simpa [thetaKernelSourceCutoffFunction, hx.1.le, hx.2.le] using hzeroAt
  have hkernelZeroOn :
      EqOn thetaKernelSourceCoefficientFiber
        (0 : ℝ → ContinuousThetaCAPCoefficientFiber)
        (Ioo (-radius) radius) :=
    Measure.eqOn_open_of_ae_eq hkernelZeroAE isOpen_Ioo
      continuous_thetaKernelSourceCoefficientFiber.continuousOn
      continuous_const.continuousOn
  have hzeroMem : (0 : ℝ) ∈ Ioo (-radius) radius := by
    constructor <;> linarith
  have hfiberZero : thetaKernelSourceCoefficientFiber 0 = 0 :=
    hkernelZeroOn hzeroMem
  have hroleZero := congrArg
    (fun fiber : ContinuousThetaCAPCoefficientFiber =>
      WithLp.ofLp fiber 0) hfiberZero
  have hsourceZero := congrArg
    (fun fiber : ContinuousThetaRoleFiber => WithLp.ofLp fiber 1) hroleZero
  have hkernel : centeredThetaKernelComplex 0 ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr
      (centeredThetaLogKernel_pos 0).ne'
  exact hkernel hsourceZero

/-! ## Exact identification with the bilateral theta source port -/

/-- Removing the energy roles from the source-retaining bilateral theta
state leaves exactly the parameter-independent source profile `K`. -/
theorem bilateralThetaSource_sub_erasure_eq_thetaKernelSource
    (alpha : ℂ) (x : ℝ) :
    bilateralThetaSourceCoefficientState alpha x -
        eraseThetaSourceCoefficientFiber
          (bilateralThetaSourceCoefficientState alpha x) =
      thetaKernelSourceCoefficientFiber x := by
  apply PiLp.ext
  intro channel
  fin_cases channel <;>
    apply PiLp.ext <;>
    intro role <;>
    fin_cases role <;>
    simp [bilateralThetaSourceCoefficientState,
      coupledThetaSourceStateRoleFiber,
      lowerCoupledThetaSourceState,
      upperCoupledThetaSourceState,
      CoupledThetaSourceState.diagonal,
      eraseThetaSourceCoefficientFiber,
      eraseThetaSourceRoleFiber,
      thetaKernelSourceCoefficientFiber,
      thetaKernelSourceRoleFiber]

/-- The same identity after finite cutoff. -/
theorem bilateralThetaSourceCutoff_sub_erasure
    (radius : ℝ) (alpha : ℂ) (x : ℝ) :
    thetaKernelSourceCutoffFunction radius x =
      (Icc (-radius) radius).indicator
        (fun y =>
          bilateralThetaSourceCoefficientState alpha y -
            eraseThetaSourceCoefficientFiber
              (bilateralThetaSourceCoefficientState alpha y)) x := by
  by_cases hx : x ∈ Icc (-radius) radius
  · simp [thetaKernelSourceCutoffFunction, hx,
      bilateralThetaSource_sub_erasure_eq_thetaKernelSource]
  · simp [thetaKernelSourceCutoffFunction, hx]

/-! ## The canonical finite source-aware Hat node -/

/-- Insert the genuine finite theta source into the authenticated Hat detail
port over an arbitrary coherent parent profile. -/
def canonicalThetaSourceSystemNodeInput
    (radius : ℝ)
    (parent : ThetaProfileParentHilbert 0) :
    ThetaProfileScaleMemoryState 0 :=
  thetaSourceSystemNodeInput parent
    (thetaKernelSourceCutoffProfile radius)

/-- Its lossless source-routed output. -/
def canonicalThetaSourceSystemNodeOutput
    (radius : ℝ)
    (parent : ThetaProfileParentHilbert 0) :
    ThetaProfileScaleMemoryState 0 :=
  thetaSourceSystemNodeOutput parent
    (thetaKernelSourceCutoffProfile radius)

/-- Exact system-node equation for the actual cutoff theta source. -/
theorem canonicalThetaSourceSystemNode_eq
    (radius : ℝ)
    (parent : ThetaProfileParentHilbert 0) :
    thetaProfileScaleMemoryColligation 0
        (canonicalThetaSourceSystemNodeInput radius parent) =
      canonicalThetaSourceSystemNodeOutput radius parent := by
  exact thetaSourceSystemNode_eq parent
    (thetaKernelSourceCutoffProfile radius)

/-- Exact positive energy conservation for the actual cutoff theta source. -/
theorem canonicalThetaSourceSystemNode_energy
    (radius : ℝ)
    (parent : ThetaProfileParentHilbert 0) :
    ThetaProfileScaleMemoryState.energy
        (canonicalThetaSourceSystemNodeOutput radius parent) =
      ThetaProfileScaleMemoryState.energy
        (canonicalThetaSourceSystemNodeInput radius parent) := by
  exact thetaSourceSystemNode_energy parent
    (thetaKernelSourceCutoffProfile radius)

end

end NativeProfileFaithfulHatThetaCanonicalSourceCutoff
end AnalyticEEP
end HatHull
end EEPRH
