import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaCanonicalSourceCutoff
import EEPRH.AnalyticEEP.NativeContinuousThetaNondegenerateChiralBoundaryRelation

/-!
# Finite canonical theta intertwining before completion

This file combines the concrete theta source cutoff with the existing
parameter-independent source-separated CAP generator.  At every finite
logarithmic cutoff it proves the exact bulk equation

`generator = -alpha * energy`.

The equality is then transported through the profile-faithful Hat synthesis.
No Xi zero is required for the local differential identity.  A zero enters
only when identifying the two chiral energy channels with the canonical
closed theta state.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaFiniteIntertwining

open MeasureTheory Set
open NativeCenteredThetaModeDifferential
open NativeBilateralThetaCAPSeam
open NativeContinuousThetaBilateralSourcePort
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaNondegenerateChiralBoundaryRelation
open NativeContinuousThetaOffDiagonalSourcePort
open NativeContinuousThetaSeamCompression
open NativeContinuousThetaXiZeroSourceCarrier
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeDivisionFreeThetaCAPPencil
open NativeHedenmalmThetaGaugeCandidate
open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-! ## A transport jet not requiring a derivative of the open source role -/

/-- The affine theta transport first jet.  The bulk generator reads only
the visible and reservoir derivatives; the open source derivative is a
boundary datum and is set to zero here. -/
def thetaAffineTransportRoleFirst
    (alpha visible source : ℂ) : ContinuousThetaRoleFiber :=
  coupledThetaSourceStateRoleFiber
    (CoupledThetaSourceState.diagonal
      (-Complex.I * alpha * visible + source) 0)

/-- Lower and upper affine transport jets in the native CAP coefficient
fibre. -/
def bilateralThetaAffineTransportFirst
    (alpha : ℂ) (x : ℝ) : ContinuousThetaCAPCoefficientFiber :=
  WithLp.toLp 2 ![
    thetaAffineTransportRoleFirst alpha
      (centeredThetaMode alpha x) (centeredThetaKernelComplex x),
    thetaAffineTransportRoleFirst alpha
      (centeredThetaUpperMode alpha x) (centeredThetaKernelComplex x)]

/-- The source-separated bulk generator obeys the exact spectral equation
on the explicit bilateral theta transport, before any zero is assumed. -/
theorem sourceSeparatedEnergyGenerator_bilateralTheta_affineFirst
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ) :
    sourceSeparatedEnergyGeneratorCoefficientJet pairDerivative
        (bilateralThetaSourceCoefficientState alpha x)
        (bilateralThetaAffineTransportFirst alpha x) =
      (-alpha) • eraseThetaSourceCoefficientFiber
        (bilateralThetaSourceCoefficientState alpha x) := by
  apply PiLp.ext
  intro channel
  fin_cases channel
  · change
      sourceSeparatedEnergyGeneratorRoleJet pairDerivative
          (coupledThetaSourceStateRoleFiber
            (lowerCoupledThetaSourceState alpha x))
          (thetaAffineTransportRoleFirst alpha
            (centeredThetaMode alpha x)
            (centeredThetaKernelComplex x)) =
        (-alpha) • eraseThetaSourceRoleFiber
          (coupledThetaSourceStateRoleFiber
            (lowerCoupledThetaSourceState alpha x))
    apply sourceSeparatedEnergyGeneratorRoleJet_diagonal_of_transport
    rfl
  · change
      sourceSeparatedEnergyGeneratorRoleJet pairDerivative
          (coupledThetaSourceStateRoleFiber
            (upperCoupledThetaSourceState alpha x))
          (thetaAffineTransportRoleFirst alpha
            (centeredThetaUpperMode alpha x)
            (centeredThetaKernelComplex x)) =
        (-alpha) • eraseThetaSourceRoleFiber
          (coupledThetaSourceStateRoleFiber
            (upperCoupledThetaSourceState alpha x))
    apply sourceSeparatedEnergyGeneratorRoleJet_diagonal_of_transport
    rfl

/-! ## Finite logarithmic cutoff profiles -/

/-- A reusable compact-cutoff `L²` theorem for continuous finite-dimensional
CAP profiles. -/
theorem memLp_two_indicator_Icc_of_continuous
    (radius : ℝ)
    (profile : ℝ → ContinuousThetaCAPCoefficientFiber)
    (hprofile : Continuous profile) :
    MemLp ((Icc (-radius) radius).indicator profile) 2
      (volume : Measure ℝ) := by
  have hbounded :
      BddAbove ((fun x => ‖profile x‖) '' Icc (-radius) radius) :=
    isCompact_Icc.bddAbove_image hprofile.norm.continuousOn
  obtain ⟨bound, hbound⟩ := hbounded
  have hrestricted :
      MemLp profile 2
        ((volume : Measure ℝ).restrict (Icc (-radius) radius)) := by
    apply MemLp.of_bound hprofile.aestronglyMeasurable.restrict bound
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hbound ⟨x, hx, rfl⟩
  exact (memLp_indicator_iff_restrict measurableSet_Icc).2 hrestricted

/-- Continuity of the explicit bilateral full source state. -/
theorem continuous_bilateralThetaSourceCoefficientState
    (alpha : ℂ) :
    Continuous (bilateralThetaSourceCoefficientState alpha) := by
  have hlower : Continuous (centeredThetaMode alpha) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hasDerivAt_centeredThetaMode alpha x).continuousAt
  have hupper : Continuous (centeredThetaUpperMode alpha) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hasDerivAt_centeredThetaUpperMode alpha x).continuousAt
  have hkernel : Continuous centeredThetaKernelComplex :=
    differentiable_centeredThetaKernelComplex.continuous
  unfold bilateralThetaSourceCoefficientState
    coupledThetaSourceStateRoleFiber
    lowerCoupledThetaSourceState upperCoupledThetaSourceState
    CoupledThetaSourceState.diagonal
  fun_prop

/-- Continuity of the source-erased positive-energy coefficient profile. -/
theorem continuous_erasedBilateralThetaSource
    (alpha : ℂ) :
    Continuous (fun x =>
      eraseThetaSourceCoefficientFiber
        (bilateralThetaSourceCoefficientState alpha x)) := by
  exact
    (LinearMap.continuous_of_finiteDimensional
      eraseThetaSourceCoefficientFiber).comp
        (continuous_bilateralThetaSourceCoefficientState alpha)

/-- Finite positive-energy cutoff of the bilateral theta current. -/
def finiteThetaEnergyFunction
    (radius : ℝ) (alpha : ℂ) :
    ℝ → ContinuousThetaCAPCoefficientFiber :=
  (Icc (-radius) radius).indicator fun x =>
    eraseThetaSourceCoefficientFiber
      (bilateralThetaSourceCoefficientState alpha x)

theorem memLp_two_finiteThetaEnergyFunction
    (radius : ℝ) (alpha : ℂ) :
    MemLp (finiteThetaEnergyFunction radius alpha) 2
      (volume : Measure ℝ) := by
  exact memLp_two_indicator_Icc_of_continuous radius _
    (continuous_erasedBilateralThetaSource alpha)

/-- Bundled finite positive-energy theta profile. -/
def finiteThetaEnergyProfile
    (radius : ℝ) (alpha : ℂ) :
    ContinuousThetaCAPCoefficientHilbert :=
  (memLp_two_finiteThetaEnergyFunction radius alpha).toLp
    (finiteThetaEnergyFunction radius alpha)

/-- Finite cutoff of the source-separated generator output. -/
def finiteThetaGeneratorFunction
    (pairDerivative radius : ℝ) (alpha : ℂ) :
    ℝ → ContinuousThetaCAPCoefficientFiber :=
  (Icc (-radius) radius).indicator fun x =>
    sourceSeparatedEnergyGeneratorCoefficientJet pairDerivative
      (bilateralThetaSourceCoefficientState alpha x)
      (bilateralThetaAffineTransportFirst alpha x)

/-- The exact finite source-routing identity.  All source terms are removed
by the authenticated bulk/port split, not by assuming a Xi zero. -/
theorem finiteThetaGeneratorFunction_eq
    (pairDerivative radius : ℝ) (alpha : ℂ) :
    finiteThetaGeneratorFunction pairDerivative radius alpha =
      fun x => (-alpha) • finiteThetaEnergyFunction radius alpha x := by
  funext x
  by_cases hx : x ∈ Icc (-radius) radius
  · simp [finiteThetaGeneratorFunction, finiteThetaEnergyFunction, hx,
      sourceSeparatedEnergyGenerator_bilateralTheta_affineFirst]
  · simp [finiteThetaGeneratorFunction, finiteThetaEnergyFunction, hx]

theorem memLp_two_finiteThetaGeneratorFunction
    (pairDerivative radius : ℝ) (alpha : ℂ) :
    MemLp (finiteThetaGeneratorFunction pairDerivative radius alpha) 2
      (volume : Measure ℝ) := by
  rw [finiteThetaGeneratorFunction_eq]
  exact (memLp_two_finiteThetaEnergyFunction radius alpha).const_smul
    (-alpha)

/-- Bundled finite source-separated generator profile. -/
def finiteThetaGeneratorProfile
    (pairDerivative radius : ℝ) (alpha : ℂ) :
    ContinuousThetaCAPCoefficientHilbert :=
  (memLp_two_finiteThetaGeneratorFunction pairDerivative radius alpha).toLp
    (finiteThetaGeneratorFunction pairDerivative radius alpha)

/-- The pointwise finite identity survives bundling in the Hilbert carrier. -/
theorem finiteThetaGeneratorProfile_eq
    (pairDerivative radius : ℝ) (alpha : ℂ) :
    finiteThetaGeneratorProfile pairDerivative radius alpha =
      (-alpha) • finiteThetaEnergyProfile radius alpha := by
  apply Lp.ext (μ := volume)
  filter_upwards [
    (memLp_two_finiteThetaGeneratorFunction
      pairDerivative radius alpha).coeFn_toLp,
    (memLp_two_finiteThetaEnergyFunction
      radius alpha).coeFn_toLp,
    Lp.coeFn_smul (-alpha) (finiteThetaEnergyProfile radius alpha)]
      with x hgenerator henergy hsmul
  rw [show finiteThetaGeneratorProfile pairDerivative radius alpha x =
      finiteThetaGeneratorFunction pairDerivative radius alpha x by
        simpa [finiteThetaGeneratorProfile] using hgenerator]
  rw [finiteThetaGeneratorFunction_eq]
  calc
    (-alpha) • finiteThetaEnergyFunction radius alpha x =
        (-alpha) • finiteThetaEnergyProfile radius alpha x := by
      exact congrArg (fun z => (-alpha) • z)
        (by simpa [finiteThetaEnergyProfile] using henergy.symm)
    _ = ((-alpha) • finiteThetaEnergyProfile radius alpha) x := by
      exact hsmul.symm

/-! ## Profile-faithful Hat intertwining -/

/-- Authenticated Hat insertion commutes exactly with the finite
source-separated theta generator. -/
theorem thetaProfileHatJ_finiteThetaGenerator
    (depth : ℕ) (pairDerivative radius : ℝ) (alpha : ℂ) :
    thetaProfileHatJ depth
        (finiteThetaGeneratorProfile pairDerivative radius alpha) =
      (-alpha) • thetaProfileHatJ depth
        (finiteThetaEnergyProfile radius alpha) := by
  rw [finiteThetaGeneratorProfile_eq]
  exact map_smul _ _ _

/-! ## Identification with the canonical closed theta current at a Xi zero -/

/-- At a centered Xi zero, the finite positive-energy current is literally
the cutoff of the canonical closed theta coefficient state.  This is where
the exterior seam enters; the local affine transport theorem above did not
need it. -/
theorem finiteThetaEnergyFunction_eq_closed_of_centeredXi
    (radius : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    finiteThetaEnergyFunction radius alpha =
      (Icc (-radius) radius).indicator fun x =>
        closedThetaEnergyCoefficientFiber
          (centeredThetaMode alpha x) := by
  funext x
  by_cases hx : x ∈ Icc (-radius) radius
  · simp [finiteThetaEnergyFunction, hx,
      erase_bilateralThetaSourceCoefficientState_of_centeredXi
        alpha x hzero]
  · simp [finiteThetaEnergyFunction, hx]

/-- Consequently the finite generator is the canonical closed theta current
multiplied by the centered spectral coefficient. -/
theorem finiteThetaGeneratorFunction_eq_closed_of_centeredXi
    (pairDerivative radius : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    finiteThetaGeneratorFunction pairDerivative radius alpha =
      fun x => (-alpha) •
        ((Icc (-radius) radius).indicator fun y =>
          closedThetaEnergyCoefficientFiber
            (centeredThetaMode alpha y)) x := by
  rw [finiteThetaGeneratorFunction_eq,
    finiteThetaEnergyFunction_eq_closed_of_centeredXi radius alpha hzero]

/-- The canonical finite closed-theta equation after authenticated Hat
insertion.  The theorem identifies the exact state transported by the Hat
tower; it does not infer graph admission for a separate self-adjoint
operator. -/
theorem thetaProfileHatJ_finiteClosedThetaGenerator
    (depth : ℕ) (pairDerivative radius : ℝ) (alpha : ℂ)
    (hzero : centeredXiEEP alpha = 0) :
    thetaProfileHatJ depth
        (finiteThetaGeneratorProfile pairDerivative radius alpha) =
      (-alpha) • thetaProfileHatJ depth
        (finiteThetaEnergyProfile radius alpha) := by
  exact thetaProfileHatJ_finiteThetaGenerator
    depth pairDerivative radius alpha

end

end NativeProfileFaithfulHatThetaFiniteIntertwining
end AnalyticEEP
end HatHull
end EEPRH
