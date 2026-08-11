import EEPRH.AnalyticEEP.NativeContinuousThetaXiZeroSourceCarrier
import EEPRH.AnalyticEEP.NativePositivePortLinearRelation
import EEPRH.AnalyticEEP.NativeContinuousThetaOrientedSourceQuotientAudit

/-!
# Nondegenerate chiral boundary relation: the finite bulk/port split

The oriented lower-minus-upper audit correctly cancels the affine theta
source, but it also vanishes on every duplicated jet.  This file implements
the first part of the nondegenerate repair: retain the full visible/source/
reservoir profile, move only the adjoint source return to a boundary port,
and keep the visible and reservoir coordinates in the positive CAP bulk.

The resulting bulk generator is parameter independent.  On either genuine
theta completion its two retained coordinates satisfy the same homogeneous
equation with parameter `alpha`; no Xi zero or critical-line premise is
needed for this local calculation.  A Xi zero is used only later to glue the
two chiral boundary traces.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaNondegenerateChiralBoundaryRelation

open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaDynamicPairReservoir
open NativeContinuousThetaOffDiagonalSourcePort
open NativeContinuousThetaSeamCompression
open NativeContinuousThetaSourceCouplingLift
open NativeContinuousThetaBilateralSourcePort
open NativeContinuousThetaXiZeroSourceCarrier
open NativeContinuousThetaXiZeroCanonicalCarrier
open NativeChiralCAPFiberHilbertLift
open NativeContinuousThetaOrientedSourceQuotientAudit
open NativeContinuousThetaNormalizedSourceBoundaryAudit
open NativeCenteredThetaKernelRegularity
open NativeCenteredThetaModeDifferential
open NativeDivisionFreeThetaCAPPencil
open NativeHedenmalmThetaGaugeCandidate

noncomputable section

/-! ## Parameter-independent separation of bulk and source return -/

/-- Visible bulk generator after the adjoint source-return row has been
placed at the boundary.  This is linear in the full three-role jet and does
not contain a spectral parameter. -/
def sourceSeparatedVisibleGeneratorJet
    (_visible visibleFirst source : ℂ) : ℂ :=
  -Complex.I * visibleFirst + Complex.I * source

/-- Reservoir bulk generator.  The affine source and primitive-pair
correction remain in the authenticated reservoir row. -/
def sourceSeparatedReservoirGeneratorJet
    (pairDerivative : ℝ)
    (visible source reservoir reservoirFirst : ℂ) : ℂ :=
  dynamicThetaPairReservoirGeneratorJet pairDerivative
      reservoir reservoirFirst +
    (-Complex.I * ((pairDerivative : ℂ) / 2) * visible +
      Complex.I * source)

/-- The positive bulk readout retains visible and reservoir and assigns zero
to the boundary-source slot.  The source is not discarded from the input
profile: it enters both bulk generator rows and the separate boundary maps. -/
def sourceSeparatedEnergyGeneratorRoleJet
    (pairDerivative : ℝ)
    (state firstDerivative : ContinuousThetaRoleFiber) :
    ContinuousThetaRoleFiber :=
  WithLp.toLp 2 ![
    sourceSeparatedVisibleGeneratorJet
      (WithLp.ofLp state 0) (WithLp.ofLp firstDerivative 0)
      (WithLp.ofLp state 1),
    0,
    sourceSeparatedReservoirGeneratorJet pairDerivative
      (WithLp.ofLp state 0) (WithLp.ofLp state 1)
      (WithLp.ofLp state 2) (WithLp.ofLp firstDerivative 2)
  ]

@[simp] theorem sourceSeparatedEnergyGeneratorRoleJet_apply_zero
    (pairDerivative : ℝ)
    (state firstDerivative : ContinuousThetaRoleFiber) :
    WithLp.ofLp
        (sourceSeparatedEnergyGeneratorRoleJet pairDerivative
          state firstDerivative) 0 =
      sourceSeparatedVisibleGeneratorJet
        (WithLp.ofLp state 0) (WithLp.ofLp firstDerivative 0)
        (WithLp.ofLp state 1) := by
  rfl

@[simp] theorem sourceSeparatedEnergyGeneratorRoleJet_apply_one
    (pairDerivative : ℝ)
    (state firstDerivative : ContinuousThetaRoleFiber) :
    WithLp.ofLp
        (sourceSeparatedEnergyGeneratorRoleJet pairDerivative
          state firstDerivative) 1 = 0 := by
  rfl

@[simp] theorem sourceSeparatedEnergyGeneratorRoleJet_apply_two
    (pairDerivative : ℝ)
    (state firstDerivative : ContinuousThetaRoleFiber) :
    WithLp.ofLp
        (sourceSeparatedEnergyGeneratorRoleJet pairDerivative
          state firstDerivative) 2 =
      sourceSeparatedReservoirGeneratorJet pairDerivative
        (WithLp.ofLp state 0) (WithLp.ofLp state 1)
        (WithLp.ofLp state 2) (WithLp.ofLp firstDerivative 2) := by
  rfl

/-- On a diagonal full profile satisfying the genuine affine theta
transport, the positive bulk generator is exactly `-alpha` times the
visible/reservoir energy state.  The source remains an input to the
generator; it is not quotiented. -/
theorem sourceSeparatedEnergyGeneratorRoleJet_diagonal_of_transport
    (pairDerivative : ℝ)
    (alpha visible visibleFirst source sourceFirst : ℂ)
    (htransport : visibleFirst = -Complex.I * alpha * visible + source) :
    sourceSeparatedEnergyGeneratorRoleJet pairDerivative
        (coupledThetaSourceStateRoleFiber
          (CoupledThetaSourceState.diagonal visible source))
        (coupledThetaSourceStateRoleFiber
          (CoupledThetaSourceState.diagonal visibleFirst sourceFirst)) =
      (-alpha) •
        eraseThetaSourceRoleFiber
          (coupledThetaSourceStateRoleFiber
            (CoupledThetaSourceState.diagonal visible source)) := by
  apply PiLp.ext
  intro role
  fin_cases role
  · simp [sourceSeparatedEnergyGeneratorRoleJet,
      sourceSeparatedVisibleGeneratorJet, eraseThetaSourceRoleFiber,
      coupledThetaSourceStateRoleFiber, CoupledThetaSourceState.diagonal,
      htransport]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [sourceSeparatedEnergyGeneratorRoleJet,
      eraseThetaSourceRoleFiber]
  · simp [sourceSeparatedEnergyGeneratorRoleJet,
      sourceSeparatedReservoirGeneratorJet,
      dynamicThetaPairReservoirGeneratorJet,
      eraseThetaSourceRoleFiber, coupledThetaSourceStateRoleFiber,
      CoupledThetaSourceState.diagonal, htransport]
    ring_nf
    rw [Complex.I_sq]
    ring

/-! ## Two chiral channels and the canonical theta profile -/

/-- Apply the source-separated bulk generator independently in the lower
and upper CAP channels. -/
def sourceSeparatedEnergyGeneratorCoefficientJet
    (pairDerivative : ℝ)
    (state firstDerivative : ContinuousThetaCAPCoefficientFiber) :
    ContinuousThetaCAPCoefficientFiber :=
  WithLp.toLp 2 ![
    sourceSeparatedEnergyGeneratorRoleJet pairDerivative
      (WithLp.ofLp state 0) (WithLp.ofLp firstDerivative 0),
    sourceSeparatedEnergyGeneratorRoleJet pairDerivative
      (WithLp.ofLp state 1) (WithLp.ofLp firstDerivative 1)
  ]

/-- The lower and upper source-state jets bundled in the native two-channel
CAP coefficient carrier. -/
def bilateralThetaSourceCoefficientStateFirst
    (alpha : ℂ) (x : ℝ) : ContinuousThetaCAPCoefficientFiber :=
  WithLp.toLp 2 ![
    coupledThetaSourceStateRoleFiber
      (lowerCoupledThetaSourceStateFirst alpha x),
    coupledThetaSourceStateRoleFiber
      (upperCoupledThetaSourceStateFirst alpha x)
  ]

/-- Before imposing any seam closure, each genuine theta completion already
obeys the same source-separated homogeneous bulk equation. -/
theorem sourceSeparatedEnergyGenerator_bilateralTheta
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ) :
    sourceSeparatedEnergyGeneratorCoefficientJet pairDerivative
        (bilateralThetaSourceCoefficientState alpha x)
        (bilateralThetaSourceCoefficientStateFirst alpha x) =
      (-alpha) • eraseThetaSourceCoefficientFiber
        (bilateralThetaSourceCoefficientState alpha x) := by
  apply PiLp.ext
  intro channel
  fin_cases channel
  · change
      sourceSeparatedEnergyGeneratorRoleJet pairDerivative
          (coupledThetaSourceStateRoleFiber
            (lowerCoupledThetaSourceState alpha x))
          (coupledThetaSourceStateRoleFiber
            (lowerCoupledThetaSourceStateFirst alpha x)) =
        (-alpha) • eraseThetaSourceRoleFiber
          (coupledThetaSourceStateRoleFiber
            (lowerCoupledThetaSourceState alpha x))
    apply sourceSeparatedEnergyGeneratorRoleJet_diagonal_of_transport
    simpa [centeredThetaKernelComplex] using
      (hasDerivAt_centeredThetaMode alpha x).deriv
  · change
      sourceSeparatedEnergyGeneratorRoleJet pairDerivative
          (coupledThetaSourceStateRoleFiber
            (upperCoupledThetaSourceState alpha x))
          (coupledThetaSourceStateRoleFiber
            (upperCoupledThetaSourceStateFirst alpha x)) =
        (-alpha) • eraseThetaSourceRoleFiber
          (coupledThetaSourceStateRoleFiber
            (upperCoupledThetaSourceState alpha x))
    apply sourceSeparatedEnergyGeneratorRoleJet_diagonal_of_transport
    simpa [centeredThetaKernelComplex] using
      (hasDerivAt_centeredThetaUpperMode alpha x).deriv

/-- At a centered-Xi zero the positive-energy coefficient readout is the
canonical closed theta carrier, while the source-separated bulk output is
its exact `-alpha` multiple. -/
theorem sourceSeparatedEnergyGenerator_canonical_of_centeredXi
    (pairDerivative : ℝ) (alpha : ℂ) (x : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    sourceSeparatedEnergyGeneratorCoefficientJet pairDerivative
        (bilateralThetaSourceCoefficientState alpha x)
        (bilateralThetaSourceCoefficientStateFirst alpha x) =
      (-alpha) •
        closedThetaEnergyCoefficientFiber
          (centeredThetaMode alpha x) := by
  rw [sourceSeparatedEnergyGenerator_bilateralTheta]
  rw [erase_bilateralThetaSourceCoefficientState_of_centeredXi
    alpha x hzero]

/-! ## Acceptance test: can the positive bulk use the oriented source seam? -/

/-- Green defect of the source-separated positive CAP bulk.  Unlike the
earlier oriented audit, the lower and upper bulk energies are combined by
the positive chiral embedding rather than subtracted. -/
def sourceSeparatedPositiveBulkGreenDefectJet
    (pairDerivative : ℝ)
    (leftState leftFirst rightState rightFirst :
      ContinuousThetaCAPCoefficientFiber) : ℂ :=
  inner ℂ
      (capFiberPositiveEmbedding ContinuousThetaRoleFiber
        (sourceSeparatedEnergyGeneratorCoefficientJet pairDerivative
          leftState leftFirst))
      (capFiberPositiveEmbedding ContinuousThetaRoleFiber
        (eraseThetaSourceCoefficientFiber rightState)) -
    inner ℂ
      (capFiberPositiveEmbedding ContinuousThetaRoleFiber
        (eraseThetaSourceCoefficientFiber leftState))
      (capFiberPositiveEmbedding ContinuousThetaRoleFiber
        (sourceSeparatedEnergyGeneratorCoefficientJet pairDerivative
          rightState rightFirst))

/-- One full three-role unit source state. -/
def unitSourceRoleState : ContinuousThetaRoleFiber :=
  WithLp.toLp 2 ![1, 1, 1]

/-- The same unit state in both chiral CAP channels. -/
def duplicatedUnitSourceCoefficientState :
    ContinuousThetaCAPCoefficientFiber :=
  WithLp.toLp 2 ![unitSourceRoleState, unitSourceRoleState]

/-- Zero first jet in both channels. -/
def zeroCoefficientFirstJet : ContinuousThetaCAPCoefficientFiber := 0

/-- The positive bulk does not inherit the signed source cancellation.  At
the closed duplicated unit source, its Green defect is nonzero even though
the lower-minus-upper source boundary flux is zero.

This is the finite acceptance test for the proposed wiring: positive bulk
addition and antisymmetric source cancellation cannot simply be juxtaposed
without one further cross-term in the boundary system. -/
theorem duplicated_unit_source_positiveBulk_not_closed_by_orientedFlux :
    sourceSeparatedPositiveBulkGreenDefectJet 0
        duplicatedUnitSourceCoefficientState zeroCoefficientFirstJet
        duplicatedUnitSourceCoefficientState zeroCoefficientFirstJet ≠ 0 ∧
      orientedNormalizedSourceCrossFlux 1 1 1 1 1 1 1 1 = 0 := by
  constructor
  · have houtput :
        sourceSeparatedEnergyGeneratorCoefficientJet 0
            duplicatedUnitSourceCoefficientState zeroCoefficientFirstJet =
          Complex.I •
            eraseThetaSourceCoefficientFiber
              duplicatedUnitSourceCoefficientState := by
      apply PiLp.ext
      intro channel
      fin_cases channel <;>
        apply PiLp.ext <;>
        intro role <;>
        fin_cases role <;>
        simp [sourceSeparatedEnergyGeneratorCoefficientJet,
          sourceSeparatedEnergyGeneratorRoleJet,
          sourceSeparatedVisibleGeneratorJet,
          sourceSeparatedReservoirGeneratorJet,
          dynamicThetaPairReservoirGeneratorJet,
          duplicatedUnitSourceCoefficientState, unitSourceRoleState,
          zeroCoefficientFirstJet, eraseThetaSourceCoefficientFiber,
          eraseThetaSourceRoleFiber]
    rw [sourceSeparatedPositiveBulkGreenDefectJet, houtput]
    rw [map_smul]
    simp only [inner_smul_left, inner_smul_right]
    let energy :=
      capFiberPositiveEmbedding ContinuousThetaRoleFiber
        (eraseThetaSourceCoefficientFiber
          duplicatedUnitSourceCoefficientState)
    have henergy_ne : energy ≠ 0 := by
      intro hzero
      have hcoordinate := congrArg
        (fun state : CAPFiberCarrier ContinuousThetaRoleFiber =>
          WithLp.ofLp (WithLp.ofLp state (2 : Fin 4)) (0 : Fin 3)) hzero
      simp [energy, duplicatedUnitSourceCoefficientState,
        unitSourceRoleState, eraseThetaSourceCoefficientFiber,
        eraseThetaSourceRoleFiber, capFiberPositiveEmbedding] at hcoordinate
    have hinner_ne : inner ℂ energy energy ≠ 0 :=
      inner_self_ne_zero.mpr henergy_ne
    change starRingEnd ℂ Complex.I * inner ℂ energy energy -
        Complex.I * inner ℂ energy energy ≠ 0
    rw [show starRingEnd ℂ Complex.I = -Complex.I by simp]
    rw [show
      (-Complex.I) * inner ℂ energy energy -
          Complex.I * inner ℂ energy energy =
        ((-2 : ℂ) * Complex.I) * inner ℂ energy energy by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      hinner_ne
  · exact orientedNormalizedSourceCrossFlux_eq_zero_of_closed
      1 1 1 1 1 1 1 1 rfl rfl rfl rfl

/-- Consequently the proposed positive-bulk Green form cannot equal the
existing oriented source boundary flux on every full three-role jet.  This
rules out the tempting but invalid operation of combining a positive bulk
sum with the old lower-minus-upper source seam without adding a new
authenticated cross-role boundary port. -/
theorem no_universal_positiveBulk_orientedSourceGreenIdentity :
    ¬ (∀ pairDerivative : ℝ,
      ∀ leftState leftFirst rightState rightFirst :
          ContinuousThetaCAPCoefficientFiber,
      sourceSeparatedPositiveBulkGreenDefectJet pairDerivative
          leftState leftFirst rightState rightFirst =
        orientedNormalizedSourceCrossFlux
          (WithLp.ofLp (WithLp.ofLp leftState 0) 0)
          (WithLp.ofLp (WithLp.ofLp leftState 0) 1)
          (WithLp.ofLp (WithLp.ofLp rightState 0) 0)
          (WithLp.ofLp (WithLp.ofLp rightState 0) 1)
          (WithLp.ofLp (WithLp.ofLp leftState 1) 0)
          (WithLp.ofLp (WithLp.ofLp leftState 1) 1)
          (WithLp.ofLp (WithLp.ofLp rightState 1) 0)
          (WithLp.ofLp (WithLp.ofLp rightState 1) 1)) := by
  intro hall
  have h := hall 0
    duplicatedUnitSourceCoefficientState zeroCoefficientFirstJet
    duplicatedUnitSourceCoefficientState zeroCoefficientFirstJet
  have hwitness :=
    duplicated_unit_source_positiveBulk_not_closed_by_orientedFlux
  have hflux :
      orientedNormalizedSourceCrossFlux
          (WithLp.ofLp
            (WithLp.ofLp duplicatedUnitSourceCoefficientState 0) 0)
          (WithLp.ofLp
            (WithLp.ofLp duplicatedUnitSourceCoefficientState 0) 1)
          (WithLp.ofLp
            (WithLp.ofLp duplicatedUnitSourceCoefficientState 0) 0)
          (WithLp.ofLp
            (WithLp.ofLp duplicatedUnitSourceCoefficientState 0) 1)
          (WithLp.ofLp
            (WithLp.ofLp duplicatedUnitSourceCoefficientState 1) 0)
          (WithLp.ofLp
            (WithLp.ofLp duplicatedUnitSourceCoefficientState 1) 1)
          (WithLp.ofLp
            (WithLp.ofLp duplicatedUnitSourceCoefficientState 1) 0)
          (WithLp.ofLp
            (WithLp.ofLp duplicatedUnitSourceCoefficientState 1) 1) = 0 := by
    norm_num [duplicatedUnitSourceCoefficientState, unitSourceRoleState,
      zeroCoefficientFirstJet,
      orientedNormalizedSourceCrossFlux,
      normalizedSourceCrossFlux]
  rw [hflux] at h
  exact hwitness.1 h

end

end NativeContinuousThetaNondegenerateChiralBoundaryRelation
end AnalyticEEP
end HatHull
end EEPRH
