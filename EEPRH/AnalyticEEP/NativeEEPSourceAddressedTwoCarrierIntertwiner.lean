import EEPRH.AnalyticEEP.NativeEEPConditionalGreenPFNormalizationBoundary
import EEPRH.AnalyticEEP.NativeEulerCAPTileFirstLedger
import EEPRH.AnalyticEEP.NativeXiMellinBoundedSynthesis

/-!
# Source-faithful two-carrier Euler intertwiner

The finite Euler junction already has two exact realizations on the same ten
authenticated `H` children:

* native phase values, used by pointwise Fold;
* Hat Hilbert modes, used by the positive PF occurrence tower.

This module proves that the realizations carry the same source coefficient at
every role/channel address and that PF coarsening of the Hilbert realization
is exactly phase-to-Hat synthesis of the square-root weighted value readout.
It does not identify that PF readout with the uniform conditional Fold mean;
the preceding normalization-boundary theorem proves those maps differ.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPSourceAddressedTwoCarrierIntertwiner

open scoped BigOperators RealInnerProductSpace
open MetaTile
open NativeEEPSourceAddressedConditionalFold
open NativeEEPConditionalGreenPFNormalizationBoundary
open NativeEEPConditionalFoldHermitianGreen
open NativeEEPConditionalFoldPositiveGreen
open NativeEulerDeterminantProfile
open NativeEulerCAPAugmentedColligationBoundary
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPRoleSeparatedOccurrenceCandidate
open NativeEulerCAPTileFirstLedger
open NativeEulerMellinCellwiseEmbedding
open NativePhaseRationalReservoir
open NativeSpectralEulerHalfPlane
open NativeSpectralHatCoupling
open NativeXiHatOperator
open NativeXiMellinBoundedSynthesis

noncomputable section

/-- The value-level Euler source on the ten authenticated source addresses. -/
def valueEulerSeed (cutoff : ℕ) (point : SpectralPoint) : SlotField H :=
  sourceAddressedEulerField cutoff (spectralPointComplex point)

/-- The positive-energy Euler source on the corresponding ten legal Hat
occurrences. -/
def hilbertEulerSeed (cutoff : ℕ) (point : SpectralPoint) :
    MellinCAPHilbert 1 :=
  roleSeparatedEulerSourceSeed cutoff point

/-- Every value-level address is exactly the coefficient used to generate
the corresponding Hilbert occurrence mode. -/
theorem finiteEulerRoleMode_eq_valueSeed_trace
    (cutoff : ℕ) (point : SpectralPoint) (slot : ChildSlot H) :
    finiteEulerRoleMode cutoff point slot =
      traceMode (valueEulerSeed cutoff point slot) := by
  rfl

/-- Phase-to-Hat synthesis commutes with multiplication by an embedded real
scale. -/
theorem phaseToSpectralHatTestCLM_realScale
    (scale : ℝ) (value : PhaseScalar) :
    phaseToSpectralHatTestCLM
        (realToPhaseHom scale * value) =
      scale • phaseToSpectralHatTestCLM value := by
  exact spectralHatMultiplication_phaseRealScale scale value

/-- The fixed test state uses the unnormalized native Hat coefficient
`1 + 0η`, whose trace energy is exactly two. -/
theorem norm_sq_xiOperatorTestState_eq_two :
    ‖xiOperatorTestState‖ ^ 2 = 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [xiOperatorTestState, spectralHatMk]
  rw [Hat.RealEnergySector.norm_sq_eq_energy]
  simp [Hat.energy_mk]

/-- The test-state realization is an exact Euclidean isometry from one
native phase coefficient. -/
theorem norm_sq_traceMode (value : PhaseScalar) :
    ‖traceMode value‖ ^ 2 = 2 * nativePhaseNormSq value := by
  rw [← real_inner_self_eq_norm_sq]
  unfold traceMode
  rw [spectralHatMultiplicationOperator_apply,
    spectralHatAction_decompose]
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right]
  have horth :
      inner ℝ xiOperatorTestState
        (spectralHatQuarterTurn xiOperatorTestState) = 0 := by
    simp [xiOperatorTestState, spectralHatQuarterTurn,
      inner_spectralHatMk]
  have horth' :
      inner ℝ (spectralHatQuarterTurn xiOperatorTestState)
        xiOperatorTestState = 0 := by
    rw [real_inner_comm, horth]
  have hself :
      inner ℝ xiOperatorTestState xiOperatorTestState = 2 := by
    rw [real_inner_self_eq_norm_sq,
      norm_sq_xiOperatorTestState_eq_two]
  have hquarter :
      inner ℝ (spectralHatQuarterTurn xiOperatorTestState)
        (spectralHatQuarterTurn xiOperatorTestState) = 2 := by
    rw [real_inner_self_eq_norm_sq,
      norm_spectralHatQuarterTurn,
      norm_sq_xiOperatorTestState_eq_two]
  simp_rw [real_inner_smul_left, real_inner_smul_right]
  rw [horth, horth', hself, hquarter]
  unfold nativePhaseNormSq
  ring

/-- On the ten-source `H` fibre, the uniform Hermitian energy is the total
native phase energy divided by ten. -/
theorem ten_mul_hermitianSlotEnergy
    (state : SlotField H) :
    10 * hermitianSlotEnergy H state =
      ∑ slot : ChildSlot H, nativePhaseNormSq (state slot) := by
  unfold hermitianSlotEnergy realSlotEnergy realSlotExpectation
    slotRealPart slotImagPart nativePhaseNormSq
  rw [hChildSlot_card]
  rw [Finset.sum_add_distrib]
  ring

/-- Exact energy conversion factor between the unnormalized occurrence
Hilbert seed and the uniform conditional-Green value seed.  The factor twenty
is intrinsic here: ten source addresses and trace energy two for the native
Hat test coefficient. -/
theorem roleSeparatedSeed_energy_eq_twenty_mul_uniformEnergy
    (cutoff : ℕ) (point : SpectralPoint) :
    ‖hilbertEulerSeed cutoff point‖ ^ 2 =
      20 * hermitianSlotEnergy H (valueEulerSeed cutoff point) := by
  rw [show hilbertEulerSeed cutoff point =
      roleSeparatedEulerSourceSeed cutoff point by rfl]
  unfold roleSeparatedEulerSourceSeed
  rw [norm_sq_sum_hChildOccurrenceSingles
    (finiteEulerRoleMode cutoff point)]
  have hmodes :
      (∑ slot : ChildSlot H,
          ‖finiteEulerRoleMode cutoff point slot‖ ^ 2) =
        2 * ∑ slot : ChildSlot H,
          nativePhaseNormSq (valueEulerSeed cutoff point slot) := by
    calc
      (∑ slot : ChildSlot H,
          ‖finiteEulerRoleMode cutoff point slot‖ ^ 2) =
          ∑ slot : ChildSlot H,
            2 * nativePhaseNormSq (valueEulerSeed cutoff point slot) := by
              apply Finset.sum_congr rfl
              intro slot _
              rw [finiteEulerRoleMode_eq_valueSeed_trace,
                norm_sq_traceMode]
      _ = 2 * ∑ slot : ChildSlot H,
          nativePhaseNormSq (valueEulerSeed cutoff point slot) := by
            rw [Finset.mul_sum]
  rw [hmodes, ← ten_mul_hermitianSlotEnergy]
  ring

/-- The PF parent amplitude of the value seed synthesizes to the already
authenticated role-separated Hilbert parent mode. -/
theorem phaseSynthesis_hilbertSlotCoarsening_valueEulerSeed
    (cutoff : ℕ) (point : SpectralPoint) :
    phaseToSpectralHatTestCLM
        (hilbertSlotCoarsening H (valueEulerSeed cutoff point)) =
      roleSeparatedEulerParentMode cutoff point := by
  unfold hilbertSlotCoarsening roleSeparatedEulerParentMode
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro slot _
  rw [phaseToSpectralHatTestCLM_realScale]
  rfl

/-- Exact source-faithful finite two-carrier package. -/
structure SourceAddressedEulerTwoCarrierSeed
    (cutoff : ℕ) (point : SpectralPoint) where
  values : SlotField H
  hilbert : MellinCAPHilbert 1
  values_eq : values = valueEulerSeed cutoff point
  hilbert_eq : hilbert = hilbertEulerSeed cutoff point
  parentIntertwining :
    phaseToSpectralHatTestCLM
        (hilbertSlotCoarsening H values) =
      roleSeparatedEulerParentMode cutoff point
  energyConversion :
    ‖hilbert‖ ^ 2 =
      20 * hermitianSlotEnergy H values

/-- The canonical finite Euler junction inhabits the two-carrier package for
every cutoff and every spectral parameter, before any zero is assumed. -/
def canonicalSourceAddressedEulerTwoCarrierSeed
    (cutoff : ℕ) (point : SpectralPoint) :
    SourceAddressedEulerTwoCarrierSeed cutoff point where
  values := valueEulerSeed cutoff point
  hilbert := hilbertEulerSeed cutoff point
  values_eq := rfl
  hilbert_eq := rfl
  parentIntertwining :=
    phaseSynthesis_hilbertSlotCoarsening_valueEulerSeed cutoff point
  energyConversion :=
    roleSeparatedSeed_energy_eq_twenty_mul_uniformEnergy cutoff point

end

end NativeEEPSourceAddressedTwoCarrierIntertwiner
end AnalyticEEP
end HatHull
end EEPRH
