import EEPRH.AnalyticEEP.NativePrimitiveEulerCAPIntertwining
import EEPRH.AnalyticEEP.NativeThetaNormalizedCAPCompletion
import EEPRH.AnalyticEEP.NativeXiMellinSelectionBoundary

/-!
# One fixed positive carrier for the primitive Euler/CAP current

The moving theta/CAP metric is an isometry between adjacent fibres.  This
file trivializes those fibres into one fixed real Hilbert carrier using only
the reciprocal Hat unit `etaReal * etaConjReal = 1`.

The construction is deliberately separated into three layers:

1. `fixedCAPTrivialization` identifies every geometric CAP depth with one
   fixed carrier and proves a one-step commuting identity.
2. The primitive prime, Archimedean, pole, collar, and boundary cells are
   mapped from their concrete CAP coordinates into that carrier; induction
   and finite telescoping give one completed fixed-energy current.
3. The final section compares this parameter-independent unitary geometric
   flow with the parameter-weighted Euler--Mellin transfer.  It records the
   exact theorem boundary rather than defining the latter comparison into
   the carrier.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeFixedPositivePrimitiveEulerCAPCarrier

open scoped BigOperators RealInnerProductSpace
open NativeEulerCAPClosingRoute
open NativeEulerCAPTileFirst
open NativeEulerCAPTileFirstLedger
open NativeHatFrequencyModule
open NativeIntrinsicEulerCAPCurrent
open NativePrimitiveEulerCAPIntertwining
open NativeSpectralHatCoupling
open NativeThetaNormalizedGlobalCAPEnergy
open NativeXiMellinSelectionBoundary

noncomputable section

/-! ## A fixed parameter-independent Hilbert carrier -/

/--
The fixed positive carrier is the genuine Hilbert `ℓ²` direct sum of the two
spectral Hat channels.  This is intentionally *not* the raw function type
`Fin 2 → SpectralHatHilbert`, whose inherited finite-function norm is the
supremum norm rather than the Pythagorean energy used by the CAP ledger.
No parameter or hierarchy depth occurs in its type or norm.
-/
abbrev FixedPositiveCAPHilbert :=
  PiLp 2 (fun _ : Fin 2 => SpectralHatHilbert)

/--
Identify the moving CAP fibre at `depth` with the fixed carrier.  Expanding
and contracting channels receive reciprocal geometry-only scale factors.
-/
def fixedCAPTrivialization
    (depth : ℕ)
    (current : CAPReciprocalCurrent) : FixedPositiveCAPHilbert :=
  WithLp.toLp 2 ![
    etaConjReal ^ depth • expandingCAPComponent current,
    etaReal ^ depth • contractingCAPComponent current
  ]

/-- The fixed carrier uses its ordinary positive Hilbert norm-square. -/
def fixedCAPEnergy
    (state : FixedPositiveCAPHilbert) : ℝ :=
  ‖state‖ ^ 2

/-- The fixed energy is nonnegative. -/
theorem fixedCAPEnergy_nonnegative
    (state : FixedPositiveCAPHilbert) :
    0 ≤ fixedCAPEnergy state := by
  unfold fixedCAPEnergy
  positivity

/-- The fixed energy is nondegenerate. -/
theorem fixedCAPEnergy_eq_zero_iff
    (state : FixedPositiveCAPHilbert) :
    fixedCAPEnergy state = 0 ↔ state = 0 := by
  unfold fixedCAPEnergy
  constructor
  · intro h
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg state]
  · rintro rfl
    simp

/--
The one-step fixed-carrier commuting identity.  This is the direct-limit
version of the moving-metric energy equality.
-/
theorem fixedCAPTrivialization_substitution
    (depth : ℕ)
    (current : CAPReciprocalCurrent) :
    fixedCAPTrivialization (depth + 1)
        (reciprocalCAPSubstitution current) =
      fixedCAPTrivialization depth current := by
  apply PiLp.ext
  intro channel
  fin_cases channel
  · change
      etaConjReal ^ (depth + 1) •
          (etaReal • expandingCAPComponent current) =
        etaConjReal ^ depth • expandingCAPComponent current
    rw [pow_succ, smul_smul]
    have hunit : etaReal * etaConjReal = 1 :=
      etaReal_mul_etaConjReal
    rw [show etaConjReal ^ depth * etaConjReal * etaReal =
        etaConjReal ^ depth by
      calc
        etaConjReal ^ depth * etaConjReal * etaReal =
            etaConjReal ^ depth * (etaConjReal * etaReal) := by ring
        _ = etaConjReal ^ depth := by
          rw [mul_comm etaConjReal etaReal, hunit, mul_one]]
  · change
      etaReal ^ (depth + 1) •
          (etaConjReal • contractingCAPComponent current) =
        etaReal ^ depth • contractingCAPComponent current
    rw [pow_succ, smul_smul]
    rw [show etaReal ^ depth * etaReal * etaConjReal =
        etaReal ^ depth by
      calc
        etaReal ^ depth * etaReal * etaConjReal =
            etaReal ^ depth * (etaReal * etaConjReal) := by ring
        _ = etaReal ^ depth := by
          rw [etaReal_mul_etaConjReal, mul_one]]

/--
After direct-limit trivialization, the geometric CAP scale step is the
identity unitary on the one fixed carrier.
-/
def fixedCAPScaleStep :
    FixedPositiveCAPHilbert →L[ℝ] FixedPositiveCAPHilbert :=
  ContinuousLinearMap.id ℝ FixedPositiveCAPHilbert

@[simp]
theorem fixedCAPScaleStep_apply
    (state : FixedPositiveCAPHilbert) :
    fixedCAPScaleStep state = state :=
  rfl

/-- The fixed geometric scale step preserves the one fixed Hilbert norm. -/
theorem norm_fixedCAPScaleStep
    (state : FixedPositiveCAPHilbert) :
    ‖fixedCAPScaleStep state‖ = ‖state‖ := by
  rfl

/-- Operator form of the fixed-carrier commuting square. -/
theorem fixedCAPTrivialization_intertwines
    (depth : ℕ)
    (current : CAPReciprocalCurrent) :
    fixedCAPTrivialization (depth + 1)
        (reciprocalCAPSubstitution current) =
      fixedCAPScaleStep
        (fixedCAPTrivialization depth current) := by
  rw [fixedCAPScaleStep_apply,
    fixedCAPTrivialization_substitution]

/-- The fixed positive energy is exactly conserved by one CAP step. -/
theorem fixedCAPEnergy_substitution
    (depth : ℕ)
    (current : CAPReciprocalCurrent) :
    fixedCAPEnergy
        (fixedCAPTrivialization (depth + 1)
          (reciprocalCAPSubstitution current)) =
      fixedCAPEnergy
        (fixedCAPTrivialization depth current) := by
  rw [fixedCAPTrivialization_substitution]

/-! ## Primitive Euler/CAP cells in the fixed carrier -/

/-- Spectral realization of one concrete primitive Euler/CAP cell. -/
def primitiveEulerCAPSpectralCellAt
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) : CAPReciprocalCurrent :=
  ![
    NativeSpectralHatCoupling.spectralHatMultiplicationOperator
      (primitiveEulerCAPDecodedAt cutoff s depth kind 0)
      NativeXiHatOperator.xiOperatorTestState,
    NativeSpectralHatCoupling.spectralHatMultiplicationOperator
      (primitiveEulerCAPDecodedAt cutoff s depth kind 1)
      NativeXiHatOperator.xiOperatorTestState
  ]

/-- Each concrete source cell refines by the raw reciprocal CAP map. -/
theorem primitiveEulerCAPSpectralCellAt_succ
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) :
    primitiveEulerCAPSpectralCellAt cutoff s (depth + 1) kind =
      reciprocalCAPSubstitution
        (primitiveEulerCAPSpectralCellAt cutoff s depth kind) := by
  funext channel
  fin_cases channel
  · change
      NativeSpectralHatCoupling.spectralHatMultiplicationOperator
          (primitiveEulerCAPDecodedAt cutoff s (depth + 1) kind 0)
          NativeXiHatOperator.xiOperatorTestState =
        etaReal •
          NativeSpectralHatCoupling.spectralHatMultiplicationOperator
            (primitiveEulerCAPDecodedAt cutoff s depth kind 0)
            NativeXiHatOperator.xiOperatorTestState
    rw [primitiveEulerCAPDecodedAt_eq,
      primitiveEulerCAPDecodedAt_eq,
      primitiveEulerCAPReciprocalAt,
      Function.iterate_succ_apply']
    change
      NativeSpectralHatCoupling.spectralHatMultiplicationOperator
          (phaseRealScale etaReal *
            ((refineReciprocalCAPAmplitude^[depth])
              (primitiveEulerCAPReciprocalSeed cutoff s kind)) 0)
          NativeXiHatOperator.xiOperatorTestState =
        etaReal •
          NativeSpectralHatCoupling.spectralHatMultiplicationOperator
            (((refineReciprocalCAPAmplitude^[depth])
              (primitiveEulerCAPReciprocalSeed cutoff s kind)) 0)
            NativeXiHatOperator.xiOperatorTestState
    exact spectralHatMultiplication_phaseRealScale _ _
  · change
      NativeSpectralHatCoupling.spectralHatMultiplicationOperator
          (primitiveEulerCAPDecodedAt cutoff s (depth + 1) kind 1)
          NativeXiHatOperator.xiOperatorTestState =
        etaConjReal •
          NativeSpectralHatCoupling.spectralHatMultiplicationOperator
            (primitiveEulerCAPDecodedAt cutoff s depth kind 1)
            NativeXiHatOperator.xiOperatorTestState
    rw [primitiveEulerCAPDecodedAt_eq,
      primitiveEulerCAPDecodedAt_eq,
      primitiveEulerCAPReciprocalAt,
      Function.iterate_succ_apply']
    change
      NativeSpectralHatCoupling.spectralHatMultiplicationOperator
          (phaseRealScale etaConjReal *
            ((refineReciprocalCAPAmplitude^[depth])
              (primitiveEulerCAPReciprocalSeed cutoff s kind)) 1)
          NativeXiHatOperator.xiOperatorTestState =
        etaConjReal •
          NativeSpectralHatCoupling.spectralHatMultiplicationOperator
            (((refineReciprocalCAPAmplitude^[depth])
              (primitiveEulerCAPReciprocalSeed cutoff s kind)) 1)
            NativeXiHatOperator.xiOperatorTestState
    exact spectralHatMultiplication_phaseRealScale _ _

/-- Read one primitive source cell in the common fixed Hilbert carrier. -/
def fixedPrimitiveEulerCAPCellAt
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) : FixedPositiveCAPHilbert :=
  fixedCAPTrivialization depth
    (primitiveEulerCAPSpectralCellAt cutoff s depth kind)

/-- One primitive Euler/CAP cell has the same fixed representative at every step. -/
theorem fixedPrimitiveEulerCAPCellAt_succ
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) :
    fixedPrimitiveEulerCAPCellAt cutoff s (depth + 1) kind =
      fixedPrimitiveEulerCAPCellAt cutoff s depth kind := by
  rw [fixedPrimitiveEulerCAPCellAt,
    fixedPrimitiveEulerCAPCellAt,
    primitiveEulerCAPSpectralCellAt_succ,
    fixedCAPTrivialization_substitution]

/-- Induction transports the fixed cell representative through all depths. -/
theorem fixedPrimitiveEulerCAPCellAt_eq_zero
    (cutoff : ℕ) (s : ℂ)
    (depth : ℕ) (kind : EulerCAPCellKind) :
    fixedPrimitiveEulerCAPCellAt cutoff s depth kind =
      fixedPrimitiveEulerCAPCellAt cutoff s 0 kind := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      rw [fixedPrimitiveEulerCAPCellAt_succ, ih]

/-- The complete five-cell current in the one fixed positive carrier. -/
def fixedPrimitiveEulerCAPCurrentAt
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) : FixedPositiveCAPHilbert :=
  ∑ kind : EulerCAPCellKind,
    fixedPrimitiveEulerCAPCellAt cutoff s depth kind

/-- The complete primitive current commutes with one refinement step. -/
theorem fixedPrimitiveEulerCAPCurrentAt_succ
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    fixedPrimitiveEulerCAPCurrentAt cutoff s (depth + 1) =
      fixedPrimitiveEulerCAPCurrentAt cutoff s depth := by
  unfold fixedPrimitiveEulerCAPCurrentAt
  apply Finset.sum_congr rfl
  intro kind _
  exact fixedPrimitiveEulerCAPCellAt_succ cutoff s depth kind

/-- Operator form of the complete primitive-current commuting square. -/
theorem fixedPrimitiveEulerCAPCurrentAt_intertwines
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    fixedPrimitiveEulerCAPCurrentAt cutoff s (depth + 1) =
      fixedCAPScaleStep
        (fixedPrimitiveEulerCAPCurrentAt cutoff s depth) := by
  rw [fixedCAPScaleStep_apply,
    fixedPrimitiveEulerCAPCurrentAt_succ]

/-- All finite collars represent the same completed fixed current. -/
theorem fixedPrimitiveEulerCAPCurrentAt_eq_zero
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    fixedPrimitiveEulerCAPCurrentAt cutoff s depth =
      fixedPrimitiveEulerCAPCurrentAt cutoff s 0 := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      rw [fixedPrimitiveEulerCAPCurrentAt_succ, ih]

/-- Fixed positive energy of the complete primitive current. -/
def fixedPrimitiveEulerCAPEnergyAt
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) : ℝ :=
  fixedCAPEnergy
    (fixedPrimitiveEulerCAPCurrentAt cutoff s depth)

/-- The complete primitive Euler/CAP energy is identical at adjacent collars. -/
theorem fixedPrimitiveEulerCAPEnergyAt_succ
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    fixedPrimitiveEulerCAPEnergyAt cutoff s (depth + 1) =
      fixedPrimitiveEulerCAPEnergyAt cutoff s depth := by
  unfold fixedPrimitiveEulerCAPEnergyAt
  rw [fixedPrimitiveEulerCAPCurrentAt_succ]

/-- One finite hierarchy-cell energy flux in the fixed carrier. -/
def fixedPrimitiveEulerCAPCellFlux
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) : ℝ :=
  fixedPrimitiveEulerCAPEnergyAt cutoff s (depth + 1) -
    fixedPrimitiveEulerCAPEnergyAt cutoff s depth

/-- Every finite fixed-carrier hierarchy cell has zero net flux. -/
@[simp]
theorem fixedPrimitiveEulerCAPCellFlux_eq_zero
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    fixedPrimitiveEulerCAPCellFlux cutoff s depth = 0 := by
  unfold fixedPrimitiveEulerCAPCellFlux
  rw [fixedPrimitiveEulerCAPEnergyAt_succ]
  ring

/-- Finite-cell telescoping in the one fixed carrier. -/
theorem fixedPrimitiveEulerCAPFiniteWindow_telescopes
    (cutoff : ℕ) (s : ℂ) (window : ℕ) :
    ∑ depth ∈ Finset.range window,
      fixedPrimitiveEulerCAPCellFlux cutoff s depth = 0 := by
  simp

/--
The completed fixed-carrier theorem: current and positive energy are
independent of the chosen finite CAP collar.
-/
theorem fixedPrimitiveEulerCAPCompletion_global
    (cutoff : ℕ) (s : ℂ) :
    (∀ depth : ℕ,
      fixedPrimitiveEulerCAPCurrentAt cutoff s depth =
        fixedPrimitiveEulerCAPCurrentAt cutoff s 0) ∧
    (∀ depth : ℕ,
      fixedPrimitiveEulerCAPEnergyAt cutoff s depth =
        fixedPrimitiveEulerCAPEnergyAt cutoff s 0) := by
  constructor
  · intro depth
    exact fixedPrimitiveEulerCAPCurrentAt_eq_zero cutoff s depth
  · intro depth
    unfold fixedPrimitiveEulerCAPEnergyAt
    rw [fixedPrimitiveEulerCAPCurrentAt_eq_zero]

/-! ## Exact Euler--Mellin comparison boundary -/

/--
The desired fixed-positive Euler--Mellin statement, expressed on the already
constructed nonzero paired mode and one fixed Hilbert norm.
-/
def FixedPositiveEulerMellinPassivity : Prop :=
  ∀ σ τ : ℝ,
    NativeCompletedXiEEP.nativeXiEEP σ τ = 0 →
      ‖spectralForwardHierarchyTransfer (σ, τ)
          (NativeXiMellinEnergy.pairedMellinHatMode σ τ)‖ ≤
        ‖NativeXiMellinEnergy.pairedMellinHatMode σ τ‖

/-- The fixed-positive statement has exactly critical-line strength. -/
theorem fixedPositiveEulerMellinPassivity_iff_criticalLine :
    FixedPositiveEulerMellinPassivity ↔
      (∀ sigma tau : ℝ,
        NativeCompletedXiEEP.nativeXiEEP sigma tau = 0 →
          sigma = (1 / 2 : ℝ)) := by
  change NativeXiMellinModeSelection ↔ _
  exact nativeXiMellinModeSelection_iff_criticalLine

/--
Consequently the geometry-only fixed completion is unconditional, while its
identification with the parameter-weighted Euler--Mellin transfer cannot be
obtained merely by changing coordinates: that identification is precisely
the remaining critical-line theorem.
-/
theorem riemannHypothesis_of_fixedPositiveEulerMellinPassivity
    (hpassive : FixedPositiveEulerMellinPassivity) :
    RiemannHypothesis := by
  change NativeXiMellinModeSelection at hpassive
  exact
    NativeRiemannReduction.riemannHypothesis_of_nativeXiMellinModeSelection
      hpassive

end

end NativeFixedPositivePrimitiveEulerCAPCarrier
end AnalyticEEP
end HatHull
end EEPRH
