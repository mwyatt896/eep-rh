import EEPRH.AnalyticEEP.NativeEulerAPCotangentSymplecticLift
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# A finite unitary realization of the complete cotangent Fold

For every nonzero modulus, the reversible Euler Fold descends to a bijection
of the finite five-role configuration space.  Pullback along this bijection
gives an exact complex-linear permutation operator on its full wavefunction
space.  We prove that it preserves the complete counting inner product and
energy.  This is the position-polarized quantization of the cotangent action
proved in the preceding file: momentum information appears as Fourier/dual
modes of the complete wavefunction rather than as an extra scalar readout.

This is the finite Koopman/Weil realization of the whole multichannel state.
It is not a scalar-character model and it uses no spectral parameter, Xi
zero, positivity selection, or RH hypothesis.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPFiniteCotangentWeilRealization

open NativeEulerAPReversibleRoleScaleTransfer
open NativeEulerAPCotangentSymplecticLift
open scoped ComplexConjugate

noncomputable section

/-! ## Quantization of an arbitrary finite reversible carrier -/

/-- Complex wavefunctions on a finite classical carrier. -/
abbrev FiniteCarrierWave (State : Type*) := State → ℂ

/-- Pullback quantization of a reversible finite state transformation. -/
def finitePermutationWaveEquiv
    {State : Type*} (equivalence : State ≃ State) :
    FiniteCarrierWave State ≃ₗ[ℂ] FiniteCarrierWave State where
  toFun wave state := wave (equivalence.symm state)
  invFun wave state := wave (equivalence state)
  left_inv := by
    intro wave
    funext state
    simp
  right_inv := by
    intro wave
    funext state
    simp
  map_add' := by
    intro left right
    rfl
  map_smul' := by
    intro scalar wave
    rfl

/-- The exact finite counting inner product. -/
def finiteCountingPairing
    {State : Type*} [Fintype State]
    (left right : FiniteCarrierWave State) : ℂ :=
  ∑ state, conj (left state) * right state

/-- Pullback by a bijection preserves the complete finite inner product. -/
theorem finitePermutationWaveEquiv_preserves_pairing
    {State : Type*} [Fintype State]
    (equivalence : State ≃ State)
    (left right : FiniteCarrierWave State) :
    finiteCountingPairing
        (finitePermutationWaveEquiv equivalence left)
        (finitePermutationWaveEquiv equivalence right) =
      finiteCountingPairing left right := by
  simpa [finiteCountingPairing, finitePermutationWaveEquiv] using
    equivalence.symm.sum_comp
      (fun state => conj (left state) * right state)

/-- The exact nonnegative finite counting energy. -/
def finiteCountingEnergy
    {State : Type*} [Fintype State]
    (wave : FiniteCarrierWave State) : ℝ :=
  ∑ state, Complex.normSq (wave state)

/-- The finite permutation realization is exactly energy preserving. -/
theorem finitePermutationWaveEquiv_preserves_energy
    {State : Type*} [Fintype State]
    (equivalence : State ≃ State)
    (wave : FiniteCarrierWave State) :
    finiteCountingEnergy (finitePermutationWaveEquiv equivalence wave) =
      finiteCountingEnergy wave := by
  simpa [finiteCountingEnergy, finitePermutationWaveEquiv] using
    equivalence.symm.sum_comp
      (fun state => Complex.normSq (wave state))

/-! ## The finite position-polarized Euler carrier -/

/-- Full finite five-role configuration state at modulus `q`. -/
abbrev FiniteEulerRoleState (q : ℕ) :=
  ReversibleRoleState (ZMod q)

/-- Wavefunctions on every finite Euler role state. -/
abbrev FiniteEulerRoleWave (q : ℕ) :=
  FiniteCarrierWave (FiniteEulerRoleState q)

/-- Exact finite nonlinear Fold on the complete five-role carrier. -/
def finiteEulerRoleFoldEquiv (q : ℕ) :
    FiniteEulerRoleState q ≃ FiniteEulerRoleState q :=
  reversibleEulerFoldEquiv (ZMod q)

/-- The finite multichannel position-polarized Koopman/Weil operator. -/
def finiteEulerRoleWeilOperator (q : ℕ) :
    FiniteEulerRoleWave q ≃ₗ[ℂ] FiniteEulerRoleWave q :=
  finitePermutationWaveEquiv (finiteEulerRoleFoldEquiv q)

/-- Exact finite unitarity: the whole complex pairing is preserved. -/
theorem finiteEulerRoleWeilOperator_preserves_pairing
    (q : ℕ) [NeZero q]
    (left right : FiniteEulerRoleWave q) :
    finiteCountingPairing
        (finiteEulerRoleWeilOperator q left)
        (finiteEulerRoleWeilOperator q right) =
      finiteCountingPairing left right :=
  finitePermutationWaveEquiv_preserves_pairing
    (finiteEulerRoleFoldEquiv q) left right

/-- Exact finite energy conservation for the complete role carrier. -/
theorem finiteEulerRoleWeilOperator_preserves_energy
    (q : ℕ) [NeZero q]
    (wave : FiniteEulerRoleWave q) :
    finiteCountingEnergy (finiteEulerRoleWeilOperator q wave) =
      finiteCountingEnergy wave :=
  finitePermutationWaveEquiv_preserves_energy
    (finiteEulerRoleFoldEquiv q) wave

end

end NativeEulerAPFiniteCotangentWeilRealization
end AnalyticEEP
end HatHull
end EEPRH
