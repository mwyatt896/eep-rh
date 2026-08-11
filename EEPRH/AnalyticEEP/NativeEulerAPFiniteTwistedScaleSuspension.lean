import EEPRH.AnalyticEEP.NativeEulerAPFiniteCotangentWeilRealization

/-!
# Finite twisted hierarchy suspension of the Euler Fold

The one-step Fold is promoted to a scale motion by pairing it with an
independent reversible step on a finite hierarchy index.  One suspended
state is `(scale, complete five-role current)` and one step is

`(n,x) ↦ (next(n), Fold(x))`.

Quantizing this product bijection transports the entire role wavefunction at
once.  The resulting operator is exactly invertible and preserves the full
counting pairing and energy.  This is the finite mapping-torus/suspension
law; it does not identify a scalar spectral parameter or assume a Xi zero.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPFiniteTwistedScaleSuspension

open NativeEulerAPReversibleRoleScaleTransfer
open NativeEulerAPFiniteCotangentWeilRealization

noncomputable section

/-- One finite hierarchy address paired with the complete Euler role state. -/
abbrev FiniteSuspendedEulerState (Scale : Type*) (q : ℕ) :=
  Scale × FiniteEulerRoleState q

/-- Complete wavefunctions on the finite suspended carrier. -/
abbrev FiniteSuspendedEulerWave (Scale : Type*) (q : ℕ) :=
  FiniteCarrierWave (FiniteSuspendedEulerState Scale q)

/-- Classical mapping-torus step: advance scale and apply one exact Fold. -/
def finiteTwistedScaleCarrierEquiv
    {Scale : Type*} (scaleStep : Scale ≃ Scale) (q : ℕ) :
    FiniteSuspendedEulerState Scale q ≃
      FiniteSuspendedEulerState Scale q :=
  Equiv.prodCongr scaleStep (finiteEulerRoleFoldEquiv q)

@[simp]
theorem finiteTwistedScaleCarrierEquiv_apply
    {Scale : Type*} (scaleStep : Scale ≃ Scale) (q : ℕ)
    (scale : Scale) (state : FiniteEulerRoleState q) :
    finiteTwistedScaleCarrierEquiv scaleStep q (scale, state) =
      (scaleStep scale, reversibleEulerFold state) :=
  rfl

@[simp]
theorem finiteTwistedScaleCarrierEquiv_symm_apply
    {Scale : Type*} (scaleStep : Scale ≃ Scale) (q : ℕ)
    (scale : Scale) (state : FiniteEulerRoleState q) :
    (finiteTwistedScaleCarrierEquiv scaleStep q).symm (scale, state) =
      (scaleStep.symm scale, reversibleEulerUnfold state) :=
  rfl

/-- Quantized twisted scale transport on the whole suspended wavefunction. -/
def finiteTwistedScaleWeilOperator
    {Scale : Type*} (scaleStep : Scale ≃ Scale) (q : ℕ) :
    FiniteSuspendedEulerWave Scale q ≃ₗ[ℂ]
      FiniteSuspendedEulerWave Scale q :=
  finitePermutationWaveEquiv
    (finiteTwistedScaleCarrierEquiv scaleStep q)

@[simp]
theorem finiteTwistedScaleWeilOperator_apply
    {Scale : Type*} (scaleStep : Scale ≃ Scale) (q : ℕ)
    (wave : FiniteSuspendedEulerWave Scale q)
    (scale : Scale) (state : FiniteEulerRoleState q) :
    finiteTwistedScaleWeilOperator scaleStep q wave (scale, state) =
      wave (scaleStep.symm scale, reversibleEulerUnfold state) :=
  rfl

/-- Exact inverse transport: no hierarchy or role information is discarded. -/
theorem finiteTwistedScaleWeilOperator_inverse
    {Scale : Type*} (scaleStep : Scale ≃ Scale) (q : ℕ)
    (wave : FiniteSuspendedEulerWave Scale q) :
    (finiteTwistedScaleWeilOperator scaleStep q).symm
        (finiteTwistedScaleWeilOperator scaleStep q wave) = wave := by
  simp

/-- Full finite suspended pairing preservation. -/
theorem finiteTwistedScaleWeilOperator_preserves_pairing
    {Scale : Type*} [Fintype Scale]
    (scaleStep : Scale ≃ Scale) (q : ℕ) [NeZero q]
    (left right : FiniteSuspendedEulerWave Scale q) :
    finiteCountingPairing
        (finiteTwistedScaleWeilOperator scaleStep q left)
        (finiteTwistedScaleWeilOperator scaleStep q right) =
      finiteCountingPairing left right :=
  finitePermutationWaveEquiv_preserves_pairing
    (finiteTwistedScaleCarrierEquiv scaleStep q) left right

/-- Full finite suspended energy preservation. -/
theorem finiteTwistedScaleWeilOperator_preserves_energy
    {Scale : Type*} [Fintype Scale]
    (scaleStep : Scale ≃ Scale) (q : ℕ) [NeZero q]
    (wave : FiniteSuspendedEulerWave Scale q) :
    finiteCountingEnergy (finiteTwistedScaleWeilOperator scaleStep q wave) =
      finiteCountingEnergy wave :=
  finitePermutationWaveEquiv_preserves_energy
    (finiteTwistedScaleCarrierEquiv scaleStep q) wave

/-- The suspended quantum transport is injective on the entire wavefunction,
so equality after transport never arises from scalar collapse. -/
theorem finiteTwistedScaleWeilOperator_injective
    {Scale : Type*} (scaleStep : Scale ≃ Scale) (q : ℕ) :
    Function.Injective (finiteTwistedScaleWeilOperator scaleStep q) :=
  (finiteTwistedScaleWeilOperator scaleStep q).injective

end

end NativeEulerAPFiniteTwistedScaleSuspension
end AnalyticEEP
end HatHull
end EEPRH
