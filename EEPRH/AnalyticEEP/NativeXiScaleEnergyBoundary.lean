import EEPRH.AnalyticEEP.NativeXiScaleCyclicSector

/-!
# Energy boundary for the native Xi Hat-scale action

The global native Xi operator is parameter-sensitive, while the native Hat
inflation/deflation action is unitary.  This file tests the most direct energy
ledger obtained by combining them:

`E_{σ,τ}(state) = ‖XiEEP(σ,τ) • state‖²`.

The energy is nonnegative and its value on the fixed legal test state
vanishes exactly at a native Xi zero.  Nevertheless, exact commutation with
the Hat scale shift makes this energy constant along every integral
inflation/deflation orbit.  In particular, it cannot be strictly dissipative
at any spectral parameter.

This is a constructive boundary theorem.  It does not prove zero-mode
passivity or locate any Xi zero.  It proves that the bare commuting
Xi-multiplication operator and unitary Hat scale flow cannot supply the
missing parameter-sensitive contraction without an additional arithmetic
coupling.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiScaleEnergyBoundary

open scoped Classical RealInnerProductSpace
open NativeXiHatOperator
open NativeXiCyclic
open NativeCompletedXiEEP
open NativeSpectralHatCoupling

noncomputable section

/-- Squared Hilbert energy after applying the global native Xi operator. -/
def nativeXiScaleEnergy
    (σ τ : ℝ)
    (state : SpectralHatHilbert) :
    ℝ :=
  ‖nativeXiHatOperator σ τ state‖ ^ 2

/-- The direct native Xi scale energy is nonnegative. -/
theorem nativeXiScaleEnergy_nonneg
    (σ τ : ℝ)
    (state : SpectralHatHilbert) :
    0 ≤ nativeXiScaleEnergy σ τ state := by
  exact sq_nonneg _

/--
The test-state energy vanishes exactly at a native Xi zero.

Thus the energy has the correct zero dictionary even though its scale
dynamics below are neutral.
-/
theorem nativeXiScaleEnergy_testState_eq_zero_iff
    (σ τ : ℝ) :
    nativeXiScaleEnergy σ τ xiOperatorTestState = 0 ↔
      nativeXiEEP σ τ = 0 := by
  change ‖nativeXiScaleSeed σ τ‖ ^ 2 = 0 ↔
    nativeXiEEP σ τ = 0
  rw [sq_eq_zero_iff, norm_eq_zero,
    nativeXiScaleSeed_eq_zero_iff]

/--
One native inflation step preserves the Xi energy exactly.

The proof uses only operator-scale commutation and unitarity.
-/
theorem nativeXiScaleEnergy_shift
    (σ τ : ℝ)
    (state : SpectralHatHilbert) :
    nativeXiScaleEnergy σ τ
        (coupledHatScaleShiftEquiv state) =
      nativeXiScaleEnergy σ τ state := by
  unfold nativeXiScaleEnergy
  have hcomm :=
    DFunLike.congr_fun
      (nativeXiHatOperator_commutes_scale σ τ)
      state
  change
    coupledHatScaleShiftEquiv
        (nativeXiHatOperator σ τ state) =
      nativeXiHatOperator σ τ
        (coupledHatScaleShiftEquiv state) at hcomm
  rw [← hcomm]
  exact congrArg (fun value : ℝ => value ^ 2)
    (coupledHatScaleShiftEquiv.norm_map
      (nativeXiHatOperator σ τ state))

/-- One native deflation step also preserves the Xi energy exactly. -/
theorem nativeXiScaleEnergy_unshift
    (σ τ : ℝ)
    (state : SpectralHatHilbert) :
    nativeXiScaleEnergy σ τ
        (coupledHatScaleShiftEquiv.symm state) =
      nativeXiScaleEnergy σ τ state := by
  have hshift :=
    nativeXiScaleEnergy_shift σ τ
      (coupledHatScaleShiftEquiv.symm state)
  calc
    nativeXiScaleEnergy σ τ
        (coupledHatScaleShiftEquiv.symm state) =
      nativeXiScaleEnergy σ τ
        (coupledHatScaleShiftEquiv
          (coupledHatScaleShiftEquiv.symm state)) :=
      hshift.symm
    _ = nativeXiScaleEnergy σ τ state := by
      rw [coupledHatScaleShiftEquiv.apply_symm_apply]

/--
The direct Xi scale energy is never strictly decreasing on all nonzero
states: the unitary Hat shift preserves it identically.
-/
theorem not_nativeXiScaleEnergy_strictly_dissipative
    (σ τ : ℝ) :
    ¬ ∀ state : SpectralHatHilbert,
        state ≠ 0 →
          nativeXiScaleEnergy σ τ
              (coupledHatScaleShiftEquiv state) <
            nativeXiScaleEnergy σ τ state := by
  intro hstrict
  have htest :=
    hstrict xiOperatorTestState
      xiOperatorTestState_ne_zero
  rw [nativeXiScaleEnergy_shift] at htest
  exact (lt_irrefl _ htest)

/--
At a native Xi zero, the direct energy vanishes for every state.  This gives
no scale-direction inequality from which the real spectral coordinate could
be recovered.
-/
theorem nativeXiScaleEnergy_eq_zero_of_nativeXiEEP_eq_zero
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0)
    (state : SpectralHatHilbert) :
    nativeXiScaleEnergy σ τ state = 0 := by
  rw [nativeXiScaleEnergy,
    (nativeXiHatOperator_eq_zero_iff σ τ).2 hXi]
  simp

end

end NativeXiScaleEnergyBoundary
end AnalyticEEP
end HatHull
end EEPRH
