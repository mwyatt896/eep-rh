import EEPRH.AnalyticEEP.NativeHatThetaChannelHilbert
import EEPRH.AnalyticEEP.NativeXiScaleCyclicSector
import EEPRH.AnalyticEEP.NativeXiMellinEnergy

/-!
# The two-sided-to-one-sided Hat theta intertwining boundary

The native Xi/Mellin carrier has an invertible two-sided Hat scale shift.
The concrete theta-channel carrier has the unilateral right shift

`(x₀, x₁, ...) ↦ (0, x₀, x₁, ...)`.

These two dynamics cannot be related by an exact forward semiconjugacy:
every map from a surjective source evolution to the unilateral shift that
commutes with one step is identically zero.  No linearity, continuity, or
measurability assumption is needed.

The proof is elementary and exact.  Surjectivity lets us pull any source
state backward by arbitrarily many steps.  After `n + 1` forward unilateral
shifts, target coordinate `n` is zero.  Hence every coordinate of every image
vanishes.

This identifies the precise carrier mismatch.  A nonzero arithmetic bridge
must reverse orientation to the coisometric left shift, retain a bilateral
reservoir, or add an explicit incoming boundary channel.  It cannot be a
direct exact intertwiner from the invertible Xi/Hat scale action to the
one-sided inflation isometry.

No Gamma, zeta, Xi-zero location, critical-line statement, RH statement, or
additional postulate is assumed.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatThetaIntertwiningBoundary

open NativeHatThetaChannelHilbert
open NativeCompletedXiEEP
open NativeSpectralHatCoupling
open NativeXiCyclic
open NativeXiMellinEnergy

noncomputable section

/-! ## Generic surjective-to-unilateral no-go -/

/--
Every exact semiconjugacy from a surjective evolution to the unilateral Hat
inflation shift is zero.

The source is deliberately an arbitrary type and the bridge an arbitrary
function.  The obstruction is dynamical, not linear or topological.
-/
theorem eq_zero_of_surjective_semiconjugacy_to_hatInflation
    {Source : Type*}
    (sourceStep : Source → Source)
    (hsourceStep : Function.Surjective sourceStep)
    (bridge : Source → HatThetaChannelHilbert)
    (hbridge :
      ∀ state : Source,
        bridge (sourceStep state) =
          hatInflationShift (bridge state)) :
    ∀ state : Source, bridge state = 0 := by
  have hcoordinate :
      ∀ depth : ℕ, ∀ state : Source,
        bridge state depth = 0 := by
    intro depth
    induction depth with
    | zero =>
        intro state
        obtain ⟨previous, hprevious⟩ :=
          hsourceStep state
        rw [← hprevious, hbridge]
        exact rightShift_zero_apply (bridge previous)
    | succ depth ih =>
        intro state
        obtain ⟨previous, hprevious⟩ :=
          hsourceStep state
        rw [← hprevious, hbridge]
        exact
          (rightShift_succ_apply
            (bridge previous) depth).trans
              (ih previous)
  intro state
  apply lp.ext
  funext depth
  exact hcoordinate depth state

/-! ## The concrete Xi/Hat scale carrier -/

/--
Any exact forward intertwiner from the invertible two-channel Hat scale
action to the unilateral theta inflation carrier is identically zero.
-/
theorem no_twoSided_to_unilateral_inflation_semiconjugacy
    (bridge :
      SpectralHatHilbert →
        HatThetaChannelHilbert)
    (hbridge :
      ∀ state : SpectralHatHilbert,
        bridge (coupledHatScaleShiftEquiv state) =
          hatInflationShift (bridge state)) :
    ∀ state : SpectralHatHilbert,
      bridge state = 0 := by
  exact
    eq_zero_of_surjective_semiconjugacy_to_hatInflation
      coupledHatScaleShiftEquiv
      coupledHatScaleShiftEquiv.surjective
      bridge hbridge

/--
In particular, an exact forward intertwiner sends every paired Mellin mode
to the zero one-sided theta-channel state.
-/
theorem no_nonzero_pairedMellinMode_forward_intertwiner
    {σ τ : ℝ}
    (bridge :
      SpectralHatHilbert →
        HatThetaChannelHilbert)
    (hbridge :
      ∀ state : SpectralHatHilbert,
        bridge (coupledHatScaleShiftEquiv state) =
          hatInflationShift (bridge state)) :
    bridge (pairedMellinHatMode σ τ) = 0 := by
  exact
    no_twoSided_to_unilateral_inflation_semiconjugacy
      bridge hbridge
      (pairedMellinHatMode σ τ)

/--
At a native Xi zero the paired Mellin mode is independently known to be
nonzero.  Hence no injective bridge can satisfy the forbidden exact forward
intertwining law.
-/
theorem no_injective_pairedMellinMode_forward_intertwiner
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ = 0)
    (bridge :
      SpectralHatHilbert →
        HatThetaChannelHilbert)
    (hbridge :
      ∀ state : SpectralHatHilbert,
        bridge (coupledHatScaleShiftEquiv state) =
          hatInflationShift (bridge state))
    (hInjective : Function.Injective bridge) :
    False := by
  have hmode :
      pairedMellinHatMode σ τ ≠ 0 :=
    pairedMellinHatMode_ne_zero_of_nativeXiEEP_eq_zero
      hXi
  apply hmode
  apply hInjective
  rw [
    no_nonzero_pairedMellinMode_forward_intertwiner
      bridge hbridge,
    no_twoSided_to_unilateral_inflation_semiconjugacy
      bridge hbridge 0
  ]

end

end NativeHatThetaIntertwiningBoundary
end AnalyticEEP
end HatHull
end EEPRH
