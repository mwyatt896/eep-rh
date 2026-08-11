import EEPRH.AnalyticEEP.NativeChiralCAPFiberHilbertLift
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Positive continuous theta/CAP Hilbert carrier

This file constructs the first genuinely completed carrier used by the
continuous logarithmic-scale program.  The fibre has three arithmetic roles
(`visible`, `source`, and `reservoir`) in each of the two CAP companion
channels.  Hat chirality embeds those two channels into the already proved
four-channel positive CAP representation.  Taking `L²` over logarithmic
scale gives a complete positive Hilbert space.

No spectral parameter, Xi zero, admission law, or critical-line statement
occurs in this construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaCAPHilbertCarrier

open MeasureTheory
open NativeChiralCAPFiberHilbertLift

noncomputable section

/-- The three roles in one continuous theta source port. -/
abbrev ContinuousThetaRoleFiber :=
  PiLp 2 (fun _ : Fin 3 => ℂ)

/-- Two oppositely oriented CAP channels before the positive chiral lift. -/
abbrev ContinuousThetaCAPCoefficientFiber :=
  CAPFiberDomain ContinuousThetaRoleFiber

/-- The rank-four positive chiral realization of the two CAP channels. -/
abbrev ContinuousThetaCAPPositiveFiber :=
  CAPFiberCarrier ContinuousThetaRoleFiber

/-- `L²` coefficient profiles over logarithmic scale. -/
abbrev ContinuousThetaCAPCoefficientHilbert :=
  Lp ContinuousThetaCAPCoefficientFiber 2 (volume : Measure ℝ)

/-- The completed positive continuous theta/CAP Hilbert carrier. -/
abbrev ContinuousThetaCAPPositiveHilbert :=
  Lp ContinuousThetaCAPPositiveFiber 2 (volume : Measure ℝ)

/-- The finite-dimensional positive CAP embedding as a continuous map. -/
def continuousThetaCAPPositiveFiberCLM :
    ContinuousThetaCAPCoefficientFiber →L[ℂ]
      ContinuousThetaCAPPositiveFiber :=
  LinearMap.toContinuousLinearMap
    (capFiberPositiveEmbedding ContinuousThetaRoleFiber)

/-- Fibrewise positive CAP embedding on the completed logarithmic `L²`
carrier. -/
def continuousThetaCAPPositiveEmbedding :
    ContinuousThetaCAPCoefficientHilbert →L[ℂ]
      ContinuousThetaCAPPositiveHilbert :=
  (continuousThetaCAPPositiveFiberCLM).compLpL 2 volume

/-- The completed positive embedding acts pointwise almost everywhere. -/
theorem continuousThetaCAPPositiveEmbedding_ae
    (state : ContinuousThetaCAPCoefficientHilbert) :
    continuousThetaCAPPositiveEmbedding state =ᵐ[volume]
      fun x => continuousThetaCAPPositiveFiberCLM (state x) :=
  ContinuousLinearMap.coeFn_compLpL _ _

/-- The positive CAP lift loses no completed coefficient profile. -/
theorem continuousThetaCAPPositiveEmbedding_injective :
    Function.Injective continuousThetaCAPPositiveEmbedding := by
  intro left right heq
  apply Lp.ext (μ := volume)
  have hembed :
      (continuousThetaCAPPositiveEmbedding left : ℝ →
          ContinuousThetaCAPPositiveFiber) =ᵐ[volume]
        continuousThetaCAPPositiveEmbedding right :=
    Filter.Eventually.of_forall (fun _ => by rw [heq])
  filter_upwards [
      continuousThetaCAPPositiveEmbedding_ae left,
      continuousThetaCAPPositiveEmbedding_ae right,
      hembed] with x hleft hright hsame
  apply capFiberPositiveEmbedding_injective ContinuousThetaRoleFiber
  simpa [continuousThetaCAPPositiveFiberCLM] using
    hleft.symm.trans (hsame.trans hright)

/-- Projection from the four positive chiral channels back to the two native
CAP channels, using coordinates `2` and `3`. -/
def continuousThetaCAPPositiveFiberProjectionLinear :
    ContinuousThetaCAPPositiveFiber →ₗ[ℂ]
      ContinuousThetaCAPCoefficientFiber where
  toFun := fun state =>
    WithLp.toLp 2 ![
      WithLp.ofLp state 2,
      WithLp.ofLp state 3
    ]
  map_add' := by
    intro left right
    apply PiLp.ext
    intro index
    fin_cases index <;> simp
  map_smul' := by
    intro scalar state
    apply PiLp.ext
    intro index
    fin_cases index <;> simp

/-- The fibre projection is continuous. -/
def continuousThetaCAPPositiveFiberProjection :
    ContinuousThetaCAPPositiveFiber →L[ℂ]
      ContinuousThetaCAPCoefficientFiber :=
  LinearMap.toContinuousLinearMap
    continuousThetaCAPPositiveFiberProjectionLinear

/-- Completed pointwise projection from the positive carrier. -/
def continuousThetaCAPPositiveProjection :
    ContinuousThetaCAPPositiveHilbert →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  continuousThetaCAPPositiveFiberProjection.compLpL 2 volume

/-- Fibre projection is a left inverse of the positive embedding. -/
@[simp]
theorem continuousThetaCAPPositiveFiberProjection_leftInverse
    (state : ContinuousThetaCAPCoefficientFiber) :
    continuousThetaCAPPositiveFiberProjection
        (continuousThetaCAPPositiveFiberCLM state) = state := by
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [continuousThetaCAPPositiveFiberProjection,
      continuousThetaCAPPositiveFiberProjectionLinear,
      continuousThetaCAPPositiveFiberCLM,
      capFiberPositiveEmbedding]

/-- Completed projection is a left inverse of completed positive embedding. -/
theorem continuousThetaCAPPositiveProjection_leftInverse :
    Function.LeftInverse continuousThetaCAPPositiveProjection
      continuousThetaCAPPositiveEmbedding := by
  intro state
  apply Lp.ext (μ := volume)
  filter_upwards [
      continuousThetaCAPPositiveEmbedding_ae state,
      ContinuousLinearMap.coeFn_compLpL
        continuousThetaCAPPositiveFiberProjection
        (continuousThetaCAPPositiveEmbedding state)]
      with x hembed hproject
  change ((continuousThetaCAPPositiveFiberProjection.compLpL 2 volume)
      (continuousThetaCAPPositiveEmbedding state)) x = state x
  rw [hproject, hembed]
  exact continuousThetaCAPPositiveFiberProjection_leftInverse (state x)

/-- The completed positive embedding is split by a continuous left inverse. -/
def continuousThetaCAPPositiveEmbedding_hasLeftInverse :
    continuousThetaCAPPositiveEmbedding.HasLeftInverse :=
  ⟨continuousThetaCAPPositiveProjection,
    continuousThetaCAPPositiveProjection_leftInverse⟩

/-- Its image is therefore a closed positive Hilbert subspace. -/
theorem isClosed_range_continuousThetaCAPPositiveEmbedding :
    IsClosed (Set.range continuousThetaCAPPositiveEmbedding) :=
  continuousThetaCAPPositiveEmbedding_hasLeftInverse.isClosed_range

/-- The actual positive Hilbert space occupied by native two-channel CAP
profiles. -/
abbrev ContinuousThetaCAPEmbeddedPositiveHilbert :=
  continuousThetaCAPPositiveEmbedding.range

/-- The native coefficient Hilbert space is continuously equivalent to its
closed positive chiral image. -/
def continuousThetaCAPEmbeddedPositiveEquiv :
    ContinuousThetaCAPCoefficientHilbert ≃L[ℂ]
      ContinuousThetaCAPEmbeddedPositiveHilbert where
  toFun := fun state =>
    ⟨continuousThetaCAPPositiveEmbedding state,
      ⟨state, rfl⟩⟩
  invFun := fun state =>
    continuousThetaCAPPositiveProjection state
  map_add' := by
    intro left right
    apply Subtype.ext
    simp
  map_smul' := by
    intro scalar state
    apply Subtype.ext
    simp
  left_inv := continuousThetaCAPPositiveProjection_leftInverse
  right_inv := by
    intro state
    apply Subtype.ext
    obtain ⟨preimage, hpreimage⟩ := state.property
    change continuousThetaCAPPositiveEmbedding
        (continuousThetaCAPPositiveProjection state) = state
    rw [← hpreimage]
    simpa using congrArg continuousThetaCAPPositiveEmbedding
      (continuousThetaCAPPositiveProjection_leftInverse preimage)
  continuous_toFun := by
    fun_prop
  continuous_invFun := by
    fun_prop

/-- The embedded positive CAP image is complete because it is the range of a
split continuous injection. -/
noncomputable instance continuousThetaCAPEmbeddedPositiveHilbert_completeSpace :
    CompleteSpace ContinuousThetaCAPEmbeddedPositiveHilbert := by
  letI hclosed : IsClosed
      (continuousThetaCAPPositiveEmbedding.range :
        Set ContinuousThetaCAPPositiveHilbert) := by
    change IsClosed (Set.range continuousThetaCAPPositiveEmbedding)
    exact isClosed_range_continuousThetaCAPPositiveEmbedding
  exact IsClosed.completeSpace_coe

/-- Schwartz coefficient profiles form the parameter-independent legal
analytic core before the differential CAP constraints are imposed. -/
abbrev ContinuousThetaCAPSchwartzCore :=
  SchwartzMap ℝ ContinuousThetaCAPCoefficientFiber

/-- Inclusion of the Schwartz core into the coefficient `L²` carrier. -/
def continuousThetaCAPCoreInclusion :
    ContinuousThetaCAPSchwartzCore →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  SchwartzMap.toLpCLM ℂ ContinuousThetaCAPCoefficientFiber 2 volume

/-- The continuous theta/CAP Schwartz core is dense in the coefficient
Hilbert carrier. -/
theorem denseRange_continuousThetaCAPCoreInclusion :
    DenseRange continuousThetaCAPCoreInclusion := by
  exact SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top

/-- The Schwartz-to-`L²` inclusion is injective. -/
theorem continuousThetaCAPCoreInclusion_injective :
    Function.Injective continuousThetaCAPCoreInclusion := by
  exact SchwartzMap.injective_toLp 2 volume

/-- Positive completion of a Schwartz core profile. -/
def continuousThetaCAPPositiveCoreInclusion :
    ContinuousThetaCAPSchwartzCore →L[ℂ]
      ContinuousThetaCAPPositiveHilbert :=
  continuousThetaCAPPositiveEmbedding.comp
    continuousThetaCAPCoreInclusion

/-! ## The genuine unbounded logarithmic-scale core -/

/-- The dense submodule of coefficient `L²` profiles represented by Schwartz
functions.  This is a domain, rather than an everywhere-defined operator
carrier. -/
def continuousThetaCAPCoreDomain :
    Submodule ℂ ContinuousThetaCAPCoefficientHilbert :=
  LinearMap.range continuousThetaCAPCoreInclusion.toLinearMap

/-- The Schwartz core identified with its image inside coefficient `L²`. -/
def continuousThetaCAPCoreRangeEquiv :
    ContinuousThetaCAPSchwartzCore ≃ₗ[ℂ]
      continuousThetaCAPCoreDomain :=
  LinearEquiv.ofInjective continuousThetaCAPCoreInclusion.toLinearMap
    continuousThetaCAPCoreInclusion_injective

/-- The logarithmic momentum `-i d/dt` on the Schwartz core, with values in
coefficient `L²`. -/
def continuousThetaCAPSchwartzMomentum :
    ContinuousThetaCAPSchwartzCore →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  continuousThetaCAPCoreInclusion.comp
    ((-Complex.I) •
      SchwartzMap.derivCLM ℂ ContinuousThetaCAPCoefficientFiber)

/-- The densely defined logarithmic momentum operator.  Its domain is
exactly the Schwartz image; no value is assigned to an arbitrary `L²`
profile. -/
def continuousThetaCAPMomentumCore :
    ContinuousThetaCAPCoefficientHilbert →ₗ.[ℂ]
      ContinuousThetaCAPCoefficientHilbert where
  domain := continuousThetaCAPCoreDomain
  toFun := continuousThetaCAPSchwartzMomentum.toLinearMap.comp
    continuousThetaCAPCoreRangeEquiv.symm.toLinearMap

/-- The momentum core really has dense domain. -/
theorem dense_continuousThetaCAPMomentumCore_domain :
    Dense (continuousThetaCAPMomentumCore.domain :
      Set ContinuousThetaCAPCoefficientHilbert) := by
  have hdomain :
      (continuousThetaCAPMomentumCore.domain :
          Set ContinuousThetaCAPCoefficientHilbert) =
        Set.range continuousThetaCAPCoreInclusion := by
    ext state
    simp [continuousThetaCAPMomentumCore,
      continuousThetaCAPCoreDomain]
  rw [hdomain]
  exact denseRange_continuousThetaCAPCoreInclusion

/-- On a named Schwartz profile, the partial operator is exactly
`-i d/dt`. -/
theorem continuousThetaCAPMomentumCore_apply
    (state : ContinuousThetaCAPSchwartzCore) :
    continuousThetaCAPMomentumCore
        (continuousThetaCAPCoreRangeEquiv state) =
      continuousThetaCAPSchwartzMomentum state := by
  change continuousThetaCAPSchwartzMomentum
      (continuousThetaCAPCoreRangeEquiv.symm
        (continuousThetaCAPCoreRangeEquiv state)) = _
  rw [LinearEquiv.symm_apply_apply]

end

end NativeContinuousThetaCAPHilbertCarrier
end AnalyticEEP
end HatHull
end EEPRH
