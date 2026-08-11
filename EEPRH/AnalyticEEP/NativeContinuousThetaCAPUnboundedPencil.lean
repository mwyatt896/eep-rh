import EEPRH.AnalyticEEP.NativeContinuousThetaCAPHilbertCarrier

/-!
# The unbounded continuous theta/CAP pencil on its legal core

The logarithmic derivative is genuinely unbounded, so the analytic pencil
cannot be represented by an everywhere-defined matrix.  This file builds the
two core maps

`L ψ = E ψ`,

`G ψ = E (-i ψ') + E (S ψ)`,

where `E` is the positive chiral CAP embedding and `S` is the authenticated
CAP companion substitution.  Both maps are defined on the dense Schwartz
core.  The construction is parameter-free and does not mention a Xi zero,
admission, or the critical line.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaCAPUnboundedPencil

open MeasureTheory
open NativeChiralCAPFiberHilbertLift
open NativeContinuousThetaCAPHilbertCarrier

noncomputable section

/-- The occurrence-derived CAP substitution followed by the positive chiral
embedding, as a continuous finite-dimensional fibre map. -/
def continuousThetaCAPGaugedGeneratorFiberCLM :
    ContinuousThetaCAPCoefficientFiber →L[ℂ]
      ContinuousThetaCAPPositiveFiber :=
  LinearMap.toContinuousLinearMap
    (capFiberGaugedGenerator ContinuousThetaRoleFiber)

/-- Pointwise CAP gauged generator on completed logarithmic `L²`. -/
def continuousThetaCAPGaugedGenerator :
    ContinuousThetaCAPCoefficientHilbert →L[ℂ]
      ContinuousThetaCAPPositiveHilbert :=
  continuousThetaCAPGaugedGeneratorFiberCLM.compLpL 2 volume

/-- The bounded CAP part acts fibrewise almost everywhere. -/
theorem continuousThetaCAPGaugedGenerator_ae
    (state : ContinuousThetaCAPCoefficientHilbert) :
    continuousThetaCAPGaugedGenerator state =ᵐ[volume]
      fun x => continuousThetaCAPGaugedGeneratorFiberCLM (state x) :=
  ContinuousLinearMap.coeFn_compLpL _ _

/-- Positive completion of `-i d/dt` on the Schwartz core. -/
def continuousThetaCAPPositiveMomentumCore :
    ContinuousThetaCAPSchwartzCore →L[ℂ]
      ContinuousThetaCAPPositiveHilbert :=
  continuousThetaCAPPositiveCoreInclusion.comp
    ((-Complex.I) •
      SchwartzMap.derivCLM ℂ ContinuousThetaCAPCoefficientFiber)

/-- The unbounded generator map on the dense core: logarithmic momentum plus
the occurrence-derived CAP substitution. -/
def continuousThetaCAPCoreGenerator :
    ContinuousThetaCAPSchwartzCore →L[ℂ]
      ContinuousThetaCAPPositiveHilbert :=
  continuousThetaCAPPositiveMomentumCore +
    continuousThetaCAPGaugedGenerator.comp
      continuousThetaCAPCoreInclusion

/-- The positive carrier map on the same dense core. -/
def continuousThetaCAPCoreCarrier :
    ContinuousThetaCAPSchwartzCore →L[ℂ]
      ContinuousThetaCAPPositiveHilbert :=
  continuousThetaCAPPositiveCoreInclusion

/-- The core generator is independent of the spectral parameter. -/
def continuousThetaCAPCorePencil
    (alpha : ℂ) :
    ContinuousThetaCAPSchwartzCore →L[ℂ]
      ContinuousThetaCAPPositiveHilbert :=
  continuousThetaCAPCoreGenerator +
    alpha • continuousThetaCAPCoreCarrier

/-- The core pencil expands into its derivative, CAP, and parameter terms. -/
theorem continuousThetaCAPCorePencil_apply
    (alpha : ℂ)
    (state : ContinuousThetaCAPSchwartzCore) :
    continuousThetaCAPCorePencil alpha state =
      continuousThetaCAPPositiveMomentumCore state +
        continuousThetaCAPGaugedGenerator
          (continuousThetaCAPCoreInclusion state) +
        alpha • continuousThetaCAPPositiveCoreInclusion state := by
  rfl

/-- The CAP part of the generalized pencil is symmetric in the completed
positive Hilbert carrier.  This is the global `L²` lift of the already proved
finite-fibre chiral identity. -/
theorem continuousThetaCAPGaugedGenerator_symmetric
    (left right : ContinuousThetaCAPCoefficientHilbert) :
    inner ℂ
        (continuousThetaCAPGaugedGenerator left)
        (continuousThetaCAPPositiveEmbedding right) =
      inner ℂ
        (continuousThetaCAPPositiveEmbedding left)
        (continuousThetaCAPGaugedGenerator right) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [
      continuousThetaCAPGaugedGenerator_ae left,
      continuousThetaCAPPositiveEmbedding_ae right,
      continuousThetaCAPPositiveEmbedding_ae left,
      continuousThetaCAPGaugedGenerator_ae right] with x hGl hLr hLl hGr
  rw [hGl, hLr, hLl, hGr]
  exact capFiberSubstitution_symmetric ContinuousThetaRoleFiber
    (left x) (right x)

/-- In particular, the bounded CAP part is symmetric on the legal Schwartz
core. -/
theorem continuousThetaCAPCoreCAPPart_symmetric
    (left right : ContinuousThetaCAPSchwartzCore) :
    inner ℂ
        (continuousThetaCAPGaugedGenerator
          (continuousThetaCAPCoreInclusion left))
        (continuousThetaCAPPositiveCoreInclusion right) =
      inner ℂ
        (continuousThetaCAPPositiveCoreInclusion left)
        (continuousThetaCAPGaugedGenerator
          (continuousThetaCAPCoreInclusion right)) := by
  exact continuousThetaCAPGaugedGenerator_symmetric
    (continuousThetaCAPCoreInclusion left)
    (continuousThetaCAPCoreInclusion right)

/-! ## The unbounded momentum Green identity -/

open scoped ComplexConjugate

/-- The complex Hilbert inner product, regarded as a real-bilinear continuous
pairing.  This is the form required by the Schwartz integration-by-parts
theorem. -/
def continuousThetaCAPInnerRealLinear :
    ContinuousThetaCAPPositiveFiber →ₗ[ℝ]
      ContinuousThetaCAPPositiveFiber →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun left right => inner ℂ left right)
    (by intro left₁ left₂ right; exact inner_add_left left₁ left₂ right)
    (by
      intro scalar left right
      simpa [RCLike.real_smul_eq_coe_smul] using
        inner_smul_real_left (𝕜 := ℂ) left right scalar)
    (by intro left right₁ right₂; exact inner_add_right left right₁ right₂)
    (by
      intro scalar left right
      simpa [RCLike.real_smul_eq_coe_smul] using
        inner_smul_real_right (𝕜 := ℂ) left right scalar)

/-- Continuous real-bilinear inner pairing on the positive CAP fibre. -/
def continuousThetaCAPInnerReal :
    ContinuousThetaCAPPositiveFiber →L[ℝ]
      ContinuousThetaCAPPositiveFiber →L[ℝ] ℂ :=
  continuousThetaCAPInnerRealLinear.mkContinuous₂ 1 (by
    intro left right
    change ‖inner ℂ left right‖ ≤ 1 * ‖left‖ * ‖right‖
    simpa using norm_inner_le_norm left right)

/-- Vector-valued Schwartz integration by parts for the positive CAP fibre. -/
theorem continuousThetaCAP_integral_inner_deriv
    (left right : SchwartzMap ℝ ContinuousThetaCAPPositiveFiber) :
    (∫ x, inner ℂ (deriv left x) (right x)) =
      -(∫ x, inner ℂ (left x) (deriv right x)) := by
  have h := SchwartzMap.integral_bilinear_deriv_right_eq_neg_left
    left right continuousThetaCAPInnerReal
  change (∫ x, inner ℂ (left x) (deriv right x)) =
    -(∫ x, inner ℂ (deriv left x) (right x)) at h
  have hn := congrArg Neg.neg h
  simpa using hn.symm

/-- The logarithmic momentum `-i d/dt` is symmetric on vector-valued
Schwartz profiles. -/
theorem continuousThetaCAPSchwartzMomentum_symmetric
    (left right : SchwartzMap ℝ ContinuousThetaCAPPositiveFiber) :
    inner ℂ
        (((-Complex.I) • SchwartzMap.derivCLM ℂ _ left).toLp 2 volume)
        (right.toLp 2 volume) =
      inner ℂ
        (left.toLp 2 volume)
        (((-Complex.I) • SchwartzMap.derivCLM ℂ _ right).toLp 2 volume) := by
  rw [SchwartzMap.inner_toL2_toL2_eq _ _ volume,
    SchwartzMap.inner_toL2_toL2_eq _ _ volume]
  change (∫ x, inner ℂ ((-Complex.I) • deriv left x) (right x)) =
    ∫ x, inner ℂ (left x) ((-Complex.I) • deriv right x)
  simp only [inner_smul_left, inner_smul_right]
  rw [show starRingEnd ℂ (-Complex.I) = Complex.I by simp]
  rw [integral_const_mul, integral_const_mul,
    continuousThetaCAP_integral_inner_deriv]
  ring

/-- A coefficient Schwartz profile embedded pointwise into the positive CAP
fibre. -/
def continuousThetaCAPEmbeddedSchwartz
    (state : ContinuousThetaCAPSchwartzCore) :
    SchwartzMap ℝ ContinuousThetaCAPPositiveFiber :=
  state.postcompCLM continuousThetaCAPPositiveFiberCLM

/-- Constant positive CAP embedding commutes with logarithmic
differentiation. -/
theorem continuousThetaCAPEmbeddedSchwartz_deriv
    (state : ContinuousThetaCAPSchwartzCore) :
    continuousThetaCAPEmbeddedSchwartz
        (SchwartzMap.derivCLM ℂ _ state) =
      SchwartzMap.derivCLM ℂ _
        (continuousThetaCAPEmbeddedSchwartz state) := by
  apply SchwartzMap.ext
  intro x
  change continuousThetaCAPPositiveFiberCLM (deriv state x) =
    deriv (fun t => continuousThetaCAPPositiveFiberCLM (state t)) x
  have hcomp := fderiv_comp_deriv x
    (continuousThetaCAPPositiveFiberCLM.restrictScalars ℝ).differentiableAt
    state.differentiableAt
  rw [ContinuousLinearMap.fderiv] at hcomp
  exact hcomp.symm

/-- The completed core carrier is the `L²` class of the pointwise positive
Schwartz embedding. -/
theorem continuousThetaCAPPositiveCoreInclusion_eq_toLp
    (state : ContinuousThetaCAPSchwartzCore) :
    continuousThetaCAPPositiveCoreInclusion state =
      (continuousThetaCAPEmbeddedSchwartz state).toLp 2 volume := by
  apply Lp.ext (μ := volume)
  filter_upwards [
      continuousThetaCAPPositiveEmbedding_ae
        (continuousThetaCAPCoreInclusion state),
      state.coeFn_toLp 2 volume,
      (continuousThetaCAPEmbeddedSchwartz state).coeFn_toLp 2 volume]
      with x hpositive hcoefficient hembedded
  have hcoefficient' :
      continuousThetaCAPCoreInclusion state x = state x := by
    simpa [continuousThetaCAPCoreInclusion] using hcoefficient
  change continuousThetaCAPPositiveCoreInclusion state x =
    (continuousThetaCAPEmbeddedSchwartz state).toLp 2 volume x
  rw [show continuousThetaCAPPositiveCoreInclusion state =
      continuousThetaCAPPositiveEmbedding
        (continuousThetaCAPCoreInclusion state) by rfl]
  rw [hpositive, hcoefficient', hembedded]
  rfl

/-- The concrete positive momentum map is the `L²` class of `-i` times the
derivative of the embedded Schwartz profile. -/
theorem continuousThetaCAPPositiveMomentumCore_eq_toLp
    (state : ContinuousThetaCAPSchwartzCore) :
    continuousThetaCAPPositiveMomentumCore state =
      (((-Complex.I) • SchwartzMap.derivCLM ℂ _
        (continuousThetaCAPEmbeddedSchwartz state)).toLp 2 volume) := by
  rw [show continuousThetaCAPPositiveMomentumCore state =
      continuousThetaCAPPositiveCoreInclusion
        (((-Complex.I) • SchwartzMap.derivCLM ℂ _) state) by rfl]
  rw [continuousThetaCAPPositiveCoreInclusion_eq_toLp]
  congr 1
  rw [show continuousThetaCAPEmbeddedSchwartz
      (((-Complex.I) • SchwartzMap.derivCLM ℂ _) state) =
        (-Complex.I) • continuousThetaCAPEmbeddedSchwartz
          (SchwartzMap.derivCLM ℂ _ state) by
    apply SchwartzMap.ext
    intro x
    simp [continuousThetaCAPEmbeddedSchwartz]]
  rw [continuousThetaCAPEmbeddedSchwartz_deriv]

/-- The actual completed positive momentum term is symmetric on the legal
coefficient Schwartz core. -/
theorem continuousThetaCAPPositiveMomentumCore_symmetric
    (left right : ContinuousThetaCAPSchwartzCore) :
    inner ℂ
        (continuousThetaCAPPositiveMomentumCore left)
        (continuousThetaCAPPositiveCoreInclusion right) =
      inner ℂ
        (continuousThetaCAPPositiveCoreInclusion left)
        (continuousThetaCAPPositiveMomentumCore right) := by
  rw [continuousThetaCAPPositiveMomentumCore_eq_toLp,
    continuousThetaCAPPositiveMomentumCore_eq_toLp,
    continuousThetaCAPPositiveCoreInclusion_eq_toLp,
    continuousThetaCAPPositiveCoreInclusion_eq_toLp]
  exact continuousThetaCAPSchwartzMomentum_symmetric
    (continuousThetaCAPEmbeddedSchwartz left)
    (continuousThetaCAPEmbeddedSchwartz right)

/-- The full unbounded continuous theta/CAP generalized pencil is symmetric
on its dense Schwartz core.  This theorem combines the unbounded Green
identity with the authenticated finite CAP incidence symmetry. -/
theorem continuousThetaCAPCoreGenerator_symmetric
    (left right : ContinuousThetaCAPSchwartzCore) :
    inner ℂ
        (continuousThetaCAPCoreGenerator left)
        (continuousThetaCAPCoreCarrier right) =
      inner ℂ
        (continuousThetaCAPCoreCarrier left)
        (continuousThetaCAPCoreGenerator right) := by
  simp only [continuousThetaCAPCoreGenerator,
    continuousThetaCAPCoreCarrier, ContinuousLinearMap.add_apply,
    inner_add_left, inner_add_right]
  rw [continuousThetaCAPPositiveMomentumCore_symmetric]
  congr 1
  change inner ℂ
      (continuousThetaCAPGaugedGenerator
        (continuousThetaCAPCoreInclusion left))
      (continuousThetaCAPPositiveCoreInclusion right) =
    inner ℂ
      (continuousThetaCAPPositiveCoreInclusion left)
      (continuousThetaCAPGaugedGenerator
        (continuousThetaCAPCoreInclusion right))
  exact continuousThetaCAPCoreCAPPart_symmetric left right

/-! ## Closed positive realization of the symmetric core -/

/-- The native two-channel CAP companion substitution as a continuous fibre
map. -/
def continuousThetaCAPCompanionFiberCLM :
    ContinuousThetaCAPCoefficientFiber →L[ℂ]
      ContinuousThetaCAPCoefficientFiber :=
  LinearMap.toContinuousLinearMap
    (capFiberCompanionSubstitution ContinuousThetaRoleFiber)

/-- Finite-fibre factorization of the gauged CAP generator. -/
theorem continuousThetaCAPGaugedGeneratorFiber_factorization
    (state : ContinuousThetaCAPCoefficientFiber) :
    continuousThetaCAPGaugedGeneratorFiberCLM state =
      continuousThetaCAPPositiveFiberCLM
        (continuousThetaCAPCompanionFiberCLM state) := by
  change capFiberGaugedGenerator ContinuousThetaRoleFiber state =
    capFiberPositiveEmbedding ContinuousThetaRoleFiber
      (capFiberCompanionSubstitution ContinuousThetaRoleFiber state)
  rfl

/-- Equality of the finite-dimensional fibre maps underlying the CAP
factorization. -/
theorem continuousThetaCAPGaugedGeneratorFiberCLM_factorization :
    continuousThetaCAPGaugedGeneratorFiberCLM =
      continuousThetaCAPPositiveFiberCLM.comp
        continuousThetaCAPCompanionFiberCLM := by
  apply ContinuousLinearMap.ext
  intro state
  exact continuousThetaCAPGaugedGeneratorFiber_factorization state

/-- Pointwise `L²` lifting preserves composition for the two concrete CAP
fibre maps.  Naming this small functoriality fact prevents Lean from
repeatedly unfolding the four-channel `PiLp` representation. -/
theorem continuousThetaCAPCompanionEmbedding_compLpL :
    (continuousThetaCAPPositiveFiberCLM.comp
        continuousThetaCAPCompanionFiberCLM).compLpL 2
          (volume : Measure ℝ) =
      (continuousThetaCAPPositiveFiberCLM.compLpL 2
        (volume : Measure ℝ)).comp
        (continuousThetaCAPCompanionFiberCLM.compLpL 2
          (volume : Measure ℝ)) := by
  ext state
  filter_upwards [
      ContinuousLinearMap.coeFn_compLpL
        (continuousThetaCAPPositiveFiberCLM.comp
          continuousThetaCAPCompanionFiberCLM) state,
      ContinuousLinearMap.coeFn_compLpL
        continuousThetaCAPCompanionFiberCLM state,
      ContinuousLinearMap.coeFn_compLpL
        continuousThetaCAPPositiveFiberCLM
        (continuousThetaCAPCompanionFiberCLM.compLpL 2
          (volume : Measure ℝ) state)]
      with x hcombined hcompanion hembedding
  rw [hcombined]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hembedding, hcompanion]

/-- Pointwise native CAP companion substitution on coefficient `L²`. -/
def continuousThetaCAPCompanion :
    ContinuousThetaCAPCoefficientHilbert →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  continuousThetaCAPCompanionFiberCLM.compLpL 2 volume

/-- The gauged positive generator is exactly positive embedding after native
CAP substitution. -/
theorem continuousThetaCAPGaugedGenerator_eq_embedding_companion
    (state : ContinuousThetaCAPCoefficientHilbert) :
    continuousThetaCAPGaugedGenerator state =
      continuousThetaCAPPositiveEmbedding
        (continuousThetaCAPCompanion state) := by
  change continuousThetaCAPGaugedGeneratorFiberCLM.compLpL 2 volume state =
    ((continuousThetaCAPPositiveFiberCLM.compLpL 2 volume).comp
      (continuousThetaCAPCompanionFiberCLM.compLpL 2 volume)) state
  rw [continuousThetaCAPGaugedGeneratorFiberCLM_factorization,
    continuousThetaCAPCompanionEmbedding_compLpL]

/-- The native coefficient-valued core generator before passing to the
positive embedded image. -/
def continuousThetaCAPCoefficientCoreGenerator :
    ContinuousThetaCAPSchwartzCore →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  continuousThetaCAPSchwartzMomentum +
    continuousThetaCAPCompanion.comp
      continuousThetaCAPCoreInclusion

/-- Positive embedding of the native coefficient generator is the already
constructed unbounded positive generator. -/
theorem continuousThetaCAPCoefficientCoreGenerator_embed
    (state : ContinuousThetaCAPSchwartzCore) :
    continuousThetaCAPPositiveEmbedding
        (continuousThetaCAPCoefficientCoreGenerator state) =
      continuousThetaCAPCoreGenerator state := by
  change continuousThetaCAPPositiveEmbedding
      (continuousThetaCAPSchwartzMomentum state +
        continuousThetaCAPCompanion
          (continuousThetaCAPCoreInclusion state)) =
    continuousThetaCAPPositiveMomentumCore state +
      continuousThetaCAPGaugedGenerator
        (continuousThetaCAPCoreInclusion state)
  rw [map_add]
  congr 1

/-- Dense core inclusion into the closed positive CAP image. -/
def continuousThetaCAPEmbeddedCoreInclusion :
    ContinuousThetaCAPSchwartzCore →L[ℂ]
      ContinuousThetaCAPEmbeddedPositiveHilbert :=
  continuousThetaCAPEmbeddedPositiveEquiv.toContinuousLinearMap.comp
    continuousThetaCAPCoreInclusion

/-- Native core generator with values in the same embedded positive Hilbert
space. -/
def continuousThetaCAPEmbeddedCoreGenerator :
    ContinuousThetaCAPSchwartzCore →L[ℂ]
      ContinuousThetaCAPEmbeddedPositiveHilbert :=
  continuousThetaCAPEmbeddedPositiveEquiv.toContinuousLinearMap.comp
    continuousThetaCAPCoefficientCoreGenerator

/-- The embedded core inclusion is injective. -/
theorem continuousThetaCAPEmbeddedCoreInclusion_injective :
    Function.Injective continuousThetaCAPEmbeddedCoreInclusion := by
  intro left right heq
  apply continuousThetaCAPCoreInclusion_injective
  exact continuousThetaCAPEmbeddedPositiveEquiv.injective heq

/-- The embedded Schwartz core is dense in the native positive image. -/
theorem denseRange_continuousThetaCAPEmbeddedCoreInclusion :
    DenseRange continuousThetaCAPEmbeddedCoreInclusion := by
  exact continuousThetaCAPEmbeddedPositiveEquiv.surjective.denseRange.comp
    denseRange_continuousThetaCAPCoreInclusion
    continuousThetaCAPEmbeddedPositiveEquiv.continuous

/-- Domain submodule of the embedded unbounded operator. -/
def continuousThetaCAPEmbeddedCoreDomain :
    Submodule ℂ ContinuousThetaCAPEmbeddedPositiveHilbert :=
  LinearMap.range continuousThetaCAPEmbeddedCoreInclusion.toLinearMap

/-- Identification of Schwartz profiles with the embedded operator domain. -/
def continuousThetaCAPEmbeddedCoreRangeEquiv :
    ContinuousThetaCAPSchwartzCore ≃ₗ[ℂ]
      continuousThetaCAPEmbeddedCoreDomain :=
  LinearEquiv.ofInjective
    continuousThetaCAPEmbeddedCoreInclusion.toLinearMap
    continuousThetaCAPEmbeddedCoreInclusion_injective

/-- The full differential-plus-CAP operator on the dense embedded Schwartz
domain. -/
def continuousThetaCAPEmbeddedCoreOperator :
    ContinuousThetaCAPEmbeddedPositiveHilbert →ₗ.[ℂ]
      ContinuousThetaCAPEmbeddedPositiveHilbert where
  domain := continuousThetaCAPEmbeddedCoreDomain
  toFun := continuousThetaCAPEmbeddedCoreGenerator.toLinearMap.comp
    continuousThetaCAPEmbeddedCoreRangeEquiv.symm.toLinearMap

/-- Action of the embedded partial operator on a named Schwartz profile. -/
theorem continuousThetaCAPEmbeddedCoreOperator_apply
    (state : ContinuousThetaCAPSchwartzCore) :
    continuousThetaCAPEmbeddedCoreOperator
        (continuousThetaCAPEmbeddedCoreRangeEquiv state) =
      continuousThetaCAPEmbeddedCoreGenerator state := by
  change continuousThetaCAPEmbeddedCoreGenerator
      (continuousThetaCAPEmbeddedCoreRangeEquiv.symm
        (continuousThetaCAPEmbeddedCoreRangeEquiv state)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The embedded partial operator has dense domain. -/
theorem dense_continuousThetaCAPEmbeddedCoreOperator_domain :
    Dense (continuousThetaCAPEmbeddedCoreOperator.domain :
      Set ContinuousThetaCAPEmbeddedPositiveHilbert) := by
  have hdomain :
      (continuousThetaCAPEmbeddedCoreOperator.domain :
          Set ContinuousThetaCAPEmbeddedPositiveHilbert) =
        Set.range continuousThetaCAPEmbeddedCoreInclusion := by
    ext state
    simp [continuousThetaCAPEmbeddedCoreOperator,
      continuousThetaCAPEmbeddedCoreDomain]
  rw [hdomain]
  exact denseRange_continuousThetaCAPEmbeddedCoreInclusion

/-- Symmetry transported from the generalized positive pencil to the native
closed positive image. -/
theorem continuousThetaCAPEmbeddedCoreGenerator_symmetric
    (left right : ContinuousThetaCAPSchwartzCore) :
    inner ℂ
        (continuousThetaCAPEmbeddedCoreGenerator left)
        (continuousThetaCAPEmbeddedCoreInclusion right) =
      inner ℂ
        (continuousThetaCAPEmbeddedCoreInclusion left)
        (continuousThetaCAPEmbeddedCoreGenerator right) := by
  change inner ℂ
      (continuousThetaCAPPositiveEmbedding
        (continuousThetaCAPCoefficientCoreGenerator left))
      (continuousThetaCAPPositiveEmbedding
        (continuousThetaCAPCoreInclusion right)) =
    inner ℂ
      (continuousThetaCAPPositiveEmbedding
        (continuousThetaCAPCoreInclusion left))
      (continuousThetaCAPPositiveEmbedding
        (continuousThetaCAPCoefficientCoreGenerator right))
  rw [continuousThetaCAPCoefficientCoreGenerator_embed,
    continuousThetaCAPCoefficientCoreGenerator_embed]
  exact continuousThetaCAPCoreGenerator_symmetric left right

/-- The densely defined embedded operator is formally symmetric. -/
theorem continuousThetaCAPEmbeddedCoreOperator_formalSymmetric :
    continuousThetaCAPEmbeddedCoreOperator.IsFormalAdjoint
      continuousThetaCAPEmbeddedCoreOperator := by
  intro left right
  let leftState := continuousThetaCAPEmbeddedCoreRangeEquiv.symm left
  let rightState := continuousThetaCAPEmbeddedCoreRangeEquiv.symm right
  have hleft :
      continuousThetaCAPEmbeddedCoreRangeEquiv leftState = left := by
    simpa only [leftState] using
      (LinearEquiv.apply_symm_apply
        continuousThetaCAPEmbeddedCoreRangeEquiv left)
  have hright :
      continuousThetaCAPEmbeddedCoreRangeEquiv rightState = right := by
    simpa only [rightState] using
      (LinearEquiv.apply_symm_apply
        continuousThetaCAPEmbeddedCoreRangeEquiv right)
  rw [← hleft, ← hright,
    continuousThetaCAPEmbeddedCoreOperator_apply,
    continuousThetaCAPEmbeddedCoreOperator_apply]
  change inner ℂ
      (continuousThetaCAPEmbeddedCoreGenerator leftState)
      (continuousThetaCAPEmbeddedCoreInclusion rightState) =
    inner ℂ
      (continuousThetaCAPEmbeddedCoreInclusion leftState)
      (continuousThetaCAPEmbeddedCoreGenerator rightState)
  exact continuousThetaCAPEmbeddedCoreGenerator_symmetric
    leftState rightState

/-- Every densely defined symmetric operator is closable; here the closed
extension is its Hilbert adjoint. -/
theorem continuousThetaCAPEmbeddedCoreOperator_isClosable :
    continuousThetaCAPEmbeddedCoreOperator.IsClosable := by
  rw [LinearPMap.isClosable_iff_exists_closed_extension]
  refine ⟨continuousThetaCAPEmbeddedCoreOperator.adjoint,
    LinearPMap.adjoint_isClosed
      dense_continuousThetaCAPEmbeddedCoreOperator_domain, ?_⟩
  exact LinearPMap.IsFormalAdjoint.le_adjoint
    dense_continuousThetaCAPEmbeddedCoreOperator_domain
    continuousThetaCAPEmbeddedCoreOperator_formalSymmetric

/-- The minimal closed continuous theta/CAP operator obtained by graph
closure of the symmetric core. -/
def continuousThetaCAPMinimalClosedOperator :
    ContinuousThetaCAPEmbeddedPositiveHilbert →ₗ.[ℂ]
      ContinuousThetaCAPEmbeddedPositiveHilbert :=
  continuousThetaCAPEmbeddedCoreOperator.closure

/-- The graph-closure realization is closed. -/
theorem continuousThetaCAPMinimalClosedOperator_isClosed :
    continuousThetaCAPMinimalClosedOperator.IsClosed :=
  continuousThetaCAPEmbeddedCoreOperator_isClosable.closure_isClosed

end

end NativeContinuousThetaCAPUnboundedPencil
end AnalyticEEP
end HatHull
end EEPRH
