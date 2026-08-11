import EEPRH.AnalyticEEP.NativeEulerAPPrimeLogGenerator
import EEPRH.AnalyticEEP.NativeContinuousThetaCAPEssentialSelfAdjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The infinite prime-log operator on its natural Hilbert domain

The finite arithmetic blocks are compressions of the parameter-independent
diagonal generator `diag(log p)`.  This file constructs its genuine infinite
Hilbert realization on `ℓ²(PrimeIndex, ℂ)`.

The operator is not defined on every square-summable prime state.  Its domain
is the range of the bounded diagonal regularizer

`D(p) = (1 + log p)⁻¹`.

If `x = D y`, the prime-log operator is `L x = y - x`; coordinatewise this is
exactly `(L x)(p) = log(p) x(p)`.  The range of `D` contains every finitely
supported prime packet and is dense.  Both imaginary shifts have dense range,
so the general criterion already proved for the continuous theta/CAP operator
gives an unconditional self-adjoint graph closure.

No spectral parameter, Xi zero, critical-line hypothesis, or admission
predicate enters this construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPInfinitePrimeLogOperator

open scoped ENNReal lp LinearPMap

open EEPRH.Hat.AnalyticEEP.NativeInfinitePrimeHatTransfer
open NativeEulerAPRelativeDeterminantSourceBlock
open NativeEulerAPPrimeLogGenerator
open NativeContinuousThetaCAPEssentialSelfAdjoint

noncomputable section

local instance primeIndexDecidableEq : DecidableEq PrimeIndex :=
  inferInstance

/-- The infinite arithmetic Hilbert space with one independent channel per
primitive prime. -/
abbrev InfinitePrimeLogHilbert := PrimeRelativeSourceHilbert

/-- Positive bounded regularizing coefficient `(1 + log p)⁻¹`. -/
def primeLogRegularizerCoefficient (prime : PrimeIndex) : ℝ :=
  (1 + primeLogRate prime)⁻¹

theorem primeLogRegularizerCoefficient_pos (prime : PrimeIndex) :
    0 < primeLogRegularizerCoefficient prime := by
  unfold primeLogRegularizerCoefficient
  apply inv_pos.mpr
  linarith [primeLogRate_pos prime]

theorem primeLogRegularizerCoefficient_le_one (prime : PrimeIndex) :
    primeLogRegularizerCoefficient prime ≤ 1 := by
  unfold primeLogRegularizerCoefficient
  rw [inv_le_one₀]
  all_goals linarith [primeLogRate_pos prime]

/-- One bounded regularizer fibre. -/
def primeLogRegularizerFibre (prime : PrimeIndex) : ℂ →L[ℂ] ℂ :=
  ContinuousLinearMap.lsmul ℂ ℂ
    (primeLogRegularizerCoefficient prime : ℂ)

theorem norm_primeLogRegularizerFibre_le_one (prime : PrimeIndex) :
    ‖primeLogRegularizerFibre prime‖ ≤ 1 := by
  rw [primeLogRegularizerFibre,
    ContinuousLinearMap.opNorm_lsmul_apply]
  rw [Complex.norm_real]
  simpa [abs_of_pos (primeLogRegularizerCoefficient_pos prime)] using
    primeLogRegularizerCoefficient_le_one prime

/-- Bounded diagonal regularizer on the full prime carrier. -/
def primeLogRegularizer :
    InfinitePrimeLogHilbert →L[ℂ] InfinitePrimeLogHilbert :=
  lp.mapCLM 2 primeLogRegularizerFibre zero_le_one
    norm_primeLogRegularizerFibre_le_one

@[simp] theorem primeLogRegularizer_apply
    (state : InfinitePrimeLogHilbert) (prime : PrimeIndex) :
    primeLogRegularizer state prime =
      (primeLogRegularizerCoefficient prime : ℂ) * state prime := by
  rfl

theorem primeLogRegularizerCoefficient_ne_zero (prime : PrimeIndex) :
    (primeLogRegularizerCoefficient prime : ℂ) ≠ 0 := by
  exact_mod_cast (primeLogRegularizerCoefficient_pos prime).ne'

/-- The regularizer loses no arithmetic coordinate. -/
theorem primeLogRegularizer_injective :
    Function.Injective primeLogRegularizer := by
  intro left right heq
  apply lp.ext
  funext prime
  have hcoord :
      primeLogRegularizer left prime =
        primeLogRegularizer right prime :=
    congrArg (fun state : InfinitePrimeLogHilbert => state prime) heq
  simp only [primeLogRegularizer_apply] at hcoord
  exact mul_left_cancel₀
    (primeLogRegularizerCoefficient_ne_zero prime) hcoord

/-- Natural logarithmically weighted domain. -/
def infinitePrimeLogDomain : Submodule ℂ InfinitePrimeLogHilbert :=
  LinearMap.range primeLogRegularizer.toLinearMap

/-- The regularizer identifies the ambient Hilbert carrier with the natural
domain. -/
def infinitePrimeLogRangeEquiv :
    InfinitePrimeLogHilbert ≃ₗ[ℂ] infinitePrimeLogDomain :=
  LinearEquiv.ofInjective primeLogRegularizer.toLinearMap
    primeLogRegularizer_injective

@[simp] theorem infinitePrimeLogRangeEquiv_apply_coe
    (state : InfinitePrimeLogHilbert) :
    ((infinitePrimeLogRangeEquiv state : infinitePrimeLogDomain) :
      InfinitePrimeLogHilbert) = primeLogRegularizer state := rfl

/-- The unbounded prime-log operator on the range of the bounded
regularizer.  If `x = D y`, then `L x = y - x`. -/
def infinitePrimeLogCoreOperator :
    InfinitePrimeLogHilbert →ₗ.[ℂ] InfinitePrimeLogHilbert where
  domain := infinitePrimeLogDomain
  toFun :=
    (LinearMap.id - primeLogRegularizer.toLinearMap).comp
      infinitePrimeLogRangeEquiv.symm.toLinearMap

@[simp] theorem infinitePrimeLogCoreOperator_apply_regularized
    (state : InfinitePrimeLogHilbert) :
    infinitePrimeLogCoreOperator (infinitePrimeLogRangeEquiv state) =
      state - primeLogRegularizer state := by
  change
    infinitePrimeLogRangeEquiv.symm
        (infinitePrimeLogRangeEquiv state) -
      primeLogRegularizer
        (infinitePrimeLogRangeEquiv.symm
          (infinitePrimeLogRangeEquiv state)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Coordinate action is exactly multiplication by `log p`. -/
theorem infinitePrimeLogCoreOperator_apply_regularized_coord
    (state : InfinitePrimeLogHilbert) (prime : PrimeIndex) :
    infinitePrimeLogCoreOperator (infinitePrimeLogRangeEquiv state) prime =
      (primeLogRate prime : ℂ) *
        ((infinitePrimeLogRangeEquiv state : infinitePrimeLogDomain) :
          InfinitePrimeLogHilbert) prime := by
  rw [infinitePrimeLogCoreOperator_apply_regularized]
  change
    state prime -
        (primeLogRegularizerCoefficient prime : ℂ) * state prime =
      (primeLogRate prime : ℂ) *
        ((primeLogRegularizerCoefficient prime : ℂ) * state prime)
  unfold primeLogRegularizerCoefficient
  have hdenom : (1 + primeLogRate prime : ℝ) ≠ 0 := by
    linarith [primeLogRate_pos prime]
  have hdenomC : (((1 + primeLogRate prime : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast hdenom
  have hdenomC' : (1 + (primeLogRate prime : ℂ)) ≠ 0 := by
    simpa using hdenomC
  push_cast
  field_simp [hdenomC']
  ring

/-- Every single-coordinate packet lies in the regularizer range. -/
theorem single_mem_infinitePrimeLogDomain
    (prime : PrimeIndex) (value : ℂ) :
    lp.single 2 prime value ∈ infinitePrimeLogDomain := by
  let preimage : InfinitePrimeLogHilbert :=
    lp.single 2 prime
      (((1 + primeLogRate prime : ℝ) : ℂ) * value)
  refine ⟨preimage, ?_⟩
  apply lp.ext
  funext other
  by_cases h : other = prime
  · subst other
    simp [preimage, primeLogRegularizerCoefficient]
    have hdenom : (1 + primeLogRate prime : ℝ) ≠ 0 := by
      linarith [primeLogRate_pos prime]
    have hdenomC : (((1 + primeLogRate prime : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast hdenom
    have hdenomC' : (1 + (primeLogRate prime : ℂ)) ≠ 0 := by
      simpa using hdenomC
    push_cast
    field_simp [hdenomC']
  · simp [preimage, h]

/-- The natural prime-log domain is dense because it contains every
single-coordinate packet and those packets sum to every `ℓ²` state. -/
theorem dense_infinitePrimeLogDomain :
    Dense (infinitePrimeLogDomain : Set InfinitePrimeLogHilbert) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  change
    (infinitePrimeLogDomain.topologicalClosure :
      Set InfinitePrimeLogHilbert) =
      ((⊤ : Submodule ℂ InfinitePrimeLogHilbert) : Set _)
  ext state
  simp only [SetLike.mem_coe, Submodule.mem_top, iff_true]
  rw [← (lp.hasSum_single (p := (2 : ℝ≥0∞))
    (by norm_num) state).tsum_eq]
  apply tsum_mem (Submodule.isClosed_topologicalClosure _)
  intro prime
  exact Submodule.le_topologicalClosure _
    (single_mem_infinitePrimeLogDomain prime (state prime))

/-- A named finite prime packet in the natural operator domain. -/
def infinitePrimeLogSingleDomainState
    (prime : PrimeIndex) (value : ℂ) : infinitePrimeLogDomain :=
  ⟨lp.single 2 prime value,
    single_mem_infinitePrimeLogDomain prime value⟩

/-- The same finite packet, typed directly in the partial operator's domain.
This eliminates elaboration ambiguity for downstream operator compositions. -/
def infinitePrimeLogCoreSingleDomainState
    (prime : PrimeIndex) (value : ℂ) :
    infinitePrimeLogCoreOperator.domain :=
  ⟨lp.single 2 prime value,
    single_mem_infinitePrimeLogDomain prime value⟩

/-- The unbounded generator acts diagonally on every finite prime packet. -/
theorem infinitePrimeLogCoreOperator_apply_single
    (prime : PrimeIndex) (value : ℂ) :
    infinitePrimeLogCoreOperator
        (infinitePrimeLogSingleDomainState prime value) =
      lp.single 2 prime ((primeLogRate prime : ℂ) * value) := by
  let preimage : InfinitePrimeLogHilbert :=
    lp.single 2 prime
      (((1 + primeLogRate prime : ℝ) : ℂ) * value)
  have hrepr : infinitePrimeLogRangeEquiv preimage =
      infinitePrimeLogSingleDomainState prime value := by
    apply Subtype.ext
    apply lp.ext
    funext other
    by_cases h : other = prime
    · subst other
      simp [preimage, infinitePrimeLogSingleDomainState,
        primeLogRegularizerCoefficient]
      have hdenom : (1 + primeLogRate prime : ℝ) ≠ 0 := by
        linarith [primeLogRate_pos prime]
      have hdenomC : (((1 + primeLogRate prime : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast hdenom
      have hdenomC' : (1 + (primeLogRate prime : ℂ)) ≠ 0 := by
        simpa using hdenomC
      push_cast
      field_simp [hdenomC']
    · simp [preimage, infinitePrimeLogSingleDomainState, h]
  rw [← hrepr, infinitePrimeLogCoreOperator_apply_regularized]
  apply lp.ext
  funext other
  by_cases h : other = prime
  · subst other
    simp [preimage, primeLogRegularizerCoefficient]
    have hdenom : (1 + primeLogRate prime : ℝ) ≠ 0 := by
      linarith [primeLogRate_pos prime]
    have hdenomC : (((1 + primeLogRate prime : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast hdenom
    have hdenomC' : (1 + (primeLogRate prime : ℂ)) ≠ 0 := by
      simpa using hdenomC
    push_cast
    field_simp [hdenomC']
    ring
  · simp [preimage, h]

/-- Exact-domain version of diagonal action on a finite prime packet. -/
theorem infinitePrimeLogCoreOperator_apply_core_single
    (prime : PrimeIndex) (value : ℂ) :
    infinitePrimeLogCoreOperator
        (infinitePrimeLogCoreSingleDomainState prime value) =
      lp.single 2 prime ((primeLogRate prime : ℂ) * value) := by
  exact infinitePrimeLogCoreOperator_apply_single prime value

@[simp] theorem infinitePrimeLogCoreOperator_apply_core_single_coord
    (prime index : PrimeIndex) (value : ℂ) :
    infinitePrimeLogCoreOperator
        (infinitePrimeLogCoreSingleDomainState prime value) index =
      if index = prime then (primeLogRate prime : ℂ) * value else 0 := by
  rw [infinitePrimeLogCoreOperator_apply_core_single]
  by_cases h : index = prime
  · subst index
    simp
  · simp [h]

/-! ## Symmetry and self-adjoint closure -/

/-- The bounded regularizer is symmetric because every diagonal coefficient
is real. -/
theorem primeLogRegularizer_isSymmetric :
    primeLogRegularizer.toLinearMap.IsSymmetric := by
  intro left right
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro prime
  change inner ℂ
      ((primeLogRegularizerCoefficient prime : ℂ) • left prime)
      (right prime) =
    inner ℂ (left prime)
      ((primeLogRegularizerCoefficient prime : ℂ) • right prime)
  rw [inner_smul_left, inner_smul_right]
  simp

/-- The prime-log partial operator is formally symmetric on its natural
dense domain. -/
theorem infinitePrimeLogCoreOperator_formalSymmetric :
    infinitePrimeLogCoreOperator.IsFormalAdjoint
      infinitePrimeLogCoreOperator := by
  intro left right
  let leftState := infinitePrimeLogRangeEquiv.symm left
  let rightState := infinitePrimeLogRangeEquiv.symm right
  have hleft : infinitePrimeLogRangeEquiv leftState = left := by
    simpa only [leftState] using
      LinearEquiv.apply_symm_apply infinitePrimeLogRangeEquiv left
  have hright : infinitePrimeLogRangeEquiv rightState = right := by
    simpa only [rightState] using
      LinearEquiv.apply_symm_apply infinitePrimeLogRangeEquiv right
  rw [← hleft, ← hright,
    infinitePrimeLogCoreOperator_apply_regularized,
    infinitePrimeLogCoreOperator_apply_regularized]
  change inner ℂ
      (leftState - primeLogRegularizer leftState)
      (primeLogRegularizer rightState) =
    inner ℂ (primeLogRegularizer leftState)
      (rightState - primeLogRegularizer rightState)
  rw [inner_sub_left, inner_sub_right]
  congr 1
  exact (primeLogRegularizer_isSymmetric leftState rightState).symm

/-- Imaginary shift bundled as a linear map on the natural domain. -/
def infinitePrimeLogDomainImaginaryShift (epsilon : ℝ) :
    infinitePrimeLogCoreOperator.domain →ₗ[ℂ]
      InfinitePrimeLogHilbert :=
  infinitePrimeLogCoreOperator.toFun -
    (((epsilon : ℂ) * Complex.I) •
      infinitePrimeLogCoreOperator.domain.subtype)

@[simp] theorem infinitePrimeLogDomainImaginaryShift_apply
    (epsilon : ℝ) (state : infinitePrimeLogCoreOperator.domain) :
    infinitePrimeLogDomainImaginaryShift epsilon state =
      infinitePrimeLogCoreOperator state -
        ((epsilon : ℂ) * Complex.I) •
          (state : InfinitePrimeLogHilbert) := rfl

/-- The scalar denominator of either imaginary shift is nonzero. -/
theorem primeLogRate_sub_imaginary_ne_zero
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1)
    (prime : PrimeIndex) :
    (primeLogRate prime : ℂ) -
        ((epsilon : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  have him := congrArg Complex.im hzero
  simp at him
  have hepsilon_ne : epsilon ≠ 0 := by
    intro hepsilon_zero
    rw [hepsilon_zero] at hepsilon
    norm_num at hepsilon
  exact hepsilon_ne (by exact_mod_cast him)

/-- A single-coordinate preimage for either imaginary shift. -/
def infinitePrimeLogShiftSinglePreimage
    (epsilon : ℝ) (prime : PrimeIndex) (value : ℂ) :
    infinitePrimeLogCoreOperator.domain :=
  ⟨lp.single 2 prime
      (((primeLogRate prime : ℂ) -
        ((epsilon : ℂ) * Complex.I))⁻¹ * value),
    single_mem_infinitePrimeLogDomain prime
      (((primeLogRate prime : ℂ) -
        ((epsilon : ℂ) * Complex.I))⁻¹ * value)⟩

/-- Every single-coordinate packet lies in either imaginary-shift range. -/
theorem single_mem_range_infinitePrimeLogDomainImaginaryShift
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1)
    (prime : PrimeIndex) (value : ℂ) :
    lp.single 2 prime value ∈
      LinearMap.range (infinitePrimeLogDomainImaginaryShift epsilon) := by
  refine ⟨infinitePrimeLogShiftSinglePreimage
    epsilon prime value, ?_⟩
  rw [infinitePrimeLogDomainImaginaryShift_apply]
  have hopen :
      infinitePrimeLogCoreOperator
          (infinitePrimeLogShiftSinglePreimage epsilon prime value) =
        lp.single 2 prime
          ((primeLogRate prime : ℂ) *
            (((primeLogRate prime : ℂ) -
              ((epsilon : ℂ) * Complex.I))⁻¹ * value)) := by
    exact infinitePrimeLogCoreOperator_apply_single prime _
  rw [hopen]
  apply lp.ext
  funext other
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply]
  by_cases h : other = prime
  · subst other
    have hdenom := primeLogRate_sub_imaginary_ne_zero
      epsilon hepsilon prime
    simp [infinitePrimeLogShiftSinglePreimage]
    field_simp [hdenom]
  · simp [infinitePrimeLogShiftSinglePreimage, h]

/-- Both imaginary shifts have dense range, proved from the primitive prime
packets rather than assumed spectrally. -/
theorem denseRange_infinitePrimeLogDomainImaginaryShift
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1) :
    DenseRange (infinitePrimeLogDomainImaginaryShift epsilon) := by
  let shiftRange : Submodule ℂ InfinitePrimeLogHilbert :=
    LinearMap.range (infinitePrimeLogDomainImaginaryShift epsilon)
  change Dense (shiftRange : Set InfinitePrimeLogHilbert)
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  change
    (shiftRange.topologicalClosure :
        Set InfinitePrimeLogHilbert) =
      ((⊤ : Submodule ℂ InfinitePrimeLogHilbert) : Set _)
  ext state
  simp only [SetLike.mem_coe, Submodule.mem_top, iff_true]
  rw [← (lp.hasSum_single (p := (2 : ℝ≥0∞))
    (by norm_num) state).tsum_eq]
  apply tsum_mem (Submodule.isClosed_topologicalClosure _)
  intro prime
  exact Submodule.le_topologicalClosure _
    (single_mem_range_infinitePrimeLogDomainImaginaryShift
      epsilon hepsilon prime (state prime))

/-- Dense imaginary-shift range in the raw `LinearPMap` formulation used by
the self-adjointness criterion. -/
theorem denseRange_infinitePrimeLog_domainImaginaryShift
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1) :
    DenseRange
      (domainImaginaryShift infinitePrimeLogCoreOperator epsilon) := by
  change DenseRange (infinitePrimeLogDomainImaginaryShift epsilon)
  exact denseRange_infinitePrimeLogDomainImaginaryShift epsilon hepsilon

/-- The dense symmetric prime-log core is closable. -/
theorem infinitePrimeLogCoreOperator_isClosable :
    infinitePrimeLogCoreOperator.IsClosable := by
  rw [LinearPMap.isClosable_iff_exists_closed_extension]
  refine ⟨infinitePrimeLogCoreOperator.adjoint,
    LinearPMap.adjoint_isClosed dense_infinitePrimeLogDomain, ?_⟩
  exact LinearPMap.IsFormalAdjoint.le_adjoint
    dense_infinitePrimeLogDomain
    infinitePrimeLogCoreOperator_formalSymmetric

/-- The minimal closed infinite prime-log generator. -/
def infinitePrimeLogClosedOperator :
    InfinitePrimeLogHilbert →ₗ.[ℂ] InfinitePrimeLogHilbert :=
  infinitePrimeLogCoreOperator.closure

/-- The graph closure is closed. -/
theorem infinitePrimeLogClosedOperator_isClosed :
    infinitePrimeLogClosedOperator.IsClosed :=
  infinitePrimeLogCoreOperator_isClosable.closure_isClosed

/-- The infinite prime-log generator is self-adjoint, unconditionally. -/
theorem infinitePrimeLogClosedOperator_isSelfAdjoint :
    IsSelfAdjoint infinitePrimeLogClosedOperator := by
  exact closure_isSelfAdjoint_of_dense_imaginary_shifts
    infinitePrimeLogCoreOperator
    infinitePrimeLogCoreOperator_isClosable
    dense_infinitePrimeLogDomain
    infinitePrimeLogCoreOperator_formalSymmetric
    (denseRange_infinitePrimeLog_domainImaginaryShift 1 (by norm_num))
    (denseRange_infinitePrimeLog_domainImaginaryShift (-1) (by norm_num))

end

end NativeEulerAPInfinitePrimeLogOperator
end AnalyticEEP
end HatHull
end EEPRH
