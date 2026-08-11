import EEPRH.AnalyticEEP.NativeCompletedXiEEP
import EEPRH.AnalyticEEP.NativeSpectralHatCoupling

/-!
# The intrinsic completed Xi action on the native Hat scale carrier

`NativeCompletedXiEEP` constructs the pole-free native scalar
`nativeXiEEP σ τ` for every real spectral parameter.  This file lets that
scalar act on the genuine infinite-dimensional two-channel Hat scale Hilbert
carrier constructed in `NativeSpectralHatCoupling`.

The resulting bounded operator is global in the native parameter plane.  We
prove:

* exact critical reflection;
* exact commutation with the native Hat hierarchy shift;
* an explicit bounded inverse whenever the native Xi scalar is nonzero; and
* equivalence between a native Xi zero, operator noninjectivity, and the
  existence of a nonzero Hat-scale kernel vector.

This gives a distinguished global native Euler/Xi spectral object.  It does
not locate any zero: no zero-mode passivity theorem or critical-line theorem
is asserted here.  Since the coefficient is constant across Hat scales, scale
commutation alone cannot supply such a theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeXiHatOperator

open scoped Classical Topology RealInnerProductSpace
open NativeCompletedXiEEP
open NativeSpectralHatCoupling
open NativeSpectralEulerHalfPlane
open NativeSpectralParameterPlane
open NativeSplitMellinContinuation

noncomputable section

/-! ## The global native Xi operator -/

/--
Multiplication by the intrinsic completed EEP Xi value on the infinite
two-channel Hat scale Hilbert carrier.
-/
def nativeXiHatOperator
    (σ τ : ℝ) :
    SpectralHatHilbert →L[ℝ] SpectralHatHilbert :=
  spectralHatMultiplicationOperator (nativeXiEEP σ τ)

@[simp]
theorem nativeXiHatOperator_apply
    (σ τ : ℝ)
    (state : SpectralHatHilbert) :
    nativeXiHatOperator σ τ state =
      spectralHatAction (nativeXiEEP σ τ) state :=
  rfl

/-- Exact critical reflection survives at operator level. -/
theorem nativeXiHatOperator_reflection
    (σ τ : ℝ) :
    nativeXiHatOperator (reflectedSigma σ) (-τ) =
      nativeXiHatOperator σ τ := by
  unfold nativeXiHatOperator
  rw [nativeXiEEP_reflection]

/-- The global native Xi action commutes exactly with Hat scale translation. -/
theorem nativeXiHatOperator_commutes_scale
    (σ τ : ℝ) :
    coupledHatScaleShiftOperator.comp
        (nativeXiHatOperator σ τ) =
      (nativeXiHatOperator σ τ).comp
        coupledHatScaleShiftOperator := by
  exact
    spectralHatMultiplication_comp_scale
      (nativeXiEEP σ τ)

/-! ## Explicit inverse away from native Xi zeros -/

/-- Multiplication by the native field inverse of the Xi value. -/
def nativeXiHatInverseOperator
    (σ τ : ℝ) :
    SpectralHatHilbert →L[ℝ] SpectralHatHilbert :=
  spectralHatMultiplicationOperator
    (nativeXiEEP σ τ)⁻¹

/-- Exact right inverse whenever the intrinsic native Xi scalar is nonzero. -/
theorem nativeXiHatOperator_comp_inverse
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ ≠ 0) :
    (nativeXiHatOperator σ τ).comp
        (nativeXiHatInverseOperator σ τ) =
      ContinuousLinearMap.id ℝ SpectralHatHilbert := by
  apply ContinuousLinearMap.ext
  intro state
  simp only [ContinuousLinearMap.comp_apply,
    nativeXiHatOperator,
    nativeXiHatInverseOperator]
  rw [spectralHatMultiplicationOperator_mul,
    mul_inv_cancel₀ hXi]
  exact DFunLike.congr_fun
    spectralHatMultiplicationOperator_one state

/-- Exact left inverse whenever the intrinsic native Xi scalar is nonzero. -/
theorem nativeXiHatInverseOperator_comp
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ ≠ 0) :
    (nativeXiHatInverseOperator σ τ).comp
        (nativeXiHatOperator σ τ) =
      ContinuousLinearMap.id ℝ SpectralHatHilbert := by
  apply ContinuousLinearMap.ext
  intro state
  simp only [ContinuousLinearMap.comp_apply,
    nativeXiHatOperator,
    nativeXiHatInverseOperator]
  rw [spectralHatMultiplicationOperator_mul,
    inv_mul_cancel₀ hXi]
  exact DFunLike.congr_fun
    spectralHatMultiplicationOperator_one state

/-- The global native Xi operator is injective away from a native Xi zero. -/
theorem nativeXiHatOperator_injective
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ ≠ 0) :
    Function.Injective (nativeXiHatOperator σ τ) := by
  intro left right heq
  have hcomp :=
    nativeXiHatInverseOperator_comp hXi
  calc
    left =
        nativeXiHatInverseOperator σ τ
          (nativeXiHatOperator σ τ left) := by
      have := DFunLike.congr_fun hcomp left
      simpa only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] using this.symm
    _ =
        nativeXiHatInverseOperator σ τ
          (nativeXiHatOperator σ τ right) := by
      exact congrArg (nativeXiHatInverseOperator σ τ) heq
    _ = right := by
      have := DFunLike.congr_fun hcomp right
      simpa only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] using this

/-- The global native Xi operator is surjective away from a native Xi zero. -/
theorem nativeXiHatOperator_surjective
    {σ τ : ℝ}
    (hXi : nativeXiEEP σ τ ≠ 0) :
    Function.Surjective (nativeXiHatOperator σ τ) := by
  intro state
  refine ⟨nativeXiHatInverseOperator σ τ state, ?_⟩
  have h :=
    congrArg
      (fun operator :
          SpectralHatHilbert →L[ℝ] SpectralHatHilbert =>
        operator state)
      (nativeXiHatOperator_comp_inverse hXi)
  simpa using h

/-! ## Exact zero and kernel dictionary -/

/--
A fixed nonzero Hat scale state, placed in the real phase channel, used to
test whether a multiplication operator has zero scalar coefficient.
-/
def xiOperatorTestState : SpectralHatHilbert :=
  spectralHatMk
    (lp.single 2
      TwoSidedHierarchy.stationaryH
      ⟨Hat.mk 1 0⟩)
    0

/-- The test state is nonzero. -/
theorem xiOperatorTestState_ne_zero :
    xiOperatorTestState ≠ 0 := by
  intro hzero
  have hreal := congrArg spectralHatRe hzero
  have hcoordinate :=
    congrArg
      (fun state : TwoSidedScaleHilbert =>
        state TwoSidedHierarchy.stationaryH)
      hreal
  have hcoeff :=
    congrArg
      (fun coefficient : Hat.RealEnergySector =>
        coefficient.coeff.re)
      hcoordinate
  simpa [xiOperatorTestState] using hcoeff

/-- Multiplication by zero is the zero operator on the Hat scale carrier. -/
theorem spectralHatMultiplicationOperator_zero :
    spectralHatMultiplicationOperator (0 : PhaseScalar) =
      0 := by
  apply ContinuousLinearMap.ext
  intro state
  apply spectralHat_ext <;>
    simp [spectralHatMultiplicationOperator,
      spectralHatMultiplicationLinear,
      spectralHatAction]

/--
The native phase coefficient is recoverable from equality of its multiplication
operator with zero.  This is an algebraic faithfulness theorem, not a
cryptographic opacity claim.
-/
theorem nativePhase_eq_zero_of_multiplicationOperator_eq_zero
    {value : PhaseScalar}
    (hoperator :
      spectralHatMultiplicationOperator value = 0) :
    value = 0 := by
  have happly :=
    congrArg
      (fun operator :
          SpectralHatHilbert →L[ℝ] SpectralHatHilbert =>
        operator xiOperatorTestState)
      hoperator
  have hreal := congrArg spectralHatRe happly
  have himag := congrArg spectralHatIm happly
  have htestReal :
      spectralHatRe xiOperatorTestState ≠ 0 := by
    intro hzero
    apply xiOperatorTestState_ne_zero
    apply spectralHat_ext
    · exact hzero
    · simp [xiOperatorTestState]
  have hre : phaseRe value = 0 := by
    change
      phaseRe value • spectralHatRe xiOperatorTestState -
          phaseIm value • spectralHatIm xiOperatorTestState =
        0 at hreal
    have htestImag :
        spectralHatIm xiOperatorTestState = 0 := by
      simp [xiOperatorTestState]
    rw [htestImag, smul_zero, sub_zero] at hreal
    exact
      (smul_eq_zero.mp hreal).resolve_right
        htestReal
  have him : phaseIm value = 0 := by
    change
      phaseIm value • spectralHatRe xiOperatorTestState +
          phaseRe value • spectralHatIm xiOperatorTestState =
        0 at himag
    have htestImag :
        spectralHatIm xiOperatorTestState = 0 := by
      simp [xiOperatorTestState]
    rw [htestImag, smul_zero, add_zero] at himag
    exact
      (smul_eq_zero.mp himag).resolve_right
        htestReal
  rw [eq_phaseMk_coordinates value, hre, him]
  exact phaseMk_zero

/-- The global operator is zero exactly at a native Xi zero. -/
theorem nativeXiHatOperator_eq_zero_iff
    (σ τ : ℝ) :
    nativeXiHatOperator σ τ = 0 ↔
      nativeXiEEP σ τ = 0 := by
  constructor
  · intro hoperator
    exact
      nativePhase_eq_zero_of_multiplicationOperator_eq_zero
        hoperator
  · intro hXi
    unfold nativeXiHatOperator
    rw [hXi]
    exact spectralHatMultiplicationOperator_zero

/-- Injectivity of the global operator is exactly native Xi nonvanishing. -/
theorem nativeXiHatOperator_injective_iff
    (σ τ : ℝ) :
    Function.Injective (nativeXiHatOperator σ τ) ↔
      nativeXiEEP σ τ ≠ 0 := by
  constructor
  · intro hinjective hXi
    have hoperator :
        nativeXiHatOperator σ τ = 0 :=
      (nativeXiHatOperator_eq_zero_iff σ τ).2 hXi
    have heq :
        xiOperatorTestState = 0 := by
      apply hinjective
      rw [hoperator]
      rfl
    exact xiOperatorTestState_ne_zero heq
  · exact nativeXiHatOperator_injective

/-- Bijectivity of the global operator is exactly native Xi nonvanishing. -/
theorem nativeXiHatOperator_bijective_iff
    (σ τ : ℝ) :
    Function.Bijective (nativeXiHatOperator σ τ) ↔
      nativeXiEEP σ τ ≠ 0 := by
  constructor
  · intro hbijective
    exact
      (nativeXiHatOperator_injective_iff σ τ).1
        hbijective.1
  · intro hXi
    exact
      ⟨nativeXiHatOperator_injective hXi,
        nativeXiHatOperator_surjective hXi⟩

/-- Operator noninvertibility is exactly a zero of the intrinsic native Xi. -/
theorem nativeXiHatOperator_not_bijective_iff
    (σ τ : ℝ) :
    ¬ Function.Bijective (nativeXiHatOperator σ τ) ↔
      nativeXiEEP σ τ = 0 := by
  constructor
  · intro hnot
    by_contra hXi
    exact hnot
      ((nativeXiHatOperator_bijective_iff σ τ).2 hXi)
  · intro hXi hbijective
    exact
      ((nativeXiHatOperator_bijective_iff σ τ).1
        hbijective) hXi

/--
A nonzero Hat-scale zero mode exists exactly when the intrinsic native Xi
scalar vanishes.
-/
theorem exists_nonzero_kernel_iff_nativeXiEEP_eq_zero
    (σ τ : ℝ) :
    (∃ state : SpectralHatHilbert,
        state ≠ 0 ∧
          nativeXiHatOperator σ τ state = 0) ↔
      nativeXiEEP σ τ = 0 := by
  constructor
  · rintro ⟨state, hstate, hkernel⟩
    by_contra hXi
    exact hstate
      (nativeXiHatOperator_injective hXi
        (hkernel.trans
          (map_zero (nativeXiHatOperator σ τ)).symm))
  · intro hXi
    refine ⟨xiOperatorTestState,
      xiOperatorTestState_ne_zero, ?_⟩
    rw [(nativeXiHatOperator_eq_zero_iff σ τ).2 hXi]
    rfl

/--
The completed intrinsic object is now a genuine global operator family.
Its zero modes are exactly native Xi zeros, reflection is exact, and Hat
scale commutation is exact.  Locating those zeros still requires a separate
zero-mode passivity theorem.
-/
theorem nativeXiHatOperatorBoundary
    (σ τ : ℝ) :
    nativeXiHatOperator (reflectedSigma σ) (-τ) =
        nativeXiHatOperator σ τ ∧
      coupledHatScaleShiftOperator.comp
          (nativeXiHatOperator σ τ) =
        (nativeXiHatOperator σ τ).comp
          coupledHatScaleShiftOperator ∧
      ((∃ state : SpectralHatHilbert,
          state ≠ 0 ∧
            nativeXiHatOperator σ τ state = 0) ↔
        nativeXiEEP σ τ = 0) ∧
      (¬ Function.Bijective (nativeXiHatOperator σ τ) ↔
        nativeXiEEP σ τ = 0) :=
  ⟨nativeXiHatOperator_reflection σ τ,
    nativeXiHatOperator_commutes_scale σ τ,
    exists_nonzero_kernel_iff_nativeXiEEP_eq_zero σ τ,
    nativeXiHatOperator_not_bijective_iff σ τ⟩

end

end NativeXiHatOperator
end AnalyticEEP
end HatHull
end EEPRH
