import EEPRH.AnalyticEEP.NativeContinuousThetaCAPResolventCore
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Essential self-adjointness of the continuous theta/CAP operator

The native logarithmic-scale operator is the symmetric unbounded core

`-i d/dt + S_CAP`

on two-channel Schwartz profiles in the positive embedded CAP Hilbert space.
The companion file `NativeContinuousThetaCAPResolventCore` constructs exact
Fourier-side inverses for both imaginary shifts and proves that their ranges
are dense.  This file supplies the general deficiency-index argument and
applies those resolvents to the native operator.

The result is unconditional essential self-adjointness of the native core:
its graph closure is self-adjoint, equals the maximal Hilbert realization,
and the native Schwartz domain is a graph core for that maximal operator.

No Xi zero, critical-line statement, Euler admission hypothesis, or
Riemann-hypothesis premise is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaCAPEssentialSelfAdjoint

open scoped LinearPMap

open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCAPUnboundedPencil
open NativeContinuousThetaCAPSelfAdjointBoundary
open NativeContinuousThetaCAPResolventCore

noncomputable section

/-! ## General dense-imaginary-range criterion -/

section General

variable {H : Type*}
  [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The square norm of an imaginary shift of a symmetric operator is the
sum of the operator and state square norms. -/
lemma norm_imaginaryShift_sq
    (operator : H →ₗ.[ℂ] H)
    (hsymmetric : operator.IsFormalAdjoint operator)
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1)
    (state : operator.domain) :
    ‖operator state - ((epsilon : ℂ) * Complex.I) • (state : H)‖ ^ 2 =
      ‖operator state‖ ^ 2 + ‖(state : H)‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right]
  rw [hsymmetric state state]
  simp
  ring_nf
  rw [hepsilon]
  simp

/-- Imaginary shift expressed continuously on the closed graph carrier. -/
def graphImaginaryShift
    (operator : H →ₗ.[ℂ] H)
    (epsilon : ℝ) :
    operator.graph →L[ℂ] H :=
  ((ContinuousLinearMap.snd ℂ H H).comp operator.graph.subtypeL) -
    ((epsilon : ℂ) * Complex.I) •
      ((ContinuousLinearMap.fst ℂ H H).comp operator.graph.subtypeL)

@[simp] lemma graphImaginaryShift_apply
    (operator : H →ₗ.[ℂ] H)
    (epsilon : ℝ) (state : operator.graph) :
    graphImaginaryShift operator epsilon state =
      state.1.2 - ((epsilon : ℂ) * Complex.I) • state.1.1 := rfl

/-- The shifted graph map is bounded below by one.  This is the estimate
that makes its range closed once the operator graph is complete. -/
lemma graphImaginaryShift_antilipschitz
    (operator : H →ₗ.[ℂ] H)
    (hsymmetric : operator.IsFormalAdjoint operator)
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1) :
    AntilipschitzWith 1 (graphImaginaryShift operator epsilon) := by
  rw [antilipschitzWith_iff_le_mul_dist]
  intro left right
  simp only [NNReal.coe_one, one_mul]
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  let edge : operator.graph := left - right
  change ‖(edge : H × H)‖ ≤
    ‖graphImaginaryShift operator epsilon edge‖
  rw [Prod.norm_def]
  apply max_le
  · rcases (LinearPMap.mem_graph_iff operator).mp edge.property with
      ⟨state, hstate, hoperator⟩
    rw [← hstate]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [graphImaginaryShift_apply, ← hstate, ← hoperator,
      norm_imaginaryShift_sq operator hsymmetric epsilon hepsilon state]
    nlinarith [sq_nonneg ‖operator state‖]
  · rcases (LinearPMap.mem_graph_iff operator).mp edge.property with
      ⟨state, hstate, hoperator⟩
    rw [← hoperator]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [graphImaginaryShift_apply, ← hstate, ← hoperator,
      norm_imaginaryShift_sq operator hsymmetric epsilon hepsilon state]
    nlinarith [sq_nonneg ‖(state : H)‖]

/-- Imaginary shift on the operator domain. -/
def domainImaginaryShift
    (operator : H →ₗ.[ℂ] H)
    (epsilon : ℝ) : operator.domain → H :=
  fun state => operator state -
    ((epsilon : ℂ) * Complex.I) • (state : H)

lemma graphImaginaryShift_range_eq_domainImaginaryShift
    (operator : H →ₗ.[ℂ] H)
    (epsilon : ℝ) :
    Set.range (graphImaginaryShift operator epsilon) =
      Set.range (domainImaginaryShift operator epsilon) := by
  ext value
  constructor
  · rintro ⟨edge, rfl⟩
    rcases (LinearPMap.mem_graph_iff operator).mp edge.property with
      ⟨state, hstate, hoperator⟩
    refine ⟨state, ?_⟩
    simp [graphImaginaryShift_apply, domainImaginaryShift,
      ← hstate, ← hoperator]
  · rintro ⟨state, rfl⟩
    let edge : operator.graph :=
      ⟨((state : H), operator state),
        (LinearPMap.mem_graph_iff operator).2
          ⟨state, rfl, rfl⟩⟩
    exact ⟨edge, rfl⟩

/-- For a closed symmetric operator, each imaginary-shift range is closed. -/
lemma isClosed_range_domainImaginaryShift_of_isClosed
    (operator : H →ₗ.[ℂ] H)
    (hclosed : operator.IsClosed)
    (hsymmetric : operator.IsFormalAdjoint operator)
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1) :
    IsClosed (Set.range (domainImaginaryShift operator epsilon)) := by
  letI : CompleteSpace operator.graph := hclosed.completeSpace_coe
  rw [← graphImaginaryShift_range_eq_domainImaginaryShift]
  exact (graphImaginaryShift_antilipschitz operator hsymmetric
    epsilon hepsilon).isClosed_range
      (graphImaginaryShift operator epsilon).uniformContinuous

/-- A dense imaginary-shift range of a closed symmetric operator is all of
the ambient Hilbert space. -/
lemma surjective_domainImaginaryShift_of_isClosed_of_denseRange
    (operator : H →ₗ.[ℂ] H)
    (hclosed : operator.IsClosed)
    (hsymmetric : operator.IsFormalAdjoint operator)
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1)
    (hdense : DenseRange (domainImaginaryShift operator epsilon)) :
    Function.Surjective (domainImaginaryShift operator epsilon) := by
  have hclosedRange := isClosed_range_domainImaginaryShift_of_isClosed
    operator hclosed hsymmetric epsilon hepsilon
  have huniv : Set.range (domainImaginaryShift operator epsilon) =
      Set.univ := by
    calc
      Set.range (domainImaginaryShift operator epsilon) =
          closure (Set.range (domainImaginaryShift operator epsilon)) :=
        hclosedRange.closure_eq.symm
      _ = Set.univ := hdense.closure_eq
  intro value
  have hvalue : value ∈
      Set.range (domainImaginaryShift operator epsilon) := by
    rw [huniv]
    trivial
  exact hvalue

/-- Dense shift range passes from an operator to any graph extension. -/
lemma denseRange_domainImaginaryShift_mono
    (left right : H →ₗ.[ℂ] H)
    (hle : left ≤ right)
    (epsilon : ℝ)
    (hdense : DenseRange (domainImaginaryShift left epsilon)) :
    DenseRange (domainImaginaryShift right epsilon) := by
  apply hdense.mono
  rintro value ⟨state, rfl⟩
  let rightState : right.domain := ⟨(state : H), hle.1 state.property⟩
  refine ⟨rightState, ?_⟩
  simp only [domainImaginaryShift]
  have hvalue : right rightState = left state :=
    (hle.2 (x := state) (y := rightState) rfl).symm
  rw [hvalue]

/-- Symmetry passes from a closable operator to its graph closure. -/
lemma closure_formalSymmetric
    (operator : H →ₗ.[ℂ] H)
    (hclosable : operator.IsClosable)
    (hdense : Dense (operator.domain : Set H))
    (hsymmetric : operator.IsFormalAdjoint operator) :
    operator.closure.IsFormalAdjoint operator.closure := by
  have hdenseClosure : Dense (operator.closure.domain : Set H) :=
    hdense.mono operator.le_closure.1
  have hle : operator.closure ≤ operator.closure.adjoint := by
    rw [adjoint_closure_eq_adjoint operator hclosable hdense]
    exact closure_le_adjoint_of_formalSymmetric
      operator hclosable hdense hsymmetric
  intro left right
  let leftAdjoint : operator.closure.adjoint.domain :=
    ⟨(left : H), hle.1 left.property⟩
  have hleft : operator.closure.adjoint leftAdjoint =
      operator.closure left :=
    (hle.2 (x := left) (y := leftAdjoint) rfl).symm
  calc
    inner ℂ (operator.closure left) (right : H) =
        inner ℂ (operator.closure.adjoint leftAdjoint) (right : H) := by
          rw [hleft]
    _ = inner ℂ (left : H) (operator.closure right) :=
      LinearPMap.adjoint_isFormalAdjoint hdenseClosure leftAdjoint right

/-- A dense range for one imaginary shift rules out the opposite deficiency
eigenspace of the Hilbert adjoint. -/
lemma adjoint_oppositeImaginaryShift_eigen_eq_zero
    (operator : H →ₗ.[ℂ] H)
    (hdense : Dense (operator.domain : Set H))
    (epsilon : ℝ)
    (hdenseShift : DenseRange
      (domainImaginaryShift operator epsilon))
    (state : operator.adjoint.domain)
    (heigen : operator.adjoint state =
      -((epsilon : ℂ) * Complex.I) • (state : H)) :
    (state : H) = 0 := by
  apply hdenseShift.eq_zero_of_inner_right ℂ
  intro coreState
  change inner ℂ
      (operator coreState -
        ((epsilon : ℂ) * Complex.I) • (coreState : H))
      (state : H) = 0
  rw [inner_sub_left,
    (LinearPMap.adjoint_isFormalAdjoint hdense).symm coreState state,
    heigen]
  simp [inner_smul_left, inner_smul_right]

/-- Von Neumann's dense-imaginary-range criterion, proved directly for
Mathlib's partial linear-map operators. -/
theorem closure_isSelfAdjoint_of_dense_imaginary_shifts
    (operator : H →ₗ.[ℂ] H)
    (hclosable : operator.IsClosable)
    (hdense : Dense (operator.domain : Set H))
    (hsymmetric : operator.IsFormalAdjoint operator)
    (hplus : DenseRange (domainImaginaryShift operator 1))
    (hminus : DenseRange (domainImaginaryShift operator (-1))) :
    IsSelfAdjoint operator.closure := by
  let closedOperator := operator.closure
  have hclosedSymmetric :
      closedOperator.IsFormalAdjoint closedOperator :=
    closure_formalSymmetric operator hclosable hdense hsymmetric
  have hplusClosed :
      DenseRange (domainImaginaryShift closedOperator 1) :=
    denseRange_domainImaginaryShift_mono operator closedOperator
      operator.le_closure 1 hplus
  have hsurjectivePlus :
      Function.Surjective (domainImaginaryShift closedOperator 1) :=
    surjective_domainImaginaryShift_of_isClosed_of_denseRange
      closedOperator hclosable.closure_isClosed hclosedSymmetric
      1 (by norm_num) hplusClosed
  have hclosed_le_adjoint : closedOperator ≤ operator.adjoint :=
    closure_le_adjoint_of_formalSymmetric
      operator hclosable hdense hsymmetric
  have hmaximal : operator.adjoint ≤ closedOperator := by
    constructor
    · intro value hvalue
      let adjointState : operator.adjoint.domain := ⟨value, hvalue⟩
      let target : H := operator.adjoint adjointState -
        Complex.I • (value : H)
      obtain ⟨closedState, hclosedState⟩ :=
        hsurjectivePlus target
      let closedAdjointState : operator.adjoint.domain :=
        ⟨(closedState : H), hclosed_le_adjoint.1 closedState.property⟩
      have hclosedValue :
          operator.adjoint closedAdjointState =
            closedOperator closedState :=
        (hclosed_le_adjoint.2
          (x := closedState) (y := closedAdjointState) rfl).symm
      let defect : operator.adjoint.domain :=
        adjointState - closedAdjointState
      have hdefectEigenI : operator.adjoint defect =
          Complex.I • (defect : H) := by
        change operator.adjoint
            (adjointState - closedAdjointState) =
          Complex.I •
            ((adjointState : H) - (closedAdjointState : H))
        change operator.adjoint.toFun
            (adjointState - closedAdjointState) = _
        change operator.adjoint.toFun closedAdjointState =
          closedOperator closedState at hclosedValue
        rw [map_sub, hclosedValue]
        change operator.adjoint adjointState -
            closedOperator closedState =
          Complex.I •
            ((value : H) - (closedState : H))
        have hclosedEquation : closedOperator closedState -
            Complex.I • (closedState : H) =
          operator.adjoint adjointState -
            Complex.I • (value : H) := by
          simpa [domainImaginaryShift, target] using hclosedState
        calc
          operator.adjoint adjointState - closedOperator closedState =
              Complex.I • (value : H) +
                (operator.adjoint adjointState -
                  Complex.I • (value : H)) -
                closedOperator closedState := by module
          _ = Complex.I • (value : H) +
                (closedOperator closedState -
                  Complex.I • (closedState : H)) -
                closedOperator closedState := by
              rw [← hclosedEquation]
          _ = Complex.I •
                ((value : H) - (closedState : H)) := by module
      have hdefectEigen : operator.adjoint defect =
          -(((-1 : ℝ) : ℂ) * Complex.I) • (defect : H) := by
        simpa using hdefectEigenI
      have hdefectZero : (defect : H) = 0 :=
        adjoint_oppositeImaginaryShift_eigen_eq_zero
          operator hdense (-1) hminus defect hdefectEigen
      have hvalue_eq : (value : H) = (closedState : H) := by
        change (value : H) - (closedState : H) = 0 at hdefectZero
        exact sub_eq_zero.mp hdefectZero
      rw [hvalue_eq]
      exact closedState.property
    · intro adjointState closedState heq
      exact (hclosed_le_adjoint.2
        (x := closedState) (y := adjointState) heq.symm).symm
  exact closure_isSelfAdjoint_of_adjoint_le
    operator hclosable hdense hsymmetric hmaximal

end General

/-! ## Native theta/CAP imaginary-shift ranges -/

/-- Either imaginary shift of the embedded native core generator. -/
def continuousThetaCAPEmbeddedShiftedCore (epsilon : ℝ) :
    ContinuousThetaCAPSchwartzCore →L[ℂ]
      ContinuousThetaCAPEmbeddedPositiveHilbert :=
  continuousThetaCAPEmbeddedCoreGenerator -
    ((epsilon : ℂ) * Complex.I) •
      continuousThetaCAPEmbeddedCoreInclusion

@[simp] theorem continuousThetaCAPEmbeddedShiftedCore_eq
    (epsilon : ℝ) (state : ContinuousThetaCAPSchwartzCore) :
    continuousThetaCAPEmbeddedShiftedCore epsilon state =
      continuousThetaCAPEmbeddedPositiveEquiv
        (continuousThetaCAPCoefficientShiftedCore epsilon state) := by
  change continuousThetaCAPEmbeddedPositiveEquiv
      (continuousThetaCAPCoefficientCoreGenerator state) -
        ((epsilon : ℂ) * Complex.I) •
          continuousThetaCAPEmbeddedPositiveEquiv
            (continuousThetaCAPCoreInclusion state) =
    continuousThetaCAPEmbeddedPositiveEquiv
      (continuousThetaCAPCoefficientCoreGenerator state -
        ((epsilon : ℂ) * Complex.I) •
          continuousThetaCAPCoreInclusion state)
  rw [map_sub, map_smul]

/-- The exact Fourier resolvents give dense range after transport through
the positive CAP embedding. -/
theorem denseRange_continuousThetaCAPEmbeddedShiftedCore
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1) :
    DenseRange (continuousThetaCAPEmbeddedShiftedCore epsilon) := by
  have htransport :=
    continuousThetaCAPEmbeddedPositiveEquiv.surjective.denseRange.comp
      (denseRange_continuousThetaCAPCoefficientShiftedCore
        epsilon hepsilon)
      continuousThetaCAPEmbeddedPositiveEquiv.continuous
  change DenseRange (fun state : ContinuousThetaCAPSchwartzCore =>
    continuousThetaCAPEmbeddedPositiveEquiv
      (continuousThetaCAPCoefficientShiftedCore epsilon state)) at htransport
  simpa only [← continuousThetaCAPEmbeddedShiftedCore_eq] using htransport

@[simp] theorem continuousThetaCAP_domainImaginaryShift_coreRangeEquiv
    (epsilon : ℝ) (state : ContinuousThetaCAPSchwartzCore) :
    domainImaginaryShift continuousThetaCAPEmbeddedCoreOperator epsilon
        (continuousThetaCAPEmbeddedCoreRangeEquiv state) =
      continuousThetaCAPEmbeddedShiftedCore epsilon state := by
  have hcoe :
      ((continuousThetaCAPEmbeddedCoreRangeEquiv state :
          continuousThetaCAPEmbeddedCoreDomain) :
        ContinuousThetaCAPEmbeddedPositiveHilbert) =
      continuousThetaCAPEmbeddedCoreInclusion state := rfl
  simp [domainImaginaryShift, continuousThetaCAPEmbeddedShiftedCore,
    continuousThetaCAPEmbeddedCoreOperator_apply, hcoe]

/-- Both native imaginary-shift ranges are dense on the actual partial
operator domain. -/
theorem denseRange_continuousThetaCAP_domainImaginaryShift
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1) :
    DenseRange
      (domainImaginaryShift
        continuousThetaCAPEmbeddedCoreOperator epsilon) := by
  apply (denseRange_continuousThetaCAPEmbeddedShiftedCore
    epsilon hepsilon).mono
  rintro value ⟨state, rfl⟩
  refine ⟨continuousThetaCAPEmbeddedCoreRangeEquiv state, ?_⟩
  exact continuousThetaCAP_domainImaginaryShift_coreRangeEquiv
    epsilon state

/-! ## Unconditional native self-adjointness and graph core -/

/-- The minimal closed logarithmic-scale theta/CAP operator is
self-adjoint.  This is the completed positive Hilbert realization requested
by the continuous pencil construction. -/
theorem continuousThetaCAPMinimalClosedOperator_isSelfAdjoint_unconditional :
    IsSelfAdjoint continuousThetaCAPMinimalClosedOperator := by
  exact closure_isSelfAdjoint_of_dense_imaginary_shifts
    continuousThetaCAPEmbeddedCoreOperator
    continuousThetaCAPEmbeddedCoreOperator_isClosable
    dense_continuousThetaCAPEmbeddedCoreOperator_domain
    continuousThetaCAPEmbeddedCoreOperator_formalSymmetric
    (denseRange_continuousThetaCAP_domainImaginaryShift
      1 (by norm_num))
    (denseRange_continuousThetaCAP_domainImaginaryShift
      (-1) (by norm_num))

/-- The self-adjoint graph closure equals the maximal Hilbert adjoint. -/
theorem continuousThetaCAPMinimalClosedOperator_eq_maximal_unconditional :
    continuousThetaCAPMinimalClosedOperator =
      continuousThetaCAPMaximalOperator := by
  have hself :=
    continuousThetaCAPMinimalClosedOperator_isSelfAdjoint_unconditional
  rw [LinearPMap.isSelfAdjoint_def,
    continuousThetaCAPMinimalClosedOperator_adjoint] at hself
  exact hself.symm

/-- The maximal-domain inclusion is now a theorem rather than a remaining
condition. -/
theorem continuousThetaCAPHasMaximalDomain_unconditional :
    ContinuousThetaCAPHasMaximalDomain :=
  continuousThetaCAPHasMaximalDomain_iff_eq.mpr
    continuousThetaCAPMinimalClosedOperator_eq_maximal_unconditional

/-- The native Schwartz profiles are an actual graph core for the maximal
continuous theta/CAP operator. -/
theorem continuousThetaCAPSchwartzIsMaximalCore_unconditional :
    ContinuousThetaCAPSchwartzIsMaximalCore :=
  continuousThetaCAPSchwartzIsMaximalCore_iff.mpr
    continuousThetaCAPHasMaximalDomain_unconditional

end

end NativeContinuousThetaCAPEssentialSelfAdjoint
end AnalyticEEP
end HatHull
end EEPRH
