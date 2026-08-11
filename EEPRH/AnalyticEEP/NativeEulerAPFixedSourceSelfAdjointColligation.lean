import EEPRH.AnalyticEEP.NativeEulerAPBoundedSelfAdjointPerturbation

/-!
# Fixed self-adjoint source-aware prime-log colligation

This file closes the operator-theoretic part of the fixed source junction.
It first extends a self-adjoint prime-log operator by one real scalar anchor,
then attaches a bounded adjoint source/observation pair.  The resulting
operator is self-adjoint for every fixed Hilbert source profile.

The construction is independent of the Euler parameter.  It therefore
cannot encode a Xi zero or a critical-line statement in its definition.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPFixedSourceSelfAdjointColligation

open scoped ENNReal lp LinearPMap

open NativeEulerAPInfinitePrimeLogOperator
open NativeEulerAPSourceAwareGreenBoundary
open NativeEulerAPBoundedSelfAdjointPerturbation

noncomputable section

set_option maxHeartbeats 800000

/-- Domain of the closed prime-log operator together with a free scalar
source port. -/
def closedPrimeSourceDiagonalDomain :
    Submodule ℂ PrimeSourceCoupledHilbert :=
  (Submodule.prod infinitePrimeLogClosedOperator.domain ⊤).comap
    (WithLp.linearEquiv 2 ℂ
      (InfinitePrimeLogHilbert × ℂ)).toLinearMap

def closedCoupledPrimeDomainState
    (state : closedPrimeSourceDiagonalDomain) :
    infinitePrimeLogClosedOperator.domain :=
  ⟨(WithLp.ofLp state.1).1, state.2.1⟩

def closedCoupledSourceCoordinate
    (state : closedPrimeSourceDiagonalDomain) : ℂ :=
  (WithLp.ofLp state.1).2

/-- The uncoupled self-adjoint diagonal: closed prime logarithm plus a real
scalar anchor. -/
def closedPrimeSourceDiagonalOperator (anchor : ℝ) :
    PrimeSourceCoupledHilbert →ₗ.[ℂ] PrimeSourceCoupledHilbert where
  domain := closedPrimeSourceDiagonalDomain
  toFun :=
    (WithLp.linearEquiv 2 ℂ
      (InfinitePrimeLogHilbert × ℂ)).symm.toLinearMap.comp
      ({
        toFun := fun state =>
          (infinitePrimeLogClosedOperator
              (closedCoupledPrimeDomainState state),
            (anchor : ℂ) * closedCoupledSourceCoordinate state)
        map_add' := by
          intro left right
          apply Prod.ext
          · change
              infinitePrimeLogClosedOperator
                  (closedCoupledPrimeDomainState left +
                    closedCoupledPrimeDomainState right) = _
            change
              infinitePrimeLogClosedOperator
                  (closedCoupledPrimeDomainState left +
                    closedCoupledPrimeDomainState right) =
                infinitePrimeLogClosedOperator
                    (closedCoupledPrimeDomainState left) +
                  infinitePrimeLogClosedOperator
                    (closedCoupledPrimeDomainState right)
            exact infinitePrimeLogClosedOperator.toFun.map_add _ _
          · change
              (anchor : ℂ) *
                  (closedCoupledSourceCoordinate left +
                    closedCoupledSourceCoordinate right) = _
            change
              (anchor : ℂ) *
                  (closedCoupledSourceCoordinate left +
                    closedCoupledSourceCoordinate right) =
                (anchor : ℂ) * closedCoupledSourceCoordinate left +
                  (anchor : ℂ) * closedCoupledSourceCoordinate right
            ring
        map_smul' := by
          intro scalar state
          apply Prod.ext
          · change
              infinitePrimeLogClosedOperator
                  (scalar • closedCoupledPrimeDomainState state) = _
            change
              infinitePrimeLogClosedOperator
                  (scalar • closedCoupledPrimeDomainState state) =
                scalar • infinitePrimeLogClosedOperator
                  (closedCoupledPrimeDomainState state)
            exact infinitePrimeLogClosedOperator.toFun.map_smul _ _
          · change
              (anchor : ℂ) *
                  (scalar * closedCoupledSourceCoordinate state) = _
            change
              (anchor : ℂ) *
                  (scalar * closedCoupledSourceCoordinate state) =
                scalar *
                  ((anchor : ℂ) * closedCoupledSourceCoordinate state)
            ring
      } : closedPrimeSourceDiagonalDomain →ₗ[ℂ]
          InfinitePrimeLogHilbert × ℂ)

@[simp] theorem closedPrimeSourceDiagonalOperator_apply_fst
    (anchor : ℝ) (state : closedPrimeSourceDiagonalDomain) :
    (WithLp.ofLp (closedPrimeSourceDiagonalOperator anchor state)).1 =
      infinitePrimeLogClosedOperator
        (closedCoupledPrimeDomainState state) := by
  rfl

@[simp] theorem closedPrimeSourceDiagonalOperator_apply_snd
    (anchor : ℝ) (state : closedPrimeSourceDiagonalDomain) :
    (WithLp.ofLp (closedPrimeSourceDiagonalOperator anchor state)).2 =
      (anchor : ℂ) * closedCoupledSourceCoordinate state := by
  rfl

/-- Embed a prime-domain vector with a zero scalar port. -/
def closedPrimeChannelEmbed
    (state : infinitePrimeLogClosedOperator.domain) :
    closedPrimeSourceDiagonalDomain :=
  ⟨WithLp.toLp 2 ((state : InfinitePrimeLogHilbert), (0 : ℂ)),
    ⟨state.2, Submodule.mem_top⟩⟩

/-- The uncoupled diagonal restricts to the original prime-log operator on
the zero scalar channel. -/
@[simp] theorem closedPrimeSourceDiagonalOperator_apply_primeEmbed
    (anchor : ℝ)
    (state : infinitePrimeLogClosedOperator.domain) :
    closedPrimeSourceDiagonalOperator anchor
        (closedPrimeChannelEmbed state) =
      WithLp.toLp 2
        (infinitePrimeLogClosedOperator state, (0 : ℂ)) := by
  apply (WithLp.linearEquiv 2 ℂ
    (InfinitePrimeLogHilbert × ℂ)).injective
  change
    (infinitePrimeLogClosedOperator state,
      (anchor : ℂ) * (0 : ℂ)) =
      (infinitePrimeLogClosedOperator state, (0 : ℂ))
  simp

/-- The diagonal extension has the same adjoint domain.  The proof restricts
an adjoint functional to the prime channel and uses boundedness of the scalar
channel in the reverse direction. -/
theorem closedPrimeSourceDiagonal_adjoint_domain_eq (anchor : ℝ) :
    (closedPrimeSourceDiagonalOperator anchor).adjoint.domain =
      closedPrimeSourceDiagonalDomain := by
  ext state
  rw [LinearPMap.mem_adjoint_domain_iff]
  let primePart : InfinitePrimeLogHilbert := (WithLp.ofLp state).1
  let scalarPart : ℂ := (WithLp.ofLp state).2
  have hPrimeMem :
      primePart ∈ infinitePrimeLogClosedOperator.domain ↔
        Continuous
          (fun x : infinitePrimeLogClosedOperator.domain =>
            inner ℂ primePart (infinitePrimeLogClosedOperator x)) := by
    have hself :
        infinitePrimeLogClosedOperator.adjoint =
          infinitePrimeLogClosedOperator :=
      LinearPMap.isSelfAdjoint_def.mp
        infinitePrimeLogClosedOperator_isSelfAdjoint
    calc
      primePart ∈ infinitePrimeLogClosedOperator.domain ↔
          primePart ∈ infinitePrimeLogClosedOperator.adjoint.domain := by
            rw [hself]
      _ ↔ Continuous
          ((innerₛₗ ℂ primePart).comp
            infinitePrimeLogClosedOperator.toFun) :=
        LinearPMap.mem_adjoint_domain_iff
          infinitePrimeLogClosedOperator primePart
      _ ↔ Continuous
          (fun x : infinitePrimeLogClosedOperator.domain =>
            inner ℂ primePart (infinitePrimeLogClosedOperator x)) := by
        rfl
  have hstateDomain :
      state ∈ closedPrimeSourceDiagonalDomain ↔
        (WithLp.ofLp state).1 ∈
          infinitePrimeLogClosedOperator.domain := by
    simp [closedPrimeSourceDiagonalDomain]
  rw [hstateDomain]
  change
    Continuous
        (fun x : closedPrimeSourceDiagonalDomain =>
          inner ℂ state
            (closedPrimeSourceDiagonalOperator anchor x)) ↔
      (WithLp.ofLp state).1 ∈
        infinitePrimeLogClosedOperator.domain
  change
    Continuous
        (fun x : closedPrimeSourceDiagonalDomain =>
          inner ℂ state
            (closedPrimeSourceDiagonalOperator anchor x)) ↔
      primePart ∈ infinitePrimeLogClosedOperator.domain
  rw [hPrimeMem]
  let embedPrime : infinitePrimeLogClosedOperator.domain →
      closedPrimeSourceDiagonalDomain := fun x =>
    closedPrimeChannelEmbed x
  have hembedPrime : Continuous embedPrime := by
    dsimp only [embedPrime, closedPrimeChannelEmbed]
    apply Continuous.subtype_mk
    fun_prop
  let projectPrime : closedPrimeSourceDiagonalDomain →
      infinitePrimeLogClosedOperator.domain := fun x =>
    closedCoupledPrimeDomainState x
  have hprojectPrime : Continuous projectPrime := by
    apply Continuous.subtype_mk
    exact (WithLp.fstL 2 ℂ InfinitePrimeLogHilbert ℂ).continuous.comp
      continuous_subtype_val
  have hsourceCoordinate :
      Continuous
        (fun x : closedPrimeSourceDiagonalDomain =>
          closedCoupledSourceCoordinate x) := by
    exact (WithLp.sndL 2 ℂ InfinitePrimeLogHilbert ℂ).continuous.comp
      continuous_subtype_val
  have hscalar :
      Continuous
        (fun x : closedPrimeSourceDiagonalDomain =>
          inner ℂ scalarPart
            ((anchor : ℂ) * closedCoupledSourceCoordinate x)) := by
    exact continuous_const.inner
      (continuous_const.mul hsourceCoordinate)
  constructor
  · intro htotal
    have hrestricted := htotal.comp hembedPrime
    convert hrestricted using 1
    funext x
    simp only [Function.comp_apply]
    change
      inner ℂ primePart (infinitePrimeLogClosedOperator x) =
        inner ℂ state
          (closedPrimeSourceDiagonalOperator anchor
            (closedPrimeChannelEmbed x))
    rw [closedPrimeSourceDiagonalOperator_apply_primeEmbed]
    rw [WithLp.prod_inner_apply]
    simp [primePart]
  · intro hprime
    have hprime' :
        Continuous
          (fun x : closedPrimeSourceDiagonalDomain =>
            inner ℂ primePart
              (infinitePrimeLogClosedOperator
                (closedCoupledPrimeDomainState x))) :=
      hprime.comp hprojectPrime
    have hsum := hprime'.add hscalar
    convert hsum using 1
    funext x
    rw [WithLp.prod_inner_apply]
    rw [closedPrimeSourceDiagonalOperator_apply_fst,
      closedPrimeSourceDiagonalOperator_apply_snd]
    rfl

/-- The prime-log plus real scalar diagonal is self-adjoint. -/
theorem closedPrimeSourceDiagonalOperator_isSelfAdjoint (anchor : ℝ) :
    IsSelfAdjoint (closedPrimeSourceDiagonalOperator anchor) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.ext
  · exact closedPrimeSourceDiagonal_adjoint_domain_eq anchor
  · intro state hAdj hDiag
    have hdomain := closedPrimeSourceDiagonal_adjoint_domain_eq anchor
    have hmem : state ∈ closedPrimeSourceDiagonalDomain :=
      hdomain ▸ hAdj
    let typed : closedPrimeSourceDiagonalDomain := ⟨state, hmem⟩
    have hdense :
        Dense (closedPrimeSourceDiagonalDomain :
          Set PrimeSourceCoupledHilbert) := by
      have hprime :=
        infinitePrimeLogClosedOperator_isSelfAdjoint.dense_domain
      have hprod :
          Dense
            ((infinitePrimeLogClosedOperator.domain :
                Set InfinitePrimeLogHilbert) ×ˢ (Set.univ : Set ℂ)) :=
        hprime.prod dense_univ
      change Dense
        ((WithLp.prodContinuousLinearEquiv 2 ℂ
          InfinitePrimeLogHilbert ℂ) ⁻¹'
          ((infinitePrimeLogClosedOperator.domain :
              Set InfinitePrimeLogHilbert) ×ˢ (Set.univ : Set ℂ)))
      exact hprod.preimage
        (WithLp.prodContinuousLinearEquiv 2 ℂ
          InfinitePrimeLogHilbert ℂ).toHomeomorph.isOpenMap
    apply LinearPMap.adjoint_apply_eq hdense ⟨state, hAdj⟩
    intro test
    let testTyped : closedPrimeSourceDiagonalDomain :=
      ⟨test, test.2⟩
    have hprimeFormal :
        infinitePrimeLogClosedOperator.IsFormalAdjoint
          infinitePrimeLogClosedOperator := by
      have h := LinearPMap.adjoint_isFormalAdjoint
        infinitePrimeLogClosedOperator_isSelfAdjoint.dense_domain
      rw [LinearPMap.isSelfAdjoint_def.mp
        infinitePrimeLogClosedOperator_isSelfAdjoint] at h
      exact h
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change
      inner ℂ
          (infinitePrimeLogClosedOperator
            (closedCoupledPrimeDomainState typed))
          (WithLp.ofLp test.1).1 +
        inner ℂ ((anchor : ℂ) * closedCoupledSourceCoordinate typed)
          (WithLp.ofLp test.1).2 =
      inner ℂ (WithLp.ofLp state).1
          (infinitePrimeLogClosedOperator
            (closedCoupledPrimeDomainState testTyped)) +
        inner ℂ (WithLp.ofLp state).2
          ((anchor : ℂ) * closedCoupledSourceCoordinate testTyped)
    have hprime := hprimeFormal
      (closedCoupledPrimeDomainState typed)
      (closedCoupledPrimeDomainState testTyped)
    change
      inner ℂ
          (infinitePrimeLogClosedOperator
            (closedCoupledPrimeDomainState typed))
          (WithLp.ofLp test.1).1 =
        inner ℂ (WithLp.ofLp state).1
          (infinitePrimeLogClosedOperator
            (closedCoupledPrimeDomainState testTyped)) at hprime
    rw [hprime]
    have hscalarEq :
        inner ℂ ((anchor : ℂ) * closedCoupledSourceCoordinate typed)
            (WithLp.ofLp test.1).2 =
          inner ℂ (WithLp.ofLp state).2
            ((anchor : ℂ) * closedCoupledSourceCoordinate testTyped) := by
      change
        inner ℂ ((anchor : ℂ) * (WithLp.ofLp state).2)
            (WithLp.ofLp test.1).2 =
          inner ℂ (WithLp.ofLp state).2
            ((anchor : ℂ) * (WithLp.ofLp test.1).2)
      simp [inner_smul_left, inner_smul_right]
      ring
    exact congrArg
      (fun value : ℂ =>
        inner ℂ (WithLp.ofLp state).1
          (infinitePrimeLogClosedOperator
            (closedCoupledPrimeDomainState testTyped)) + value)
      hscalarEq

/-- Bounded off-diagonal source injection/observation on the full product
Hilbert carrier. -/
def fixedSourceOffDiagonal
    (source : InfinitePrimeLogHilbert) :
    PrimeSourceCoupledHilbert →L[ℂ] PrimeSourceCoupledHilbert :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ
      InfinitePrimeLogHilbert ℂ).symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.toSpanSingleton ℂ source).comp
        (WithLp.sndL 2 ℂ InfinitePrimeLogHilbert ℂ)).prod
      ((innerSL ℂ source).comp
        (WithLp.fstL 2 ℂ InfinitePrimeLogHilbert ℂ)))

@[simp] theorem fixedSourceOffDiagonal_apply_fst
    (source : InfinitePrimeLogHilbert)
    (state : PrimeSourceCoupledHilbert) :
    (WithLp.ofLp (fixedSourceOffDiagonal source state)).1 =
      (WithLp.ofLp state).2 • source := by
  rfl

@[simp] theorem fixedSourceOffDiagonal_apply_snd
    (source : InfinitePrimeLogHilbert)
    (state : PrimeSourceCoupledHilbert) :
    (WithLp.ofLp (fixedSourceOffDiagonal source state)).2 =
      inner ℂ source (WithLp.ofLp state).1 := by
  rfl

/-- The fixed off-diagonal source junction is bounded and symmetric. -/
theorem fixedSourceOffDiagonal_isSymmetric
    (source : InfinitePrimeLogHilbert) :
    (fixedSourceOffDiagonal source).toLinearMap.IsSymmetric := by
  intro left right
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change
    inner ℂ ((WithLp.ofLp left).2 • source)
        (WithLp.ofLp right).1 +
      inner ℂ (inner ℂ source (WithLp.ofLp left).1)
        (WithLp.ofLp right).2 =
    inner ℂ (WithLp.ofLp left).1
        ((WithLp.ofLp right).2 • source) +
      inner ℂ (WithLp.ofLp left).2
        (inner ℂ source (WithLp.ofLp right).1)
  rw [inner_smul_left, inner_smul_right]
  simp
  ring

/-- The final fixed, source-aware, self-adjoint prime-log colligation. -/
def fixedSourceSelfAdjointColligation
    (source : InfinitePrimeLogHilbert) (anchor : ℝ) :
    PrimeSourceCoupledHilbert →ₗ.[ℂ] PrimeSourceCoupledHilbert :=
  boundedPerturbation
    (closedPrimeSourceDiagonalOperator anchor)
    (fixedSourceOffDiagonal source)

/-- Self-adjointness follows from the geometric Green pairing and bounded
source coupling, without any Euler parameter or zero assumption. -/
theorem fixedSourceSelfAdjointColligation_isSelfAdjoint
    (source : InfinitePrimeLogHilbert) (anchor : ℝ) :
    IsSelfAdjoint
      (fixedSourceSelfAdjointColligation source anchor) :=
  boundedPerturbation_isSelfAdjoint
    (closedPrimeSourceDiagonalOperator anchor)
    (fixedSourceOffDiagonal source)
    (closedPrimeSourceDiagonalOperator_isSelfAdjoint anchor)
    (fixedSourceOffDiagonal_isSymmetric source)

end

end NativeEulerAPFixedSourceSelfAdjointColligation
end AnalyticEEP
end HatHull
end EEPRH
