import EEPRH.AnalyticEEP.NativeEulerAPPrimeSourceDomainClassification

/-!
# A fixed source-aware Green boundary for the prime-log operator

This file constructs the operator-theoretic source junction before choosing
an Euler parameter.  A fixed Hilbert source vector `g` is attached to the
self-adjoint prime-log channel by the adjoint pair

`u ↦ u • g`,  `x ↦ ⟪g, x⟫`.

The resulting two-channel partial operator has domain
`Dom(L) × ℂ` and satisfies the exact Green/symmetry identity whenever the
scalar anchor is real.  The construction is parameter-independent: neither
`s`, a Xi zero, nor a critical-line predicate occurs in its definition.

The preceding domain-classification file proves why the centered-boundary
Euler source cannot simply be substituted for `g`: `p⁻¹ᐟ²` is not an
ordinary Hilbert vector.  It must enter a later completion as a boundary
orbit of this source architecture.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPSourceAwareGreenBoundary

open scoped ENNReal lp LinearPMap

open NativeEulerAPInfinitePrimeLogOperator

noncomputable section

/-- Prime-log Hilbert channel plus one scalar source port, equipped with the
genuine `L²` product inner product. -/
abbrev PrimeSourceCoupledHilbert :=
  WithLp 2 (InfinitePrimeLogHilbert × ℂ)

/-- Natural fixed domain: the logarithmically weighted prime domain and an
unrestricted scalar port. -/
def primeSourceCoupledDomain :
    Submodule ℂ PrimeSourceCoupledHilbert :=
  (Submodule.prod infinitePrimeLogCoreOperator.domain ⊤).comap
    (WithLp.linearEquiv 2 ℂ
      (InfinitePrimeLogHilbert × ℂ)).toLinearMap

/-- Recover the typed prime component of a coupled-domain state. -/
def coupledPrimeDomainState
    (state : primeSourceCoupledDomain) :
    infinitePrimeLogCoreOperator.domain :=
  ⟨(WithLp.ofLp state.1).1, state.2.1⟩

/-- Scalar source coordinate of a coupled-domain state. -/
def coupledSourceCoordinate
    (state : primeSourceCoupledDomain) : ℂ :=
  (WithLp.ofLp state.1).2

/-- Linear projection to the typed prime-log domain. -/
def coupledPrimeDomainProjection :
    primeSourceCoupledDomain →ₗ[ℂ]
      infinitePrimeLogCoreOperator.domain where
  toFun := coupledPrimeDomainState
  map_add' left right := rfl
  map_smul' scalar state := rfl

/-- Linear projection to the scalar source coordinate. -/
def coupledSourceProjection :
    primeSourceCoupledDomain →ₗ[ℂ] ℂ where
  toFun := coupledSourceCoordinate
  map_add' left right := rfl
  map_smul' scalar state := rfl

/-- Injection from the scalar source port into a fixed prime profile. -/
def fixedPrimeSourceInjection
    (source : InfinitePrimeLogHilbert) :
    ℂ →ₗ[ℂ] InfinitePrimeLogHilbert where
  toFun scalar := scalar • source
  map_add' left right := by simp [add_smul]
  map_smul' scalar value := by simp [smul_smul]

/-- Adjoint observation of the fixed prime source profile. -/
def fixedPrimeSourceObservation
    (source : InfinitePrimeLogHilbert) :
    InfinitePrimeLogHilbert →ₗ[ℂ] ℂ where
  toFun state := inner ℂ source state
  map_add' left right := inner_add_right _ _ _
  map_smul' scalar state := inner_smul_right _ _ _

/-- The source injection and source observation are an exact adjoint pair. -/
theorem fixedPrimeSource_injection_observation_green
    (source : InfinitePrimeLogHilbert)
    (scalar : ℂ) (state : InfinitePrimeLogHilbert) :
    inner ℂ (fixedPrimeSourceInjection source scalar) state =
      inner ℂ scalar (fixedPrimeSourceObservation source state) := by
  simp [fixedPrimeSourceInjection, fixedPrimeSourceObservation,
    inner_smul_left]
  ring

/-- Prime-channel row of the fixed source junction. -/
def fixedPrimeSourcePrimeRow
    (source : InfinitePrimeLogHilbert) :
    primeSourceCoupledDomain →ₗ[ℂ] InfinitePrimeLogHilbert :=
  (infinitePrimeLogCoreOperator.toFun.comp
      coupledPrimeDomainProjection) +
    ((fixedPrimeSourceInjection source).comp
      coupledSourceProjection)

/-- Scalar source-return row of the fixed source junction. -/
def fixedPrimeSourceScalarRow
    (source : InfinitePrimeLogHilbert) (anchor : ℝ) :
    primeSourceCoupledDomain →ₗ[ℂ] ℂ :=
  ((fixedPrimeSourceObservation source).comp
      (LinearMap.fst ℂ InfinitePrimeLogHilbert ℂ |>.comp
        (WithLp.linearEquiv 2 ℂ
          (InfinitePrimeLogHilbert × ℂ)).toLinearMap |>.comp
        primeSourceCoupledDomain.subtype)) +
    ((anchor : ℂ) • coupledSourceProjection)

/-- The two rows, returned to the `L²` product carrier. -/
def fixedPrimeSourceCoupledDomainMap
    (source : InfinitePrimeLogHilbert) (anchor : ℝ) :
    primeSourceCoupledDomain →ₗ[ℂ] PrimeSourceCoupledHilbert :=
  (WithLp.linearEquiv 2 ℂ
      (InfinitePrimeLogHilbert × ℂ)).symm.toLinearMap.comp
    ((fixedPrimeSourcePrimeRow source).prod
      (fixedPrimeSourceScalarRow source anchor))

/-- Fixed source-aware prime-log core.  The real scalar `anchor` is a genuine
operator parameter fixed at construction time, not an Euler spectral
parameter. -/
def fixedPrimeSourceCoupledCoreOperator
    (source : InfinitePrimeLogHilbert) (anchor : ℝ) :
    PrimeSourceCoupledHilbert →ₗ.[ℂ] PrimeSourceCoupledHilbert where
  domain := primeSourceCoupledDomain
  toFun := fixedPrimeSourceCoupledDomainMap source anchor

@[simp] theorem fixedPrimeSourceCoupledCoreOperator_apply_fst
    (source : InfinitePrimeLogHilbert) (anchor : ℝ)
    (state : primeSourceCoupledDomain) :
    (WithLp.ofLp
      (fixedPrimeSourceCoupledCoreOperator source anchor state)).1 =
      infinitePrimeLogCoreOperator
          (coupledPrimeDomainState state) +
        coupledSourceCoordinate state • source := by
  rfl

@[simp] theorem fixedPrimeSourceCoupledCoreOperator_apply_snd
    (source : InfinitePrimeLogHilbert) (anchor : ℝ)
    (state : primeSourceCoupledDomain) :
    (WithLp.ofLp
      (fixedPrimeSourceCoupledCoreOperator source anchor state)).2 =
      inner ℂ source (WithLp.ofLp state.1).1 +
        (anchor : ℂ) * coupledSourceCoordinate state := by
  rfl

/-- Exact source-aware Green identity.  The two cross terms cancel because
injection and observation are adjoints; the real anchor contributes no
skew boundary flux. -/
theorem fixedPrimeSourceCoupledCore_greenIdentity
    (source : InfinitePrimeLogHilbert) (anchor : ℝ)
    (left right : primeSourceCoupledDomain) :
    inner ℂ
        (fixedPrimeSourceCoupledCoreOperator source anchor left)
        (right : PrimeSourceCoupledHilbert) =
      inner ℂ
        (left : PrimeSourceCoupledHilbert)
        (fixedPrimeSourceCoupledCoreOperator source anchor right) := by
  have hprime := infinitePrimeLogCoreOperator_formalSymmetric
    (coupledPrimeDomainState left) (coupledPrimeDomainState right)
  change
    inner ℂ
        (infinitePrimeLogCoreOperator (coupledPrimeDomainState left))
        (WithLp.ofLp right.1).1 =
      inner ℂ (WithLp.ofLp left.1).1
        (infinitePrimeLogCoreOperator
          (coupledPrimeDomainState right)) at hprime
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change
    inner ℂ
        (infinitePrimeLogCoreOperator (coupledPrimeDomainState left) +
          coupledSourceCoordinate left • source)
        (WithLp.ofLp right.1).1 +
      inner ℂ
        (inner ℂ source (WithLp.ofLp left.1).1 +
          (anchor : ℂ) * coupledSourceCoordinate left)
        (WithLp.ofLp right.1).2 =
    inner ℂ (WithLp.ofLp left.1).1
        (infinitePrimeLogCoreOperator (coupledPrimeDomainState right) +
          coupledSourceCoordinate right • source) +
      inner ℂ (WithLp.ofLp left.1).2
        (inner ℂ source (WithLp.ofLp right.1).1 +
          (anchor : ℂ) * coupledSourceCoordinate right)
  rw [inner_add_left, inner_add_right,
    inner_add_left, inner_add_right]
  rw [hprime]
  simp only [coupledSourceCoordinate]
  rw [inner_smul_left, inner_smul_right]
  simp
  ring

/-- The coupled core is formally symmetric. -/
theorem fixedPrimeSourceCoupledCoreOperator_formalSymmetric
    (source : InfinitePrimeLogHilbert) (anchor : ℝ) :
    (fixedPrimeSourceCoupledCoreOperator source anchor).IsFormalAdjoint
      (fixedPrimeSourceCoupledCoreOperator source anchor) := by
  intro left right
  exact fixedPrimeSourceCoupledCore_greenIdentity
    source anchor left right

/-- The canonical strict-right Euler source gives a valid source-aware core,
but the dependence on `s` is visible in the source argument.  This theorem is
an admissible specialization, not the final fixed spectral colligation. -/
def strictRightEulerSourceCoupledCore
    (s : ℂ) (hs : (1 : ℝ) / 2 < s.re) (anchor : ℝ) :
    PrimeSourceCoupledHilbert →ₗ.[ℂ] PrimeSourceCoupledHilbert :=
  fixedPrimeSourceCoupledCoreOperator
    (NativeEulerAPRelativeDeterminantSourceBlock.primeRelativeSourceVector
      s hs) anchor

theorem strictRightEulerSourceCoupledCore_formalSymmetric
    (s : ℂ) (hs : (1 : ℝ) / 2 < s.re) (anchor : ℝ) :
    (strictRightEulerSourceCoupledCore s hs anchor).IsFormalAdjoint
      (strictRightEulerSourceCoupledCore s hs anchor) :=
  fixedPrimeSourceCoupledCoreOperator_formalSymmetric _ _

end

end NativeEulerAPSourceAwareGreenBoundary
end AnalyticEEP
end HatHull
end EEPRH
