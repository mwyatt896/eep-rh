import EEPRH.AnalyticEEP.NativeContinuousThetaCAPEssentialSelfAdjoint

/-!
# The full-carrier Cayley bridge for the continuous theta/CAP operator

The native logarithmic-scale operator is already known to be self-adjoint on
the completed positive Hat/CAP Hilbert carrier.  This file packages that
unbounded operator as a bounded unitary without projecting any of the two CAP
channels, the five arithmetic roles, or the positive chiral embedding to a
scalar coordinate.

For a graph vector `x` set

`J₋ x = Gx - i x`,

`J₊ x = Gx + i x`.

Self-adjointness makes both ports bijective and gives `‖J₋x‖ = ‖J₊x‖`.
Consequently `U = J₊ J₋⁻¹` is a unitary on the *entire* native carrier.  The
division-free spectral equation is

`(α+i) U (J₋x) = (α-i) J₋x`,

equivalent to `Gx = -αx`.  Thus the scalar Cayley factor is only an eigenphase;
the transported object remains the full Hat/CAP state.

No Xi zero, critical-line premise, Euler-admission hypothesis, or RH statement
is used in the construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaCAPCayleyBridge

open scoped LinearPMap

open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCAPUnboundedPencil
open NativeContinuousThetaCAPEssentialSelfAdjoint

noncomputable section

abbrev NativeCarrier := ContinuousThetaCAPEmbeddedPositiveHilbert
abbrev NativeClosedOperator := continuousThetaCAPMinimalClosedOperator
abbrev NativeClosedDomain := NativeClosedOperator.domain

/-- The incoming full-carrier graph port `G - iI`. -/
def cayleyIncomingPort : NativeClosedDomain →ₗ[ℂ] NativeCarrier :=
  NativeClosedOperator.toFun -
    Complex.I • NativeClosedOperator.domain.subtype

/-- The outgoing full-carrier graph port `G + iI`. -/
def cayleyOutgoingPort : NativeClosedDomain →ₗ[ℂ] NativeCarrier :=
  NativeClosedOperator.toFun +
    Complex.I • NativeClosedOperator.domain.subtype

@[simp] theorem cayleyIncomingPort_apply (state : NativeClosedDomain) :
    cayleyIncomingPort state =
      NativeClosedOperator state - Complex.I • (state : NativeCarrier) :=
  rfl

@[simp] theorem cayleyOutgoingPort_apply (state : NativeClosedDomain) :
    cayleyOutgoingPort state =
      NativeClosedOperator state + Complex.I • (state : NativeCarrier) :=
  rfl

/-- Symmetry of the already-closed native realization, derived from the
primitive symmetric core rather than assumed by the Cayley construction. -/
theorem nativeClosedOperator_formalSymmetric :
    NativeClosedOperator.IsFormalAdjoint NativeClosedOperator := by
  exact closure_formalSymmetric
    continuousThetaCAPEmbeddedCoreOperator
    continuousThetaCAPEmbeddedCoreOperator_isClosable
    dense_continuousThetaCAPEmbeddedCoreOperator_domain
    continuousThetaCAPEmbeddedCoreOperator_formalSymmetric

/-- The two graph ports have equal norm on every full-carrier graph vector. -/
theorem norm_cayleyIncomingPort_eq_outgoingPort
    (state : NativeClosedDomain) :
    ‖cayleyIncomingPort state‖ = ‖cayleyOutgoingPort state‖ := by
  have hin := norm_imaginaryShift_sq NativeClosedOperator
    nativeClosedOperator_formalSymmetric 1 (by norm_num) state
  have hout := norm_imaginaryShift_sq NativeClosedOperator
    nativeClosedOperator_formalSymmetric (-1) (by norm_num) state
  simp only [cayleyIncomingPort_apply, cayleyOutgoingPort_apply] at *
  have hout' :
      ‖NativeClosedOperator state + Complex.I • (state : NativeCarrier)‖ ^ 2 =
        ‖NativeClosedOperator state‖ ^ 2 + ‖(state : NativeCarrier)‖ ^ 2 := by
    simpa [sub_eq_add_neg] using hout
  have hsquare : ‖cayleyIncomingPort state‖ ^ 2 =
      ‖cayleyOutgoingPort state‖ ^ 2 := by
    change
      ‖NativeClosedOperator state - Complex.I • (state : NativeCarrier)‖ ^ 2 =
        ‖NativeClosedOperator state + Complex.I • (state : NativeCarrier)‖ ^ 2
    simpa using hin.trans hout'.symm
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · have hinZero : ‖cayleyIncomingPort state‖ = 0 := by
      nlinarith [norm_nonneg (cayleyIncomingPort state),
        norm_nonneg (cayleyOutgoingPort state)]
    have houtZero : ‖cayleyOutgoingPort state‖ = 0 := by
      nlinarith [norm_nonneg (cayleyIncomingPort state),
        norm_nonneg (cayleyOutgoingPort state)]
    change ‖cayleyIncomingPort state‖ = ‖cayleyOutgoingPort state‖
    rw [hinZero, houtZero]

/-- The incoming graph port is injective. -/
theorem cayleyIncomingPort_injective :
    Function.Injective cayleyIncomingPort := by
  intro left right heq
  let state : NativeClosedDomain := left - right
  have hstate : cayleyIncomingPort state = 0 := by
    rw [show state = left - right by rfl, map_sub, heq, sub_self]
  have hsquare := norm_imaginaryShift_sq NativeClosedOperator
    nativeClosedOperator_formalSymmetric 1 (by norm_num) state
  have hportSquare : ‖cayleyIncomingPort state‖ ^ 2 =
      ‖NativeClosedOperator state‖ ^ 2 + ‖(state : NativeCarrier)‖ ^ 2 := by
    simpa [cayleyIncomingPort] using hsquare
  rw [hstate, norm_zero] at hportSquare
  norm_num at hportSquare
  have hstateSquare : ‖(state : NativeCarrier)‖ ^ 2 = 0 := by
    have hopNonneg : 0 ≤ ‖NativeClosedOperator state‖ ^ 2 := sq_nonneg _
    have hstateNonneg : 0 ≤ ‖(state : NativeCarrier)‖ ^ 2 := sq_nonneg _
    have hstateNonpos : ‖(state : NativeCarrier)‖ ^ 2 ≤ 0 := by
      calc
        ‖(state : NativeCarrier)‖ ^ 2 ≤
            ‖NativeClosedOperator state‖ ^ 2 +
              ‖(state : NativeCarrier)‖ ^ 2 :=
          le_add_of_nonneg_left hopNonneg
        _ = 0 := hportSquare.symm
    exact le_antisymm hstateNonpos hstateNonneg
  have hnorm : ‖(state : NativeCarrier)‖ = 0 := by
    have hmul : ‖(state : NativeCarrier)‖ *
        ‖(state : NativeCarrier)‖ = 0 := by
      simpa [pow_two] using hstateSquare
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · exact h
  have hzero : state = 0 := Subtype.ext (norm_eq_zero.mp hnorm)
  simpa [state, sub_eq_zero] using hzero

/-- The outgoing graph port is injective. -/
theorem cayleyOutgoingPort_injective :
    Function.Injective cayleyOutgoingPort := by
  intro left right heq
  let state : NativeClosedDomain := left - right
  have hout : cayleyOutgoingPort state = 0 := by
    rw [show state = left - right by rfl, map_sub, heq, sub_self]
  have hinNorm : ‖cayleyIncomingPort state‖ = 0 := by
    rw [norm_cayleyIncomingPort_eq_outgoingPort, hout, norm_zero]
  have hin : cayleyIncomingPort state = 0 := norm_eq_zero.mp hinNorm
  have hzero : state = 0 := cayleyIncomingPort_injective (by
    rw [hin, map_zero])
  simpa [state, sub_eq_zero] using hzero

/-- Dense imaginary-shift range passes from the core to the closed operator. -/
theorem denseRange_nativeClosedDomainImaginaryShift
    (epsilon : ℝ) (hepsilon : epsilon ^ 2 = 1) :
    DenseRange (domainImaginaryShift NativeClosedOperator epsilon) :=
  denseRange_domainImaginaryShift_mono
    continuousThetaCAPEmbeddedCoreOperator NativeClosedOperator
    continuousThetaCAPEmbeddedCoreOperator.le_closure epsilon
    (denseRange_continuousThetaCAP_domainImaginaryShift epsilon hepsilon)

/-- The incoming graph port is onto the full positive Hat/CAP carrier. -/
theorem cayleyIncomingPort_surjective :
    Function.Surjective cayleyIncomingPort := by
  have h := surjective_domainImaginaryShift_of_isClosed_of_denseRange
    NativeClosedOperator continuousThetaCAPMinimalClosedOperator_isClosed
    nativeClosedOperator_formalSymmetric 1 (by norm_num)
    (denseRange_nativeClosedDomainImaginaryShift 1 (by norm_num))
  intro value
  obtain ⟨state, hstate⟩ := h value
  refine ⟨state, ?_⟩
  simpa [domainImaginaryShift, cayleyIncomingPort] using hstate

/-- The outgoing graph port is onto the full positive Hat/CAP carrier. -/
theorem cayleyOutgoingPort_surjective :
    Function.Surjective cayleyOutgoingPort := by
  have h := surjective_domainImaginaryShift_of_isClosed_of_denseRange
    NativeClosedOperator continuousThetaCAPMinimalClosedOperator_isClosed
    nativeClosedOperator_formalSymmetric (-1) (by norm_num)
    (denseRange_nativeClosedDomainImaginaryShift (-1) (by norm_num))
  intro value
  obtain ⟨state, hstate⟩ := h value
  refine ⟨state, ?_⟩
  simpa [domainImaginaryShift, cayleyOutgoingPort,
    sub_eq_add_neg] using hstate

/-- Incoming graph coordinates give a linear equivalence with the complete
native carrier. -/
def cayleyIncomingEquiv : NativeClosedDomain ≃ₗ[ℂ] NativeCarrier :=
  LinearEquiv.ofBijective cayleyIncomingPort
    ⟨cayleyIncomingPort_injective, cayleyIncomingPort_surjective⟩

/-- Outgoing graph coordinates give a linear equivalence with the complete
native carrier. -/
def cayleyOutgoingEquiv : NativeClosedDomain ≃ₗ[ℂ] NativeCarrier :=
  LinearEquiv.ofBijective cayleyOutgoingPort
    ⟨cayleyOutgoingPort_injective, cayleyOutgoingPort_surjective⟩

/-- The full-carrier Cayley transform `J₊ J₋⁻¹`. -/
def continuousThetaCAPCayleyLinearEquiv : NativeCarrier ≃ₗ[ℂ] NativeCarrier :=
  cayleyIncomingEquiv.symm.trans cayleyOutgoingEquiv

@[simp] theorem continuousThetaCAPCayleyLinearEquiv_on_incoming
    (state : NativeClosedDomain) :
    continuousThetaCAPCayleyLinearEquiv (cayleyIncomingPort state) =
      cayleyOutgoingPort state := by
  change cayleyOutgoingEquiv
      (cayleyIncomingEquiv.symm (cayleyIncomingEquiv state)) =
    cayleyOutgoingEquiv state
  rw [LinearEquiv.symm_apply_apply]

/-- The full-carrier Cayley transform preserves the native positive norm. -/
theorem norm_continuousThetaCAPCayleyLinearEquiv
    (state : NativeCarrier) :
    ‖continuousThetaCAPCayleyLinearEquiv state‖ = ‖state‖ := by
  obtain ⟨graphState, rfl⟩ := cayleyIncomingPort_surjective state
  rw [continuousThetaCAPCayleyLinearEquiv_on_incoming,
    norm_cayleyIncomingPort_eq_outgoingPort]

/-- The bounded unitary Cayley package of the complete, multichannel native
Hat/CAP operator. -/
def continuousThetaCAPCayleyUnitary : NativeCarrier ≃ₗᵢ[ℂ] NativeCarrier :=
  LinearIsometryEquiv.mk continuousThetaCAPCayleyLinearEquiv
    norm_continuousThetaCAPCayleyLinearEquiv

@[simp] theorem continuousThetaCAPCayleyUnitary_on_incoming
    (state : NativeClosedDomain) :
    continuousThetaCAPCayleyUnitary (cayleyIncomingPort state) =
      cayleyOutgoingPort state :=
  continuousThetaCAPCayleyLinearEquiv_on_incoming state

/-- Division-free Cayley form of the full graph equation.  The state is never
replaced by a scalar: `alpha` controls only the eigenphase on the transported
full-carrier vector. -/
theorem graph_equation_iff_cayley_equation
    (alpha : ℂ) (state : NativeClosedDomain) :
    NativeClosedOperator state =
        (-alpha) • (state : NativeCarrier) ↔
      (alpha + Complex.I) •
          continuousThetaCAPCayleyUnitary (cayleyIncomingPort state) =
        (alpha - Complex.I) • cayleyIncomingPort state := by
  rw [continuousThetaCAPCayleyUnitary_on_incoming]
  simp only [cayleyIncomingPort_apply, cayleyOutgoingPort_apply]
  constructor <;> intro h
  · rw [h]
    module
  · have hfactor :
        (2 * Complex.I) •
            (NativeClosedOperator state +
              alpha • (state : NativeCarrier)) = 0 := by
      calc
        (2 * Complex.I) •
              (NativeClosedOperator state +
                alpha • (state : NativeCarrier)) =
            (alpha + Complex.I) •
                (NativeClosedOperator state +
                  Complex.I • (state : NativeCarrier)) -
              (alpha - Complex.I) •
                (NativeClosedOperator state -
                  Complex.I • (state : NativeCarrier)) := by
            simp only [add_smul, sub_smul, smul_add, smul_sub, smul_smul]
            rw [add_mul, sub_mul, Complex.I_mul_I]
            ring_nf
            module
        _ = 0 := sub_eq_zero.mpr h
    rcases smul_eq_zero.mp hfactor with hscalar | hvector
    · norm_num [Complex.I_ne_zero] at hscalar
    · simpa [neg_smul] using eq_neg_of_add_eq_zero_left hvector

end

end NativeContinuousThetaCAPCayleyBridge
end AnalyticEEP
end HatHull
end EEPRH
