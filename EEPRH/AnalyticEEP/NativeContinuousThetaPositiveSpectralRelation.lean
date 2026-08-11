import EEPRH.AnalyticEEP.NativePositivePortLinearRelation
import EEPRH.AnalyticEEP.NativeContinuousThetaCAPEssentialSelfAdjoint

/-!
# The fixed positive continuous theta/CAP spectral relation

The continuous logarithmic-scale CAP operator has already been proved
self-adjoint on its positive Hilbert completion.  This file records its graph
as a parameter-independent self-adjoint linear relation and packages the
spectral-reality consequence in exactly the form needed by a generalized
Euler--theta mode.

No spectral parameter occurs in the carrier, domain, operator, or relation.
The only parameter-dependent datum in the final theorem is an edge asserted
to belong to this fixed graph.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeContinuousThetaPositiveSpectralRelation

open NativePositivePortLinearRelation
open NativePositivePortLinearRelation.PositivePortBoundarySystem
open NativeContinuousThetaCAPHilbertCarrier
open NativeContinuousThetaCAPUnboundedPencil
open NativeContinuousThetaCAPEssentialSelfAdjoint

noncomputable section

/-- The graph of the unconditional self-adjoint continuous theta/CAP
operator, regarded as a fixed positive spectral relation. -/
def continuousThetaCAPPositiveSpectralRelation :
    Submodule ℂ
      (ContinuousThetaCAPEmbeddedPositiveHilbert ×
        ContinuousThetaCAPEmbeddedPositiveHilbert) :=
  continuousThetaCAPMinimalClosedOperator.graph

/-- The fixed positive spectral relation is self-adjoint. -/
theorem continuousThetaCAPPositiveSpectralRelation_isSelfAdjoint :
    IsSelfAdjointRelation
      continuousThetaCAPPositiveSpectralRelation := by
  unfold IsSelfAdjointRelation continuousThetaCAPPositiveSpectralRelation
  rw [← LinearPMap.adjoint_graph_eq_graph_adjoint]
  · exact congrArg LinearPMap.graph
      (LinearPMap.isSelfAdjoint_def.mp
        continuousThetaCAPMinimalClosedOperator_isSelfAdjoint_unconditional).symm
  · exact dense_continuousThetaCAPEmbeddedCoreOperator_domain.mono
      continuousThetaCAPEmbeddedCoreOperator.le_closure.1

/-- Hence the fixed positive relation is symmetric. -/
theorem continuousThetaCAPPositiveSpectralRelation_isSymmetric :
    IsSymmetricRelation
      continuousThetaCAPPositiveSpectralRelation :=
  continuousThetaCAPPositiveSpectralRelation_isSelfAdjoint.isSymmetric

/-- A nonzero generalized Euler--theta edge admitted by the fixed positive
CAP relation has real centered spectral parameter.  This theorem makes no
claim that an arbitrary generalized mode is admitted; it proves exactly what
follows once the mode is placed in the independently constructed domain. -/
theorem alpha_im_eq_zero_of_mem_positiveSpectralRelation
    {alpha : ℂ}
    {state : ContinuousThetaCAPEmbeddedPositiveHilbert}
    (hedge : (state, (-alpha) • state) ∈
      continuousThetaCAPPositiveSpectralRelation)
    (hstate : state ≠ 0) :
    alpha.im = 0 :=
  eigenvalue_im_eq_zero_of_symmetricRelation
    continuousThetaCAPPositiveSpectralRelation_isSymmetric hedge hstate

/-- Equivalent operator-domain spelling of the spectral-reality theorem. -/
theorem alpha_im_eq_zero_of_minimalClosedOperator_eigenvector
    {alpha : ℂ}
    (state : continuousThetaCAPMinimalClosedOperator.domain)
    (heigen : continuousThetaCAPMinimalClosedOperator state =
      (-alpha) • (state : ContinuousThetaCAPEmbeddedPositiveHilbert))
    (hstate : (state : ContinuousThetaCAPEmbeddedPositiveHilbert) ≠ 0) :
    alpha.im = 0 := by
  apply alpha_im_eq_zero_of_mem_positiveSpectralRelation
    (state := (state : ContinuousThetaCAPEmbeddedPositiveHilbert))
    (hstate := hstate)
  change
    ((state : ContinuousThetaCAPEmbeddedPositiveHilbert),
      (-alpha) • (state : ContinuousThetaCAPEmbeddedPositiveHilbert)) ∈
        continuousThetaCAPMinimalClosedOperator.graph
  rw [LinearPMap.mem_graph_iff]
  exact ⟨state, rfl, heigen⟩

end

end NativeContinuousThetaPositiveSpectralRelation
end AnalyticEEP
end HatHull
end EEPRH
