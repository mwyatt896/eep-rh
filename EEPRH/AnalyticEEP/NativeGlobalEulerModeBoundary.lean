import EEPRH.AnalyticEEP.NativeGlobalDiscreteCAPPencil
import EEPRH.AnalyticEEP.NativeRiemannReduction

/-!
# Exact Euler-mode boundary for the constructed global CAP pencil

The global positive carrier and its symmetric oriented operator pair are now
concrete.  This file states the only remaining spectral input for that pair:
every closed native Euler boundary must produce a nonzero mode satisfying the
centered pencil equation.

The resulting implication to the native critical line and to Mathlib's exact
`RiemannHypothesis` is proved below.  No inhabitant of the mode-realization
predicate is constructed.  In particular, the bounded discrete adjacency is
an audit model of the global symmetry mechanism; its contraction theorem
shows that the final all-zero realization must use the unbounded logarithmic
momentum carrier described in the execution report.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeGlobalEulerModeBoundary

open NativeCenteredThetaGaugePencil
open NativeChiralCAPFiberHilbertLift
open NativeCompletedXiEEP
open NativeGlobalDiscreteCAPPencil
open NativeRiemannReduction

noncomputable section

/--
The exact remaining mode-realization property for the already-constructed
concrete symmetric pair.  The only local hypothesis is closure of the native
Euler/Xi boundary.
-/
def HasDiscreteGlobalEulerModeRealization : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      ∃ mode : CAPFiberDomain ComplexHatScaleHilbert,
        mode ≠ 0 ∧
          IsCenteredPencilMode
            discreteGlobalOrientedOperatorPair.1
            discreteGlobalOrientedOperatorPair.2
            (centeredSpectralParameter sigma tau)
            mode

/-- A realization of every closed Euler mode in the concrete symmetric pair
forces the native critical-line law. -/
theorem nativeXiCriticalLine_of_discreteGlobalEulerModes
    (hrealize : HasDiscreteGlobalEulerModeRealization) :
    NativeXiCriticalLineLaw := by
  intro sigma tau hzero
  rcases hrealize sigma tau hzero with
    ⟨mode, hmode_ne, hmode⟩
  have himag :
      (centeredSpectralParameter sigma tau).im = 0 :=
    centeredParameter_real_of_discreteGlobalMode
      hmode hmode_ne
  simp [centeredSpectralParameter] at himag
  linarith

/-- The same exact mode-realization property implies Mathlib's RH statement. -/
theorem riemannHypothesis_of_discreteGlobalEulerModes
    (hrealize : HasDiscreteGlobalEulerModeRealization) :
    RiemannHypothesis :=
  riemannHypothesis_of_nativeXiCriticalLine
    (nativeXiCriticalLine_of_discreteGlobalEulerModes hrealize)

end

end NativeGlobalEulerModeBoundary
end AnalyticEEP
end HatHull
end EEPRH
