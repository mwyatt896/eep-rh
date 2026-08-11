import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSourceAwareScaleUnitary

/-!
# The inverse-Cayley relation of the full source-aware Hat scale unitary

The preceding file constructs a parameter-independent unitary on the entire
two-sided hierarchy state.  This file defines its inverse-Cayley graph
relation directly.  It therefore avoids mistaking one bounded routing step
for the unbounded scale generator while retaining every Hat/CAP channel.

The spectral parameter appears only when asking whether a nonzero state is
an eigen-edge of that fixed relation.  Unitarity then forces the centered
parameter to be real.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaSourceAwareCayleyRelation

open NativeProfileFaithfulHatThetaSourceAwareScaleUnitary

noncomputable section

abbrev SourceAwareScaleCarrier :=
  ThetaSourceAwareTwoSidedScaleHilbert

/-- Parameter-independent inverse-Cayley graph equation

`(U - I)y = i(U + I)x`.

For an ordinary self-adjoint operator `G`, this is exactly the equation
obtained from `U = (G+i)(G-i)^{-1}` after setting `y = Gx`. -/
def SourceAwareCayleyGraph
    (state generator : SourceAwareScaleCarrier) : Prop :=
  thetaSourceAwareScaleUnitary generator - generator =
    Complex.I • (thetaSourceAwareScaleUnitary state + state)

/-- Division-free eigenphase equation for the full multichannel unitary. -/
def SourceAwareCayleyEigenEquation
    (alpha : ℂ) (state : SourceAwareScaleCarrier) : Prop :=
  (alpha + Complex.I) • thetaSourceAwareScaleUnitary state =
    (alpha - Complex.I) • state

/-- The inverse-Cayley graph equation with generator `-alpha * state` is
exactly the full-carrier eigenphase equation. -/
theorem cayleyGraph_neg_smul_iff_eigenEquation
    (alpha : ℂ) (state : SourceAwareScaleCarrier) :
    SourceAwareCayleyGraph state ((-alpha) • state) ↔
      SourceAwareCayleyEigenEquation alpha state := by
  unfold SourceAwareCayleyGraph SourceAwareCayleyEigenEquation
  constructor <;> intro h
  · apply sub_eq_zero.mp
    calc
      (alpha + Complex.I) • thetaSourceAwareScaleUnitary state -
            (alpha - Complex.I) • state =
          -((thetaSourceAwareScaleUnitary ((-alpha) • state) -
                (-alpha) • state) -
              Complex.I •
                (thetaSourceAwareScaleUnitary state + state)) := by
            rw [map_smul]
            module
      _ = 0 := by rw [h]; simp
  · apply sub_eq_zero.mp
    calc
      (thetaSourceAwareScaleUnitary ((-alpha) • state) -
            (-alpha) • state) -
          Complex.I •
            (thetaSourceAwareScaleUnitary state + state) =
          -((alpha + Complex.I) •
                thetaSourceAwareScaleUnitary state -
              (alpha - Complex.I) • state) := by
            rw [map_smul]
            module
      _ = 0 := by rw [h]; simp

/-- A nonzero eigen-edge of the inverse-Cayley relation has real centered
parameter.  This uses only the positive norm and the full-state unitarity. -/
theorem im_eq_zero_of_cayleyEigenEquation
    (alpha : ℂ) (state : SourceAwareScaleCarrier)
    (hstate : state ≠ 0)
    (heigen : SourceAwareCayleyEigenEquation alpha state) :
    alpha.im = 0 := by
  have hnorm := congrArg norm heigen
  have hnormEq :
      ‖alpha + Complex.I‖ * ‖state‖ =
        ‖alpha - Complex.I‖ * ‖state‖ := by
    change
      ‖(alpha + Complex.I) • thetaSourceAwareScaleUnitary state‖ =
        ‖(alpha - Complex.I) • state‖ at hnorm
    rw [norm_smul, thetaSourceAwareScaleUnitary.norm_map,
      norm_smul] at hnorm
    exact hnorm
  have hstatePos : 0 < ‖state‖ := norm_pos_iff.mpr hstate
  have hscalar :
      ‖alpha + Complex.I‖ = ‖alpha - Complex.I‖ := by
    nlinarith
  have hsquare := congrArg (fun value : ℝ => value ^ 2) hscalar
  rw [← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq] at hsquare
  simp [Complex.normSq, Complex.I] at hsquare
  nlinarith

/-- Equivalent reality statement phrased on the inverse-Cayley graph. -/
theorem im_eq_zero_of_cayleyGraph_neg_smul
    (alpha : ℂ) (state : SourceAwareScaleCarrier)
    (hstate : state ≠ 0)
    (hgraph : SourceAwareCayleyGraph state ((-alpha) • state)) :
    alpha.im = 0 :=
  im_eq_zero_of_cayleyEigenEquation alpha state hstate
    ((cayleyGraph_neg_smul_iff_eigenEquation alpha state).1 hgraph)

end

end NativeProfileFaithfulHatThetaSourceAwareCayleyRelation
end AnalyticEEP
end HatHull
end EEPRH
