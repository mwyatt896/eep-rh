import EEPRH.AnalyticEEP.NativeHedenmalmThetaGaugeCandidate
import EEPRH.AnalyticEEP.NativeChiralCAPFiberHilbertLift

/-!
# The bilateral theta seam carried by the two chiral CAP channels

The lower-boundary theta primitive alone hides the global completion inside
the kernel of the theta gauge.  This file keeps both completions:

* `centeredThetaMode` is propagated from `-∞`;
* `centeredThetaUpperMode` is propagated backward from `+∞`.

Their difference is the full bilateral Mellin transform times the nonzero
free scale phase.  Consequently the two chiral boundary channels glue at one
(equivalently every) finite cut exactly when the centered Xi response
vanishes, once the independently stated Mellin identity is supplied.

This is an exact construction of the boundary seam.  It does not assert the
remaining global self-adjointness law: that law must show that CAP refinement
transports the two-channel seam into the positive fibrewise Hilbert metric
constructed in `NativeChiralCAPFiberHilbertLift`.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeBilateralThetaCAPSeam

open Complex MeasureTheory Set
open NativeHedenmalmThetaGaugeCandidate
open NativeChiralCAPPositiveMetric

noncomputable section

/-- The centered log-scale Mellin integrand. -/
def centeredThetaMellinIntegrand
    (alpha : ℂ) (x : ℝ) : ℂ :=
  (centeredThetaLogKernel x : ℂ) *
    Complex.exp (Complex.I * alpha * x)

/-- The primitive of the same kernel propagated backward from `+∞`. -/
def centeredThetaUpperPrimitive
    (alpha : ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ in Ioi x,
    centeredThetaMellinIntegrand alpha y

/-- Canonical theta mode satisfying the upper boundary condition. -/
def centeredThetaUpperMode
    (alpha : ℂ) : ℝ → ℂ :=
  fun x =>
    -Complex.exp (-Complex.I * alpha * x) *
      centeredThetaUpperPrimitive alpha x

/-- The two boundary completions as the two native CAP companion channels. -/
def bilateralThetaCAPState
    (alpha : ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![
    centeredThetaMode alpha x,
    centeredThetaUpperMode alpha x
  ]

/-- The same seam in the explicit positive four-channel chiral carrier. -/
def bilateralThetaPositiveState
    (alpha : ℂ) (x : ℝ) : Fin 4 → ℂ :=
  capPositiveEmbeddingComplex
    (bilateralThetaCAPState alpha x)

/-- Integrability datum needed to split the bilateral Mellin integral. -/
def CenteredThetaMellinIntegrable (alpha : ℂ) : Prop :=
  Integrable (centeredThetaMellinIntegrand alpha)

/-- The bilateral Mellin integral splits exactly at every finite scale cut. -/
theorem centeredThetaMellinTransform_eq_lower_add_upper
    {alpha : ℂ}
    (hintegrable : CenteredThetaMellinIntegrable alpha)
    (x : ℝ) :
    centeredThetaMellinTransform alpha =
      centeredThetaLowerPrimitive alpha x +
        centeredThetaUpperPrimitive alpha x := by
  have hdisjoint : Disjoint (Iic x) (Ioi x) :=
    Set.disjoint_left.mpr (by
      intro point hleft hright
      simp only [mem_Iic] at hleft
      simp only [mem_Ioi] at hright
      exact (not_lt_of_ge hleft) hright)
  have hmeasure :
      (volume : Measure ℝ) =
        volume.restrict (Iic x) +
          volume.restrict (Ioi x) := by
    have hunion :=
      Measure.restrict_union
        (μ := (volume : Measure ℝ))
        hdisjoint measurableSet_Ioi
    rw [Iic_union_Ioi, Measure.restrict_univ] at hunion
    exact hunion
  rw [centeredThetaMellinTransform,
    show (fun y : ℝ =>
        (centeredThetaLogKernel y : ℂ) *
          Complex.exp (Complex.I * alpha * y)) =
      centeredThetaMellinIntegrand alpha by rfl,
    hmeasure]
  rw [integral_add_measure
    hintegrable.integrableOn
    hintegrable.integrableOn]
  simp [centeredThetaLowerPrimitive,
    centeredThetaUpperPrimitive,
    centeredThetaMellinIntegrand, mul_comm]

/-- The two boundary modes differ by exactly the full Mellin seam. -/
theorem lowerMode_sub_upperMode
    {alpha : ℂ}
    (hintegrable : CenteredThetaMellinIntegrable alpha)
    (x : ℝ) :
    centeredThetaMode alpha x -
        centeredThetaUpperMode alpha x =
      Complex.exp (-Complex.I * alpha * x) *
        centeredThetaMellinTransform alpha := by
  rw [centeredThetaMode, centeredThetaUpperMode]
  rw [centeredThetaMellinTransform_eq_lower_add_upper
    hintegrable x]
  ring

/-- Equality of the two chiral completions is equivalent to a zero seam. -/
theorem lowerMode_eq_upperMode_iff_mellin_eq_zero
    {alpha : ℂ}
    (hintegrable : CenteredThetaMellinIntegrable alpha)
    (x : ℝ) :
    centeredThetaMode alpha x =
        centeredThetaUpperMode alpha x ↔
      centeredThetaMellinTransform alpha = 0 := by
  rw [← sub_eq_zero]
  rw [lowerMode_sub_upperMode hintegrable x]
  exact mul_eq_zero_iff_left
    (Complex.exp_ne_zero (-Complex.I * alpha * x))

/--
Under the concrete Mellin identity, CAP seam closure is exactly the centered
Xi zero condition.
-/
theorem lowerMode_eq_upperMode_iff_centeredXi_eq_zero
    (laws : CenteredThetaGaugeAnalyticLaws)
    (alpha : ℂ)
    (hintegrable : CenteredThetaMellinIntegrable alpha)
    (x : ℝ) :
    centeredThetaMode alpha x =
        centeredThetaUpperMode alpha x ↔
      centeredXiEEP alpha = 0 := by
  rw [lowerMode_eq_upperMode_iff_mellin_eq_zero
    hintegrable x]
  rw [← laws.mellin_identity]
  unfold normalizedCenteredThetaMellinTransform
  simp

/-- At a centered Xi zero the native CAP state lies on its chiral diagonal. -/
theorem bilateralThetaCAPState_eq_diagonal_of_centeredXi_eq_zero
    (laws : CenteredThetaGaugeAnalyticLaws)
    (alpha : ℂ)
    (hintegrable : CenteredThetaMellinIntegrable alpha)
    (x : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    bilateralThetaCAPState alpha x =
      ![
        centeredThetaMode alpha x,
        centeredThetaMode alpha x
      ] := by
  have hglue :
      centeredThetaMode alpha x =
        centeredThetaUpperMode alpha x :=
    (lowerMode_eq_upperMode_iff_centeredXi_eq_zero
      laws alpha hintegrable x).mpr hzero
  funext index
  fin_cases index <;>
    simp [bilateralThetaCAPState, hglue]

/--
The positive four-channel representative of a closed seam is the canonical
`(2u,2u,u,u)` chiral CAP state.
-/
theorem bilateralThetaPositiveState_of_centeredXi_eq_zero
    (laws : CenteredThetaGaugeAnalyticLaws)
    (alpha : ℂ)
    (hintegrable : CenteredThetaMellinIntegrable alpha)
    (x : ℝ)
    (hzero : centeredXiEEP alpha = 0) :
    bilateralThetaPositiveState alpha x =
      ![
        2 * centeredThetaMode alpha x,
        2 * centeredThetaMode alpha x,
        centeredThetaMode alpha x,
        centeredThetaMode alpha x
      ] := by
  rw [bilateralThetaPositiveState,
    bilateralThetaCAPState_eq_diagonal_of_centeredXi_eq_zero
      laws alpha hintegrable x hzero]
  funext index
  fin_cases index <;>
    simp [capPositiveEmbeddingComplex] <;> ring

/-- A seam closed at one cut is closed at every cut. -/
theorem lowerMode_eq_upperMode_all_of_one
    {alpha : ℂ}
    (hintegrable : CenteredThetaMellinIntegrable alpha)
    {x₀ : ℝ}
    (hclosed :
      centeredThetaMode alpha x₀ =
        centeredThetaUpperMode alpha x₀) :
    ∀ x : ℝ,
      centeredThetaMode alpha x =
        centeredThetaUpperMode alpha x := by
  have hzero : centeredThetaMellinTransform alpha = 0 :=
    (lowerMode_eq_upperMode_iff_mellin_eq_zero
      hintegrable x₀).mp hclosed
  intro x
  exact
    (lowerMode_eq_upperMode_iff_mellin_eq_zero
      hintegrable x).mpr hzero

/-! ## Why the local CAP matrix is not yet the global scale generator -/

/--
A nonzero closed seam `(u,u)` cannot be an eigenmode of the fixed local CAP
companion substitution for any spectral parameter.  The first channel would
force `alpha = 1`, while the second would then force `5u = 0`.

Thus the positive local CAP matrix supplies the metric and finite routing,
but the centered spectral generator must also include the logarithmic-scale
differential evolution.  This prevents the local symmetry theorem from being
mistaken for the still-required global theta/CAP self-adjointness theorem.
-/
theorem no_localCAPCompanionPencil_on_nonzero_diagonal
    (alpha amplitude : ℂ)
    (hamplitude : amplitude ≠ 0) :
    capCompanionSubstitutionComplex.mulVec
          ![amplitude, amplitude] +
        alpha • ![amplitude, amplitude] ≠ 0 := by
  intro heq
  have hfirst := congrFun heq 0
  have hsecond := congrFun heq 1
  simp [capCompanionSubstitutionComplex] at hfirst hsecond
  have hfactor : (alpha - 1) * amplitude = 0 := by
    linear_combination hfirst
  have halpha : alpha = 1 := by
    rcases mul_eq_zero.mp hfactor with hzero | hzero
    · exact sub_eq_zero.mp hzero
    · exact (hamplitude hzero).elim
  rw [halpha] at hsecond
  have hfive : (5 : ℂ) * amplitude = 0 := by
    linear_combination hsecond
  have hfiveNe : (5 : ℂ) ≠ 0 := by norm_num
  exact hamplitude
    ((mul_eq_zero.mp hfive).resolve_left hfiveNe)

end

end NativeBilateralThetaCAPSeam
end AnalyticEEP
end HatHull
end EEPRH
