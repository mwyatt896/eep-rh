import EEPRH.HatHull.CAPFWindowRenewalPolynomial
import EEPRH.HatHull.CAPWindowGraphPrimitive
import EEPRH.HatHull.CAPWindowVolumeEquations
import EEPRH.HatHull.CAPInternalWindowRotation

/-!
# Perron normalization of the `F⁰` first-return graph

The oriented CAP occurrence graph has a canonical positive weight supplied
by the published metatile-frequency eigenvector.  Dividing each incoming
edge mass by the target mass turns backward occurrence steps into a finite
Markov kernel.

This file begins the exact convergence side of the `F⁰` renewal argument.
No probabilistic recurrence or infinite-series conclusion is asserted until
the normalized kernel and its escape bound have been proved.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowRenewalMarkov

open scoped BigOperators
open MetaTile
open CAPInternalWindowIFS
open CAPSourceDisplacementTable
open CAPWindowVolumeEquations
open CAPInternalWindowRotation
open CAPWindowPrimitivity
open CAPWindowGraphPrimitive
open CAPFWindowFirstReturn
open CAPDensityAlgebra
open CAPControlPointSource
open AnalyticEEP.NativeHatFrequencyModule

noncomputable section

/-- Positive frequency weight of one oriented CAP class. -/
def renewalStateWeight
    (state : CAPWindowClass) : ℝ :=
  capMetatileFrequencyReal state.1

theorem renewalStateWeight_pos
    (state : CAPWindowClass) :
    0 < renewalStateWeight state := by
  rcases state with ⟨kind, orientation⟩
  cases kind <;>
    simp [renewalStateWeight,
      capMetatileFrequencyReal_H,
      capMetatileFrequencyReal_T,
      capMetatileFrequencyReal_P,
      capMetatileFrequencyReal_F] <;>
    nlinarith [capPhiReal_pos, capPhiReal_relation]

/-- Rotating an oriented occurrence edge and then applying the inverse
rotation recovers the original edge. -/
theorem rotateWindowEdge_inverse
    (rotation : Fin 6)
    (edge : CAPWindowEdge) :
    rotateWindowEdge (inverseOrientation rotation)
        (rotateWindowEdge rotation edge) =
      edge := by
  rcases edge with ⟨component, slot⟩
  apply Sigma.ext
  · exact rotateWindowClass_inverse rotation component
  · rfl

/-- Rotation is an exact equivalence between the incoming edges of a target
and those of its rotated target. -/
def rotateIncomingEdgeEquiv
    (rotation : Fin 6)
    (target : CAPWindowClass) :
    IncomingEdge target ≃
      IncomingEdge (rotateWindowClass rotation target) where
  toFun edge :=
    ⟨rotateWindowEdge rotation edge.1, by
      rw [edgeTarget_rotateWindowEdge, edge.2]⟩
  invFun edge :=
    ⟨rotateWindowEdge (inverseOrientation rotation) edge.1, by
      rw [edgeTarget_rotateWindowEdge, edge.2,
        rotateWindowClass_inverse]⟩
  left_inv edge := by
    apply Subtype.ext
    exact rotateWindowEdge_inverse rotation edge.1
  right_inv edge := by
    apply Subtype.ext
    have hinverse :
        inverseOrientation (inverseOrientation rotation) =
          rotation := by
      apply Fin.ext
      simp [inverseOrientation]
      omega
    simpa [hinverse] using
      rotateWindowEdge_inverse
        (inverseOrientation rotation) edge.1

/-- Rotating an edge preserves the metatile kind of its source. -/
@[simp] theorem renewalStateWeight_rotateWindowEdge_source
    (rotation : Fin 6)
    (edge : CAPWindowEdge) :
    renewalStateWeight
        (edgeSource (rotateWindowEdge rotation edge)) =
      renewalStateWeight (edgeSource edge) :=
  rfl

/-- Incoming Perron mass is invariant under the canonical sixfold target
rotation. -/
theorem incomingWeightSum_rotate
    (rotation : Fin 6)
    (target : CAPWindowClass) :
    (∑ edge : IncomingEdge target,
        renewalStateWeight (edgeSource edge.1)) =
      ∑ edge :
          IncomingEdge (rotateWindowClass rotation target),
        renewalStateWeight (edgeSource edge.1) := by
  exact
    Fintype.sum_equiv
      (rotateIncomingEdgeEquiv rotation target)
      (fun edge : IncomingEdge target =>
        renewalStateWeight (edgeSource edge.1))
      (fun edge :
          IncomingEdge (rotateWindowClass rotation target) =>
        renewalStateWeight (edgeSource edge.1))
      (fun edge => by
        exact
          (renewalStateWeight_rotateWindowEdge_source
            rotation edge.1).symm)

/-- Every target orientation of a fixed metatile kind has the same incoming
Perron mass. -/
theorem incomingWeightSum_orientation_independent
    (kind : MetaTile)
    (left right : Fin 6) :
    (∑ edge : IncomingEdge (kind, left),
        renewalStateWeight (edgeSource edge.1)) =
      ∑ edge : IncomingEdge (kind, right),
        renewalStateWeight (edgeSource edge.1) := by
  let rotation : Fin 6 :=
    addOrientation right (inverseOrientation left)
  have hrotate :
      rotateWindowClass rotation (kind, left) =
        (kind, right) := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp [rotation, rotateWindowClass,
        addOrientation, inverseOrientation]
      omega
  have hsum :=
    incomingWeightSum_rotate rotation (kind, left)
  rw [hrotate] at hsum
  exact hsum

/-- The orientation aggregation of a kind-independent state weight is six
times that weight. -/
theorem kindMass_renewalStateWeight
    (kind : MetaTile) :
    kindMass renewalStateWeight kind =
      6 * capMetatileFrequencyReal kind := by
  simp [kindMass, renewalStateWeight]

/-- The four-state incidence action commutes with the common orientation
multiplicity. -/
theorem incidenceMassAction_kindMass_renewalStateWeight
    (kind : MetaTile) :
    incidenceMassAction
        (kindMass renewalStateWeight) kind =
      6 *
        incidenceMassAction
          capMetatileFrequencyReal kind := by
  cases kind <;>
    simp [incidenceMassAction,
      kindMass_renewalStateWeight] <;> ring

/--
The twenty-four oriented occurrence equations refine the four-state
frequency eigen-equation without an orientation-aggregation factor.
-/
theorem incomingWeightSum_eigen
    (target : CAPWindowClass) :
    (∑ edge : IncomingEdge target,
        renewalStateWeight (edgeSource edge.1)) =
      AnalyticEEP.etaReal ^ 2 *
        renewalStateWeight target := by
  rcases target with ⟨kind, orientation⟩
  let incomingMass : Fin 6 → ℝ :=
    fun targetOrientation =>
      ∑ edge : IncomingEdge (kind, targetOrientation),
        renewalStateWeight (edgeSource edge.1)
  have hconstant :
      ∀ targetOrientation : Fin 6,
        incomingMass targetOrientation =
          incomingMass orientation := by
    intro targetOrientation
    exact
      incomingWeightSum_orientation_independent
        kind targetOrientation orientation
  have htotal :
      (∑ targetOrientation : Fin 6,
          incomingMass targetOrientation) =
        incidenceMassAction
          (kindMass renewalStateWeight) kind := by
    exact
      sum_incoming_source_mass_eq_incidenceMassAction
        renewalStateWeight kind
  have hleft :
      (∑ targetOrientation : Fin 6,
          incomingMass targetOrientation) =
        6 * incomingMass orientation := by
    calc
      (∑ targetOrientation : Fin 6,
          incomingMass targetOrientation) =
          ∑ _targetOrientation : Fin 6,
            incomingMass orientation := by
        apply Finset.sum_congr rfl
        intro targetOrientation _
        exact hconstant targetOrientation
      _ = 6 * incomingMass orientation := by
        simp
  have heigen :=
    capMetatileFrequencyReal_eigen kind
  have hright :
      incidenceMassAction
          (kindMass renewalStateWeight) kind =
        6 *
          (AnalyticEEP.etaReal ^ 2 *
            capMetatileFrequencyReal kind) := by
    rw [
      incidenceMassAction_kindMass_renewalStateWeight,
      heigen]
  have hscaled :
      6 * incomingMass orientation =
        6 *
          (AnalyticEEP.etaReal ^ 2 *
            capMetatileFrequencyReal kind) := by
    rw [← hleft, htotal, hright]
  change
    incomingMass orientation =
      AnalyticEEP.etaReal ^ 2 *
        capMetatileFrequencyReal kind
  linarith

/--
Equivalently, contraction-squared times the incoming weight is the target
weight.  This is the normalization identity needed for a Markov kernel.
-/
theorem renewalStateWeight_equation
    (target : CAPWindowClass) :
    renewalStateWeight target =
      etaConjReal ^ 2 *
        ∑ edge : IncomingEdge target,
          renewalStateWeight (edgeSource edge.1) := by
  rw [incomingWeightSum_eigen]
  have hproduct :
      etaConjReal ^ 2 *
          AnalyticEEP.etaReal ^ 2 = 1 := by
    calc
      etaConjReal ^ 2 *
          AnalyticEEP.etaReal ^ 2 =
          (etaConjReal *
            AnalyticEEP.etaReal) ^ 2 := by
        ring
      _ = 1 := by
        rw [mul_comm, etaReal_mul_etaConjReal]
        norm_num
  rw [← mul_assoc, hproduct, one_mul]

/-! ## The exact stochastic backward kernel -/

/--
Probability of choosing one incoming occurrence when traversing the
occurrence graph backwards from `target`.

The common factor is the internal planar contraction squared.  The ratio of
Perron state weights is the usual Doob/Perron normalization.
-/
def backwardKernel
    (target : CAPWindowClass)
    (edge : IncomingEdge target) : ℝ :=
  etaConjReal ^ 2 *
    renewalStateWeight (edgeSource edge.1) /
      renewalStateWeight target

theorem backwardKernel_pos
    (target : CAPWindowClass)
    (edge : IncomingEdge target) :
    0 < backwardKernel target edge := by
  exact div_pos
    (mul_pos (sq_pos_of_pos etaConjReal_pos)
      (renewalStateWeight_pos (edgeSource edge.1)))
    (renewalStateWeight_pos target)

theorem backwardKernel_nonneg
    (target : CAPWindowClass)
    (edge : IncomingEdge target) :
    0 ≤ backwardKernel target edge :=
  (backwardKernel_pos target edge).le

/-- The backward occurrence weights at every oriented target sum exactly to
one. -/
theorem sum_backwardKernel_eq_one
    (target : CAPWindowClass) :
    (∑ edge : IncomingEdge target,
        backwardKernel target edge) = 1 := by
  rw [show
      (∑ edge : IncomingEdge target,
          backwardKernel target edge) =
        (etaConjReal ^ 2 *
            ∑ edge : IncomingEdge target,
              renewalStateWeight (edgeSource edge.1)) /
          renewalStateWeight target by
    calc
      (∑ edge : IncomingEdge target,
          backwardKernel target edge) =
          (∑ edge : IncomingEdge target,
              etaConjReal ^ 2 *
                renewalStateWeight (edgeSource edge.1)) /
            renewalStateWeight target := by
        rw [Finset.sum_div]
        rfl
      _ =
          (etaConjReal ^ 2 *
              ∑ edge : IncomingEdge target,
                renewalStateWeight (edgeSource edge.1)) /
            renewalStateWeight target := by
        rw [Finset.mul_sum]]
  rw [← renewalStateWeight_equation]
  exact
    div_self
      (ne_of_gt (renewalStateWeight_pos target))

theorem backwardKernel_le_one
    (target : CAPWindowClass)
    (edge : IncomingEdge target) :
    backwardKernel target edge ≤ 1 := by
  calc
    backwardKernel target edge ≤
        ∑ candidate : IncomingEdge target,
          backwardKernel target candidate := by
      exact
        Finset.single_le_sum
          (fun candidate _ =>
            backwardKernel_nonneg target candidate)
          (Finset.mem_univ edge)
    _ = 1 := sum_backwardKernel_eq_one target

/-! ## Exact route probabilities and a uniform return block -/

/--
Backward probability of a typed forward occurrence path.  Products are
written in forward order, which is immaterial over `ℝ`; probabilistically the
path is traversed from its target back to its source.
-/
def reversePathProbability :
    {source target : CAPWindowClass} →
      CAPWindowPath source target → ℝ
  | _, _, .nil _ => 1
  | _, _, .cons edge tail =>
      backwardKernel (edgeTarget edge) ⟨edge, rfl⟩ *
        reversePathProbability tail

/--
Perron telescoping: the probability of one reverse path depends only on its
length and endpoints.
-/
theorem reversePathProbability_eq
    {source target : CAPWindowClass}
    (path : CAPWindowPath source target) :
    reversePathProbability path =
      (etaConjReal ^ 2) ^ path.length *
        renewalStateWeight source /
          renewalStateWeight target := by
  induction path with
  | nil state =>
      simp [reversePathProbability,
        renewalStateWeight_pos state |>.ne']
  | @cons edge target tail inductionHypothesis =>
      rw [reversePathProbability, inductionHypothesis]
      change
        (etaConjReal ^ 2 *
              renewalStateWeight (edgeSource edge) /
            renewalStateWeight (edgeTarget edge)) *
            ((etaConjReal ^ 2) ^ tail.length *
                renewalStateWeight (edgeTarget edge) /
              renewalStateWeight target) =
          (etaConjReal ^ 2) ^ (tail.length + 1) *
              renewalStateWeight (edgeSource edge) /
            renewalStateWeight target
      have hmiddle :
          renewalStateWeight (edgeTarget edge) ≠ 0 :=
        ne_of_gt
          (renewalStateWeight_pos (edgeTarget edge))
      have htarget :
          renewalStateWeight target ≠ 0 :=
        ne_of_gt (renewalStateWeight_pos target)
      field_simp
      rw [pow_succ']
      ring

theorem reversePathProbability_nonneg
    {source target : CAPWindowClass}
    (path : CAPWindowPath source target) :
    0 ≤ reversePathProbability path := by
  induction path with
  | nil state =>
      simp [reversePathProbability]
  | cons edge tail inductionHypothesis =>
      exact
        mul_nonneg
          (backwardKernel_nonneg
            (edgeTarget edge) ⟨edge, rfl⟩)
          inductionHypothesis

theorem reversePathProbability_le_one
    {source target : CAPWindowClass}
    (path : CAPWindowPath source target) :
    reversePathProbability path ≤ 1 := by
  induction path with
  | nil state =>
      simp [reversePathProbability]
  | cons edge tail inductionHypothesis =>
      exact
        mul_le_one₀
          (backwardKernel_le_one
            (edgeTarget edge) ⟨edge, rfl⟩)
          (reversePathProbability_nonneg tail)
          inductionHypothesis

/-- Every oriented state weight is at most one. -/
theorem renewalStateWeight_le_one
    (state : CAPWindowClass) :
    renewalStateWeight state ≤ 1 := by
  rcases state with ⟨kind, orientation⟩
  cases kind <;>
    simp [renewalStateWeight,
      capMetatileFrequencyReal_H,
      capMetatileFrequencyReal_T,
      capMetatileFrequencyReal_P,
      capMetatileFrequencyReal_F] <;>
    nlinarith [capPhiReal_pos, capPhiReal_relation]

/-- A state-independent positive lower bound for one authenticated
twelve-step reverse route into `F⁰`. -/
def uniformTwelveStepReturnLowerBound : ℝ :=
  (etaConjReal ^ 2) ^ 12 *
    renewalStateWeight f0WindowClass

theorem uniformTwelveStepReturnLowerBound_pos :
    0 < uniformTwelveStepReturnLowerBound := by
  exact mul_pos
    (pow_pos (sq_pos_of_pos etaConjReal_pos) 12)
    (renewalStateWeight_pos f0WindowClass)

theorem uniformTwelveStepReturnLowerBound_nonneg :
    0 ≤ uniformTwelveStepReturnLowerBound :=
  uniformTwelveStepReturnLowerBound_pos.le

/--
From every current target there is an authenticated reverse route of exactly
twelve steps into `F⁰`, and that route has probability at least one common
strictly positive constant.
-/
theorem exists_uniform_twelve_step_return_route
    (target : CAPWindowClass) :
    ∃ path : CAPWindowPath f0WindowClass target,
      path.length = 12 ∧
        uniformTwelveStepReturnLowerBound ≤
          reversePathProbability path := by
  let path :=
    primitiveWindowPath f0WindowClass target
  refine ⟨path, primitiveWindowPath_length _ _, ?_⟩
  rw [reversePathProbability_eq,
    primitiveWindowPath_length]
  have hratio :
      renewalStateWeight f0WindowClass ≤
        renewalStateWeight f0WindowClass /
          renewalStateWeight target := by
    rw [le_div_iff₀ (renewalStateWeight_pos target)]
    exact
      mul_le_of_le_one_right
        (renewalStateWeight_pos f0WindowClass).le
        (renewalStateWeight_le_one target)
  unfold uniformTwelveStepReturnLowerBound
  rw [mul_div_assoc]
  exact
    mul_le_mul_of_nonneg_left hratio
      (pow_nonneg (sq_nonneg etaConjReal) 12)

theorem uniformTwelveStepReturnLowerBound_le_one :
    uniformTwelveStepReturnLowerBound ≤ 1 := by
  obtain ⟨path, pathLength, hlower⟩ :=
    exists_uniform_twelve_step_return_route
      f0WindowClass
  exact hlower.trans
    (reversePathProbability_le_one path)

/-- Complementary escape factor for one twelve-step block. -/
def twelveStepEscapeFactor : ℝ :=
  1 - uniformTwelveStepReturnLowerBound

theorem twelveStepEscapeFactor_nonneg :
    0 ≤ twelveStepEscapeFactor := by
  unfold twelveStepEscapeFactor
  linarith [uniformTwelveStepReturnLowerBound_le_one]

theorem twelveStepEscapeFactor_lt_one :
    twelveStepEscapeFactor < 1 := by
  unfold twelveStepEscapeFactor
  linarith [uniformTwelveStepReturnLowerBound_pos]

/--
The exact geometric escape envelope associated with successive twelve-step
blocks tends to zero.

Connecting a concrete first-return tail to this envelope requires only the
finite-path probability decomposition; the contraction constant itself is
now unconditional.
-/
theorem tendsto_twelveStepEscapeFactor_pow_zero :
    Filter.Tendsto
      (fun blocks : ℕ =>
        twelveStepEscapeFactor ^ blocks)
      Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one
    twelveStepEscapeFactor_nonneg
    twelveStepEscapeFactor_lt_one

end

end CAPFWindowRenewalMarkov
end HatHull
end EEPRH
