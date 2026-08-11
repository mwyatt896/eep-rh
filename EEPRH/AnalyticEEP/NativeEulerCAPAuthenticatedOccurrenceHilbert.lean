import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedOccurrenceEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hilbert realization of the authenticated Euler--CAP occurrence carrier

The positive `A₂` energy on the genuine CAP coefficient ring is realized
inside a six-coordinate Euclidean space.  Every labelled child occurrence is
first returned to its parent orientation and then weighted by the reciprocal
square root of the number of children of that parent.

This produces an explicit real Hilbert isometry from the five-role parent
carrier to the full five-by-twenty-two occurrence carrier.  Its Hilbert
adjoint is the canonical conditional expectation.  Consequently the
occurrence carrier splits orthogonally into a visible/coarse component and a
detail/seam component, with an exact positive Pythagorean ledger.

No Euler parameter, Xi zero, critical-line condition, weighted passivity
premise, or deficit-defined square root occurs in this construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPAuthenticatedOccurrenceHilbert

open scoped BigOperators RealInnerProductSpace
open MetaTile
open CAPSourceDisplacementTable
open NativeEulerCAPAuthenticatedOccurrenceEnergy
open NativeEulerCAPAuthenticatedRoleOccurrenceRouting
open NativeEulerCAPFiniteColligation
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPTileFirst
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## A concrete Euclidean realization of the native `A₂` energy -/

/-- Six real coordinates for a nested sixth-root coefficient.  Each
two-coordinate `A₂` sector `(x,y)` is embedded as `(x,y,x+y)`. -/
def xiPhaseIntegralCoordinates
    (coefficient : AP.XiCoeff PhaseScalar) : Fin 6 → ℝ :=
  ![
    phaseRe coefficient.re,
    phaseRe coefficient.im,
    phaseRe coefficient.re + phaseRe coefficient.im,
    phaseIm coefficient.re,
    phaseIm coefficient.im,
    phaseIm coefficient.re + phaseIm coefficient.im
  ]

/-- Euclidean coefficient carrier for the positive CAP energy. -/
abbrev XiPhasePositiveHilbert :=
  EuclideanSpace ℝ (Fin 6)

/-- Embed one native coefficient into its positive Euclidean carrier. -/
def xiPhasePositiveEmbedding
    (coefficient : AP.XiCoeff PhaseScalar) :
    XiPhasePositiveHilbert :=
  WithLp.toLp 2 (xiPhaseIntegralCoordinates coefficient)

/-- The positive coordinate realization retains all four real coordinates
of the nested sixth-root coefficient. -/
theorem xiPhasePositiveEmbedding_injective :
    Function.Injective xiPhasePositiveEmbedding := by
  intro left right heq
  have hcoordinates :
      xiPhaseIntegralCoordinates left =
        xiPhaseIntegralCoordinates right :=
    congrArg WithLp.ofLp heq
  apply QuadraticAlgebra.ext
  · rw [eq_phaseMk_coordinates left.re,
      eq_phaseMk_coordinates right.re]
    congr 1
    · exact congrFun hcoordinates 0
    · exact congrFun hcoordinates 3
  · rw [eq_phaseMk_coordinates left.im,
      eq_phaseMk_coordinates right.im]
    congr 1
    · exact congrFun hcoordinates 1
    · exact congrFun hcoordinates 4

/-- Nonzero native coefficients have strictly positive Euclidean energy. -/
theorem norm_xiPhasePositiveEmbedding_pos
    {coefficient : AP.XiCoeff PhaseScalar}
    (hcoefficient : coefficient ≠ 0) :
    0 < ‖xiPhasePositiveEmbedding coefficient‖ := by
  apply norm_pos_iff.mpr
  intro hzero
  apply hcoefficient
  apply xiPhasePositiveEmbedding_injective
  rw [hzero]
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [xiPhasePositiveEmbedding, xiPhaseIntegralCoordinates]

/-- The Euclidean squared norm is exactly twice the native `A₂` energy. -/
theorem norm_xiPhasePositiveEmbedding_sq
    (coefficient : AP.XiCoeff PhaseScalar) :
    ‖xiPhasePositiveEmbedding coefficient‖ ^ 2 =
      2 * xiPhaseEnergy coefficient := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [xiPhasePositiveEmbedding, xiPhaseIntegralCoordinates,
    xiPhaseEnergy, Fin.sum_univ_six]
  ring

/-! ## The authenticated five-role finite Hilbert carriers -/

/-- One parent face for one of the five nonlinear Euler roles. -/
abbrev AuthenticatedEulerParentIndex :=
  EulerCAPCellKind × MetaTile

/-- One labelled child occurrence for one nonlinear Euler role. -/
abbrev AuthenticatedEulerOccurrenceIndex :=
  EulerCAPCellKind × CAPOccurrence

/-- Five-role parent-face Hilbert carrier. -/
abbrev AuthenticatedEulerParentHilbert :=
  PiLp 2
    (fun _ : AuthenticatedEulerParentIndex =>
      XiPhasePositiveHilbert)

/-- Five-role labelled-occurrence Hilbert carrier. -/
abbrev AuthenticatedEulerOccurrenceHilbert :=
  PiLp 2
    (fun _ : AuthenticatedEulerOccurrenceIndex =>
      XiPhasePositiveHilbert)

/-- Reciprocal square-root PF weight of one authenticated child slot. -/
def authenticatedOccurrenceWeight
    (occurrence : CAPOccurrence) : ℝ :=
  Real.sqrt
    (Fintype.card (ChildSlot occurrence.1) : ℝ)⁻¹

/-- Its square is the canonical reciprocal child-count weight. -/
theorem authenticatedOccurrenceWeight_sq
    (occurrence : CAPOccurrence) :
    authenticatedOccurrenceWeight occurrence ^ 2 =
      (Fintype.card (ChildSlot occurrence.1) : ℝ)⁻¹ := by
  unfold authenticatedOccurrenceWeight
  apply Real.sq_sqrt
  positivity

/-- Linear replication of every parent value to all of its genuine child
slots with canonical positive normalization. -/
def authenticatedOccurrenceWLinear :
    AuthenticatedEulerParentHilbert →ₗ[ℝ]
      AuthenticatedEulerOccurrenceHilbert where
  toFun state :=
    WithLp.toLp 2 fun index =>
      authenticatedOccurrenceWeight index.2 •
        state (index.1, index.2.1)
  map_add' left right := by
    apply PiLp.ext
    intro index
    exact smul_add _ _ _
  map_smul' scalar state := by
    apply PiLp.ext
    intro index
    change
      authenticatedOccurrenceWeight index.2 •
          (scalar • state (index.1, index.2.1)) =
        scalar •
          (authenticatedOccurrenceWeight index.2 •
            state (index.1, index.2.1))
    exact
      smul_comm (authenticatedOccurrenceWeight index.2)
        scalar (state (index.1, index.2.1))

set_option maxHeartbeats 1000000 in
/-- The authenticated normalized occurrence replication preserves norm. -/
theorem norm_authenticatedOccurrenceWLinear
    (state : AuthenticatedEulerParentHilbert) :
    ‖authenticatedOccurrenceWLinear state‖ = ‖state‖ := by
  have hsquare :
      ‖authenticatedOccurrenceWLinear state‖ ^ 2 =
        ‖state‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro kind _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro parent _
    calc
      (∑ slot : ChildSlot parent,
          ‖authenticatedOccurrenceWLinear state
              (kind, ⟨parent, slot⟩)‖ ^ 2) =
        ∑ slot : ChildSlot parent,
          (Fintype.card (ChildSlot parent) : ℝ)⁻¹ *
            ‖state (kind, parent)‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro slot _
          change
            ‖authenticatedOccurrenceWeight ⟨parent, slot⟩ •
                state (kind, parent)‖ ^ 2 =
              (Fintype.card (ChildSlot parent) : ℝ)⁻¹ *
                ‖state (kind, parent)‖ ^ 2
          have hweight :
              0 ≤ authenticatedOccurrenceWeight ⟨parent, slot⟩ :=
            Real.sqrt_nonneg _
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg hweight, mul_pow,
            authenticatedOccurrenceWeight_sq]
      _ = ‖state (kind, parent)‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ]
        simp only [nsmul_eq_mul]
        have hcard :
            (Fintype.card (ChildSlot parent) : ℝ) ≠ 0 := by
          exact_mod_cast
            (Nat.ne_of_gt
              (NativeEulerCAPOccurrencePorts.childSlot_card_pos parent))
        field_simp
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare) with h | h
  · exact h
  · nlinarith [norm_nonneg
        (authenticatedOccurrenceWLinear state), norm_nonneg state]

/-- The authenticated occurrence lift as a real-linear Hilbert isometry. -/
def authenticatedOccurrenceW :
    AuthenticatedEulerParentHilbert →ₗᵢ[ℝ]
      AuthenticatedEulerOccurrenceHilbert :=
  LinearIsometry.mk authenticatedOccurrenceWLinear
    norm_authenticatedOccurrenceWLinear

/-- Continuous-linear form of the occurrence isometry. -/
def authenticatedOccurrenceWCLM :
    AuthenticatedEulerParentHilbert →L[ℝ]
      AuthenticatedEulerOccurrenceHilbert :=
  authenticatedOccurrenceW.toContinuousLinearMap

/-- Canonical conditional expectation/coarsening. -/
def authenticatedOccurrenceP :
    AuthenticatedEulerOccurrenceHilbert →L[ℝ]
      AuthenticatedEulerParentHilbert :=
  ContinuousLinearMap.adjoint authenticatedOccurrenceWCLM

/-- Coordinate formula for the authenticated conditional expectation.  Each
parent receives the reciprocal-square-root weighted sum of its actual child
slots; no occurrence label is discarded before this sum is formed. -/
theorem authenticatedOccurrenceP_eq_explicit
    (state : AuthenticatedEulerOccurrenceHilbert) :
    authenticatedOccurrenceP state =
      WithLp.toLp 2 (fun index =>
        ∑ slot : ChildSlot index.2,
          authenticatedOccurrenceWeight ⟨index.2, slot⟩ •
            state (index.1, ⟨index.2, slot⟩)) := by
  apply ext_inner_right ℝ
  intro test
  unfold authenticatedOccurrenceP
  rw [ContinuousLinearMap.adjoint_inner_left]
  rw [PiLp.inner_apply, PiLp.inner_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro kind _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro parent _
  simp [authenticatedOccurrenceWCLM, authenticatedOccurrenceW,
    authenticatedOccurrenceWLinear, sum_inner,
    inner_smul_left, inner_smul_right]

/-- Coarsening a normalized legal occurrence replication recovers the
parent state exactly. -/
@[simp]
theorem authenticatedOccurrenceP_W
    (state : AuthenticatedEulerParentHilbert) :
    authenticatedOccurrenceP (authenticatedOccurrenceW state) = state := by
  change
    (ContinuousLinearMap.adjoint
          authenticatedOccurrenceW.toContinuousLinearMap ∘L
        authenticatedOccurrenceW.toContinuousLinearMap) state = state
  rw [authenticatedOccurrenceW.adjoint_comp_self]
  rfl

/-- Orthogonal projection onto the visible legal-occurrence range. -/
def authenticatedOccurrenceVisibleProjection :
    AuthenticatedEulerOccurrenceHilbert →L[ℝ]
      AuthenticatedEulerOccurrenceHilbert :=
  authenticatedOccurrenceWCLM.comp authenticatedOccurrenceP

/-- The incidence detail forgotten by conditional expectation. -/
def authenticatedOccurrenceDetail
    (state : AuthenticatedEulerOccurrenceHilbert) :
    AuthenticatedEulerOccurrenceHilbert :=
  state - authenticatedOccurrenceVisibleProjection state

/-- Visible and detail channels reconstruct the complete occurrence state. -/
theorem authenticatedOccurrence_visible_add_detail
    (state : AuthenticatedEulerOccurrenceHilbert) :
    authenticatedOccurrenceVisibleProjection state +
        authenticatedOccurrenceDetail state = state := by
  unfold authenticatedOccurrenceDetail
  abel

/-- Conditional expectation is unchanged by the visible projection. -/
@[simp]
theorem authenticatedOccurrenceP_visibleProjection
    (state : AuthenticatedEulerOccurrenceHilbert) :
    authenticatedOccurrenceP
        (authenticatedOccurrenceVisibleProjection state) =
      authenticatedOccurrenceP state := by
  unfold authenticatedOccurrenceVisibleProjection
  rw [ContinuousLinearMap.comp_apply]
  exact authenticatedOccurrenceP_W _

/-- The incidence detail belongs to the kernel of conditional expectation. -/
@[simp]
theorem authenticatedOccurrenceP_detail
    (state : AuthenticatedEulerOccurrenceHilbert) :
    authenticatedOccurrenceP
        (authenticatedOccurrenceDetail state) = 0 := by
  unfold authenticatedOccurrenceDetail
  rw [map_sub, authenticatedOccurrenceP_visibleProjection, sub_self]

/-- The visible occurrence channel is orthogonal to its detail channel. -/
theorem authenticatedOccurrence_visible_orthogonal_detail
    (state : AuthenticatedEulerOccurrenceHilbert) :
    inner ℝ
        (authenticatedOccurrenceVisibleProjection state)
        (authenticatedOccurrenceDetail state) = 0 := by
  unfold authenticatedOccurrenceVisibleProjection
    authenticatedOccurrenceDetail
  rw [ContinuousLinearMap.comp_apply, inner_sub_right]
  have hadjoint :
      inner ℝ
          (authenticatedOccurrenceWCLM
            (authenticatedOccurrenceP state)) state =
        inner ℝ
          (authenticatedOccurrenceP state)
          (authenticatedOccurrenceP state) := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hadjoint]
  have hisometry :=
    authenticatedOccurrenceW.inner_map_map
      (authenticatedOccurrenceP state)
      (authenticatedOccurrenceP state)
  change
    inner ℝ
        (authenticatedOccurrenceP state)
        (authenticatedOccurrenceP state) -
      inner ℝ
        (authenticatedOccurrenceW
          (authenticatedOccurrenceP state))
        (authenticatedOccurrenceW
          (authenticatedOccurrenceP state)) = 0
  rw [hisometry]
  exact sub_self _

/-- Every legal replicated parent is orthogonal to every incidence detail. -/
theorem authenticatedOccurrence_range_orthogonal_detail
    (parent : AuthenticatedEulerParentHilbert)
    (state : AuthenticatedEulerOccurrenceHilbert) :
    inner ℝ
        (authenticatedOccurrenceW parent)
        (authenticatedOccurrenceDetail state) = 0 := by
  change
    inner ℝ
        (authenticatedOccurrenceWCLM parent)
        (authenticatedOccurrenceDetail state) = 0
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change
    inner ℝ parent
      (authenticatedOccurrenceP
        (authenticatedOccurrenceDetail state)) = 0
  rw [authenticatedOccurrenceP_detail, inner_zero_right]

/-- Adding an incidence detail to a legal occurrence lift gives an exact
positive energy decomposition. -/
theorem authenticatedOccurrence_W_add_detail_energy
    (parent : AuthenticatedEulerParentHilbert)
    (state : AuthenticatedEulerOccurrenceHilbert) :
    ‖authenticatedOccurrenceW parent +
        authenticatedOccurrenceDetail state‖ ^ 2 =
      ‖parent‖ ^ 2 +
        ‖authenticatedOccurrenceDetail state‖ ^ 2 := by
  calc
    ‖authenticatedOccurrenceW parent +
        authenticatedOccurrenceDetail state‖ ^ 2 =
      ‖authenticatedOccurrenceW parent‖ ^ 2 +
        ‖authenticatedOccurrenceDetail state‖ ^ 2 := by
      simpa only [pow_two] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (authenticatedOccurrenceW parent)
          (authenticatedOccurrenceDetail state)
          (authenticatedOccurrence_range_orthogonal_detail parent state)
    _ = ‖parent‖ ^ 2 +
        ‖authenticatedOccurrenceDetail state‖ ^ 2 := by
      rw [authenticatedOccurrenceW.norm_map]

set_option maxHeartbeats 800000 in
/-- Exact positive Pythagorean ledger on the authenticated occurrence
carrier. -/
theorem authenticatedOccurrence_energy
    (state : AuthenticatedEulerOccurrenceHilbert) :
    ‖state‖ ^ 2 =
      ‖authenticatedOccurrenceVisibleProjection state‖ ^ 2 +
        ‖authenticatedOccurrenceDetail state‖ ^ 2 := by
  calc
    ‖state‖ ^ 2 =
        ‖authenticatedOccurrenceVisibleProjection state +
          authenticatedOccurrenceDetail state‖ ^ 2 := by
      rw [authenticatedOccurrence_visible_add_detail]
    _ =
        ‖authenticatedOccurrenceVisibleProjection state‖ ^ 2 +
          ‖authenticatedOccurrenceDetail state‖ ^ 2 := by
      simpa only [pow_two] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (authenticatedOccurrenceVisibleProjection state)
          (authenticatedOccurrenceDetail state)
          (authenticatedOccurrence_visible_orthogonal_detail state)

/-! ## Exact serialization of the native CAP coefficient ports -/

/-- Return one oriented child coefficient to its parent frame. -/
def undoAuthenticatedOccurrenceOrientation
    (occurrence : CAPOccurrence)
    (coefficient : AP.XiCoeff PhaseScalar) :
    AP.XiCoeff PhaseScalar :=
  (AP.xi : AP.XiCoeff PhaseScalar) ^
      (6 - occurrence.orientation.1) * coefficient

/-- Undoing an authenticated orientation preserves the native energy. -/
theorem xiPhaseEnergy_undoAuthenticatedOccurrenceOrientation
    (occurrence : CAPOccurrence)
    (coefficient : AP.XiCoeff PhaseScalar) :
    xiPhaseEnergy
        (undoAuthenticatedOccurrenceOrientation occurrence coefficient) =
      xiPhaseEnergy coefficient := by
  exact xiPhaseEnergy_xi_pow_mul
    (6 - occurrence.orientation.1) coefficient

/-- The authenticated inverse orientation cancels the phase attached by the
published occurrence lift. -/
theorem undoAuthenticatedOccurrenceOrientation_oriented
    (current : CAPFacePort PhaseScalar)
    (occurrence : CAPOccurrence) :
    undoAuthenticatedOccurrenceOrientation occurrence
        (orientedOccurrenceLift current occurrence) =
      current
        (CAPAPFaceSubstitution.metaTileFace occurrence.parent) := by
  unfold undoAuthenticatedOccurrenceOrientation orientedOccurrenceLift
  rw [← mul_assoc, ← pow_add]
  have hle : occurrence.orientation.1 ≤ 6 :=
    Nat.le_of_lt occurrence.orientation.isLt
  rw [Nat.sub_add_cancel hle, AP.xi_six, one_mul]

/-- Serialize all five parent roles in the positive coefficient Hilbert
chart. -/
def authenticatedEulerParentHilbertState
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    AuthenticatedEulerParentHilbert :=
  WithLp.toLp 2 fun index =>
    xiPhasePositiveEmbedding
      (cells index.1
        (CAPAPFaceSubstitution.metaTileFace index.2))

/-- Serialize all five occurrence roles after undoing the public orientation
and applying the canonical reciprocal-child normalization. -/
def authenticatedEulerOccurrenceHilbertState
    (ports : AuthenticatedEulerRoleOccurrencePorts) :
    AuthenticatedEulerOccurrenceHilbert :=
  WithLp.toLp 2 fun index =>
    authenticatedOccurrenceWeight index.2 •
      xiPhasePositiveEmbedding
        (undoAuthenticatedOccurrenceOrientation index.2
          (ports index.1 index.2))

/-- The parent serialization realizes twice the native parent energy. -/
theorem norm_authenticatedEulerParentHilbertState_sq
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    ‖authenticatedEulerParentHilbertState cells‖ ^ 2 =
      2 * authenticatedEulerRoleParentEnergy cells := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  unfold authenticatedEulerRoleParentEnergy
    authenticatedParentFaceEnergy
  change
    (∑ kind : EulerCAPCellKind,
      ∑ parent : MetaTile,
        ‖xiPhasePositiveEmbedding
          (cells kind
            (CAPAPFaceSubstitution.metaTileFace parent))‖ ^ 2) =
      2 *
        ∑ kind : EulerCAPCellKind,
          ∑ parent : MetaTile,
            xiPhaseEnergy
              (cells kind
                (CAPAPFaceSubstitution.metaTileFace parent))
  simp_rw [norm_xiPhasePositiveEmbedding_sq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro kind _
  rw [Finset.mul_sum]

set_option maxHeartbeats 1000000 in
/-- The occurrence serialization realizes twice the native labelled-port
energy. -/
theorem norm_authenticatedEulerOccurrenceHilbertState_sq
    (ports : AuthenticatedEulerRoleOccurrencePorts) :
    ‖authenticatedEulerOccurrenceHilbertState ports‖ ^ 2 =
      2 * authenticatedEulerRoleOccurrenceEnergy ports := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  unfold authenticatedEulerRoleOccurrenceEnergy
    authenticatedOccurrenceEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro kind _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro occurrence _
  change
    ‖authenticatedOccurrenceWeight occurrence •
        xiPhasePositiveEmbedding
          (undoAuthenticatedOccurrenceOrientation occurrence
            (ports kind occurrence))‖ ^ 2 =
      2 *
        ((Fintype.card (ChildSlot occurrence.1) : ℝ)⁻¹ *
          xiPhaseEnergy (ports kind occurrence))
  have hweight :
      0 ≤ authenticatedOccurrenceWeight occurrence :=
    Real.sqrt_nonneg _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight,
    mul_pow, authenticatedOccurrenceWeight_sq,
    norm_xiPhasePositiveEmbedding_sq,
    xiPhaseEnergy_undoAuthenticatedOccurrenceOrientation]
  ring

/-- The serialized genuine oriented occurrence lift is exactly the Hilbert
isometry `W` applied to the serialized parent state. -/
theorem authenticatedEulerOccurrenceHilbertState_orientedLift
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    authenticatedEulerOccurrenceHilbertState
        (fun kind => orientedOccurrenceLift (cells kind)) =
      authenticatedOccurrenceW
        (authenticatedEulerParentHilbertState cells) := by
  apply PiLp.ext
  intro index
  change
    authenticatedOccurrenceWeight index.2 •
        xiPhasePositiveEmbedding
          (undoAuthenticatedOccurrenceOrientation index.2
            (orientedOccurrenceLift (cells index.1) index.2)) =
      authenticatedOccurrenceWeight index.2 •
        xiPhasePositiveEmbedding
          (cells index.1
            (CAPAPFaceSubstitution.metaTileFace index.2.1))
  rw [undoAuthenticatedOccurrenceOrientation_oriented]
  rfl

/-- Therefore conditional expectation recovers every serialized parent role
of the genuine authenticated occurrence route. -/
theorem authenticatedOccurrenceP_native_orientedLift
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    authenticatedOccurrenceP
        (authenticatedEulerOccurrenceHilbertState
          (fun kind => orientedOccurrenceLift (cells kind))) =
      authenticatedEulerParentHilbertState cells := by
  rw [authenticatedEulerOccurrenceHilbertState_orientedLift]
  exact authenticatedOccurrenceP_W _

/-- The genuine occurrence lift has zero incidence detail after its public
orientation gauge is removed. -/
theorem authenticatedOccurrenceDetail_native_orientedLift
    (cells : EulerCAPCellKind → CAPFacePort PhaseScalar) :
    authenticatedOccurrenceDetail
        (authenticatedEulerOccurrenceHilbertState
          (fun kind => orientedOccurrenceLift (cells kind))) = 0 := by
  rw [authenticatedEulerOccurrenceHilbertState_orientedLift]
  unfold authenticatedOccurrenceDetail
    authenticatedOccurrenceVisibleProjection
  rw [ContinuousLinearMap.comp_apply,
    authenticatedOccurrenceP_W]
  change
    authenticatedOccurrenceWCLM
        (authenticatedEulerParentHilbertState cells) -
      authenticatedOccurrenceWCLM
        (authenticatedEulerParentHilbertState cells) = 0
  exact sub_self _

/-- Applied to the actual nonlinear Euler Fold junction, the authenticated
occurrence route is lossless and has no artificial coordinate detail. -/
theorem finiteEulerCAPJunction_authenticatedHilbertRoute
    (cutoff : ℕ) (s : ℂ) (depth : ℕ) :
    authenticatedOccurrenceP
        (authenticatedEulerOccurrenceHilbertState
          (finiteEulerCAPJunctionOccurrencePortsAt cutoff s depth)) =
        authenticatedEulerParentHilbertState
          (fun kind =>
            finiteEulerCAPJunctionFaceCellAt cutoff s depth kind) ∧
      authenticatedOccurrenceDetail
        (authenticatedEulerOccurrenceHilbertState
          (finiteEulerCAPJunctionOccurrencePortsAt cutoff s depth)) = 0 := by
  constructor
  · exact authenticatedOccurrenceP_native_orientedLift _
  · exact authenticatedOccurrenceDetail_native_orientedLift _

end

end NativeEulerCAPAuthenticatedOccurrenceHilbert
end AnalyticEEP
end HatHull
end EEPRH
