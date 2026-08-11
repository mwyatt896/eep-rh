import EEPRH.AnalyticEEP.NativeProfileFaithfulHatThetaSynthesis

/-!
# Profile-faithful Hat scale-memory colligation

This file upgrades the existing finite occurrence scale-memory construction
to the full continuous theta/CAP profile carrier.  One legal PF-normalized
Hat refinement is an isometry `W_n`; its Hilbert adjoint is the canonical
coarsening `P_n`.  Consequently `W_n P_n` is the orthogonal visible
projection and `I - W_n P_n` is the authenticated scale-detail channel.

The two complementary channels define the fixed colligation

`(visible,memory) ↦ (Q visible + D memory, D visible - Q memory)`.

It is involutive and exactly preserves the positive direct-sum energy.  The
construction is parameter independent and occurs before any theta parameter,
Xi zero, graph-admission, critical-line, or RH statement.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeProfileFaithfulHatThetaScaleMemoryColligation

open NativeProfileFaithfulHatThetaSynthesis

noncomputable section

/-- Parent profile carrier for one primitive Hat refinement. -/
abbrev ThetaProfileParentHilbert (depth : ℕ) :=
  ThetaProfileHatHilbert depth

/-- Refined full-profile Hat occurrence carrier. -/
abbrev ThetaProfileOccurrenceHilbert (depth : ℕ) :=
  ThetaProfileHatHilbert depth.succ

/-- `W_n`: the primitive profile-faithful Hat refinement. -/
def thetaProfileOccurrenceW
    (depth : ℕ) :
    ThetaProfileParentHilbert depth →ₗᵢ[ℂ]
      ThetaProfileOccurrenceHilbert depth :=
  thetaProfileHatRefineIsometry depth

/-- Continuous-linear form of the primitive lift. -/
def thetaProfileOccurrenceWCLM
    (depth : ℕ) :
    ThetaProfileParentHilbert depth →L[ℂ]
      ThetaProfileOccurrenceHilbert depth :=
  (thetaProfileOccurrenceW depth).toContinuousLinearMap

/-- `P_n`: the Hilbert-adjoint coarsening of one primitive refinement. -/
def thetaProfileOccurrenceP
    (depth : ℕ) :
    ThetaProfileOccurrenceHilbert depth →L[ℂ]
      ThetaProfileParentHilbert depth :=
  ContinuousLinearMap.adjoint (thetaProfileOccurrenceWCLM depth)

/-- Exact left inverse `P_n W_n = I`. -/
@[simp]
theorem thetaProfileOccurrenceP_W
    (depth : ℕ)
    (state : ThetaProfileParentHilbert depth) :
    thetaProfileOccurrenceP depth
        (thetaProfileOccurrenceW depth state) = state := by
  change
    (ContinuousLinearMap.adjoint
          (thetaProfileOccurrenceW depth).toContinuousLinearMap ∘L
        (thetaProfileOccurrenceW depth).toContinuousLinearMap) state = state
  rw [(thetaProfileOccurrenceW depth).adjoint_comp_self]
  rfl

/-- Primitive profile refinement preserves norm. -/
theorem norm_thetaProfileOccurrenceW
    (depth : ℕ)
    (state : ThetaProfileParentHilbert depth) :
    ‖thetaProfileOccurrenceW depth state‖ = ‖state‖ :=
  (thetaProfileOccurrenceW depth).norm_map state

/-- Adjoint coarsening is contractive. -/
theorem norm_thetaProfileOccurrenceP_le
    (depth : ℕ)
    (state : ThetaProfileOccurrenceHilbert depth) :
    ‖thetaProfileOccurrenceP depth state‖ ≤ ‖state‖ := by
  calc
    ‖thetaProfileOccurrenceP depth state‖ ≤
        ‖thetaProfileOccurrenceP depth‖ * ‖state‖ :=
      (thetaProfileOccurrenceP depth).le_opNorm state
    _ = ‖thetaProfileOccurrenceWCLM depth‖ * ‖state‖ := by
      unfold thetaProfileOccurrenceP
      rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ 1 * ‖state‖ := by
      exact mul_le_mul_of_nonneg_right
        (thetaProfileOccurrenceW depth).norm_toContinuousLinearMap_le
        (norm_nonneg state)
    _ = ‖state‖ := one_mul _

/-- Orthogonal projection onto the visible legal-refinement range. -/
def thetaProfileOccurrenceVisible
    (depth : ℕ) :
    ThetaProfileOccurrenceHilbert depth →L[ℂ]
      ThetaProfileOccurrenceHilbert depth :=
  (thetaProfileOccurrenceWCLM depth).comp
    (thetaProfileOccurrenceP depth)

/-- Authenticated full-profile detail complementary to the visible range. -/
def thetaProfileOccurrenceDetail
    (depth : ℕ)
    (state : ThetaProfileOccurrenceHilbert depth) :
    ThetaProfileOccurrenceHilbert depth :=
  state - thetaProfileOccurrenceVisible depth state

/-- Visible plus detail reconstruct the complete profile occurrence. -/
theorem thetaProfileOccurrence_visible_add_detail
    (depth : ℕ)
    (state : ThetaProfileOccurrenceHilbert depth) :
    thetaProfileOccurrenceVisible depth state +
        thetaProfileOccurrenceDetail depth state = state := by
  unfold thetaProfileOccurrenceDetail
  abel

/-- The visible projection is idempotent. -/
theorem thetaProfileOccurrenceVisible_idempotent
    (depth : ℕ)
    (state : ThetaProfileOccurrenceHilbert depth) :
    thetaProfileOccurrenceVisible depth
        (thetaProfileOccurrenceVisible depth state) =
      thetaProfileOccurrenceVisible depth state := by
  simp [thetaProfileOccurrenceVisible,
    thetaProfileOccurrenceWCLM]

/-- Visible projection kills authenticated detail. -/
theorem thetaProfileOccurrenceVisible_detail
    (depth : ℕ)
    (state : ThetaProfileOccurrenceHilbert depth) :
    thetaProfileOccurrenceVisible depth
        (thetaProfileOccurrenceDetail depth state) = 0 := by
  simp [thetaProfileOccurrenceDetail, map_sub,
    thetaProfileOccurrenceVisible_idempotent]

/-- Detail kills the visible range. -/
theorem thetaProfileOccurrenceDetail_visible
    (depth : ℕ)
    (state : ThetaProfileOccurrenceHilbert depth) :
    thetaProfileOccurrenceDetail depth
        (thetaProfileOccurrenceVisible depth state) = 0 := by
  simp [thetaProfileOccurrenceDetail,
    thetaProfileOccurrenceVisible_idempotent]

/-- The detail projection is idempotent. -/
theorem thetaProfileOccurrenceDetail_idempotent
    (depth : ℕ)
    (state : ThetaProfileOccurrenceHilbert depth) :
    thetaProfileOccurrenceDetail depth
        (thetaProfileOccurrenceDetail depth state) =
      thetaProfileOccurrenceDetail depth state := by
  unfold thetaProfileOccurrenceDetail
  rw [map_sub, thetaProfileOccurrenceVisible_idempotent]
  simp

/-- The authenticated detail operation is additive. -/
theorem thetaProfileOccurrenceDetail_add
    (depth : ℕ)
    (left right : ThetaProfileOccurrenceHilbert depth) :
    thetaProfileOccurrenceDetail depth (left + right) =
      thetaProfileOccurrenceDetail depth left +
        thetaProfileOccurrenceDetail depth right := by
  unfold thetaProfileOccurrenceDetail
  rw [map_add]
  abel

/-- The authenticated detail operation preserves subtraction. -/
theorem thetaProfileOccurrenceDetail_sub
    (depth : ℕ)
    (left right : ThetaProfileOccurrenceHilbert depth) :
    thetaProfileOccurrenceDetail depth (left - right) =
      thetaProfileOccurrenceDetail depth left -
        thetaProfileOccurrenceDetail depth right := by
  unfold thetaProfileOccurrenceDetail
  rw [map_sub]
  abel

/-- Parent coarsening kills every authenticated full-profile detail. -/
@[simp]
theorem thetaProfileOccurrenceP_detail
    (depth : ℕ)
    (state : ThetaProfileOccurrenceHilbert depth) :
    thetaProfileOccurrenceP depth
        (thetaProfileOccurrenceDetail depth state) = 0 := by
  unfold thetaProfileOccurrenceDetail thetaProfileOccurrenceVisible
  rw [map_sub, ContinuousLinearMap.comp_apply]
  change
    thetaProfileOccurrenceP depth state -
      thetaProfileOccurrenceP depth
        (thetaProfileOccurrenceW depth
          (thetaProfileOccurrenceP depth state)) = 0
  rw [thetaProfileOccurrenceP_W]
  simp

/-- A profile with zero parent coarsening is entirely scale detail. -/
theorem thetaProfileOccurrenceDetail_eq_self_of_P_eq_zero
    (depth : ℕ)
    (state : ThetaProfileOccurrenceHilbert depth)
    (hstate : thetaProfileOccurrenceP depth state = 0) :
    thetaProfileOccurrenceDetail depth state = state := by
  unfold thetaProfileOccurrenceDetail thetaProfileOccurrenceVisible
  rw [ContinuousLinearMap.comp_apply, hstate]
  simp

/-- A profile with zero parent coarsening has no visible component. -/
theorem thetaProfileOccurrenceVisible_eq_zero_of_P_eq_zero
    (depth : ℕ)
    (state : ThetaProfileOccurrenceHilbert depth)
    (hstate : thetaProfileOccurrenceP depth state = 0) :
    thetaProfileOccurrenceVisible depth state = 0 := by
  unfold thetaProfileOccurrenceVisible
  rw [ContinuousLinearMap.comp_apply, hstate]
  simp

/-- Visible profile and detail profile are orthogonal. -/
theorem thetaProfileOccurrence_visible_orthogonal_detail
    (depth : ℕ)
    (state : ThetaProfileOccurrenceHilbert depth) :
    inner ℂ
        (thetaProfileOccurrenceVisible depth state)
        (thetaProfileOccurrenceDetail depth state) = 0 := by
  unfold thetaProfileOccurrenceVisible thetaProfileOccurrenceDetail
  rw [ContinuousLinearMap.comp_apply, inner_sub_right]
  have hadjoint :
      inner ℂ
          (thetaProfileOccurrenceWCLM depth
            (thetaProfileOccurrenceP depth state)) state =
        inner ℂ
          (thetaProfileOccurrenceP depth state)
          (thetaProfileOccurrenceP depth state) := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hadjoint]
  have hisometry :=
    (thetaProfileOccurrenceW depth).inner_map_map
      (thetaProfileOccurrenceP depth state)
      (thetaProfileOccurrenceP depth state)
  change
    inner ℂ
        (thetaProfileOccurrenceP depth state)
        (thetaProfileOccurrenceP depth state) -
      inner ℂ
        (thetaProfileOccurrenceW depth
          (thetaProfileOccurrenceP depth state))
        (thetaProfileOccurrenceW depth
          (thetaProfileOccurrenceP depth state)) = 0
  rw [hisometry]
  exact sub_self _

/-- Cross orthogonality of visible data and independent detail data. -/
theorem thetaProfileOccurrence_visible_orthogonal_detail_cross
    (depth : ℕ)
    (left right : ThetaProfileOccurrenceHilbert depth) :
    inner ℂ
        (thetaProfileOccurrenceVisible depth left)
        (thetaProfileOccurrenceDetail depth right) = 0 := by
  unfold thetaProfileOccurrenceVisible thetaProfileOccurrenceDetail
  rw [ContinuousLinearMap.comp_apply, inner_sub_right]
  have hadjoint :
      inner ℂ
          (thetaProfileOccurrenceWCLM depth
            (thetaProfileOccurrenceP depth left)) right =
        inner ℂ
          (thetaProfileOccurrenceP depth left)
          (thetaProfileOccurrenceP depth right) := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hadjoint]
  have hisometry :=
    (thetaProfileOccurrenceW depth).inner_map_map
      (thetaProfileOccurrenceP depth left)
      (thetaProfileOccurrenceP depth right)
  change
    inner ℂ
        (thetaProfileOccurrenceP depth left)
        (thetaProfileOccurrenceP depth right) -
      inner ℂ
        (thetaProfileOccurrenceW depth
          (thetaProfileOccurrenceP depth left))
        (thetaProfileOccurrenceW depth
          (thetaProfileOccurrenceP depth right)) = 0
  rw [hisometry]
  exact sub_self _

/-- Opposite cross orthogonality. -/
theorem thetaProfileOccurrence_detail_orthogonal_visible_cross
    (depth : ℕ)
    (left right : ThetaProfileOccurrenceHilbert depth) :
    inner ℂ
        (thetaProfileOccurrenceDetail depth left)
        (thetaProfileOccurrenceVisible depth right) = 0 := by
  rw [← inner_conj_symm]
  rw [thetaProfileOccurrence_visible_orthogonal_detail_cross]
  simp

/-- Exact Pythagorean profile ledger. -/
theorem thetaProfileOccurrence_energy
    (depth : ℕ)
    (state : ThetaProfileOccurrenceHilbert depth) :
    ‖state‖ ^ 2 =
      ‖thetaProfileOccurrenceVisible depth state‖ ^ 2 +
      ‖thetaProfileOccurrenceDetail depth state‖ ^ 2 := by
  calc
    ‖state‖ ^ 2 =
        ‖thetaProfileOccurrenceVisible depth state +
          thetaProfileOccurrenceDetail depth state‖ ^ 2 := by
      rw [thetaProfileOccurrence_visible_add_detail]
    _ =
        ‖thetaProfileOccurrenceVisible depth state‖ ^ 2 +
          ‖thetaProfileOccurrenceDetail depth state‖ ^ 2 := by
      simpa only [pow_two] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (thetaProfileOccurrenceVisible depth state)
          (thetaProfileOccurrenceDetail depth state)
          (thetaProfileOccurrence_visible_orthogonal_detail depth state)

/-! ## The fixed positive profile-memory colligation -/

structure ThetaProfileScaleMemoryState (depth : ℕ) where
  visible : ThetaProfileOccurrenceHilbert depth
  memory : ThetaProfileOccurrenceHilbert depth

namespace ThetaProfileScaleMemoryState

variable {depth : ℕ}

instance : Zero (ThetaProfileScaleMemoryState depth) := ⟨⟨0, 0⟩⟩

@[ext]
theorem ext
    {left right : ThetaProfileScaleMemoryState depth}
    (hvisible : left.visible = right.visible)
    (hmemory : left.memory = right.memory) :
    left = right := by
  cases left
  cases right
  simp_all

/-- Positive direct-sum energy. -/
def energy (state : ThetaProfileScaleMemoryState depth) : ℝ :=
  ‖state.visible‖ ^ 2 + ‖state.memory‖ ^ 2

end ThetaProfileScaleMemoryState

/-- Fixed profile-faithful Hat scale-memory colligation. -/
def thetaProfileScaleMemoryColligation
    (depth : ℕ)
    (state : ThetaProfileScaleMemoryState depth) :
    ThetaProfileScaleMemoryState depth where
  visible :=
    thetaProfileOccurrenceVisible depth state.visible +
      thetaProfileOccurrenceDetail depth state.memory
  memory :=
    thetaProfileOccurrenceDetail depth state.visible -
      thetaProfileOccurrenceVisible depth state.memory

/-- The profile-memory colligation is an involution. -/
theorem thetaProfileScaleMemoryColligation_involutive
    (depth : ℕ)
    (state : ThetaProfileScaleMemoryState depth) :
    thetaProfileScaleMemoryColligation depth
        (thetaProfileScaleMemoryColligation depth state) = state := by
  apply ThetaProfileScaleMemoryState.ext
  · simp [thetaProfileScaleMemoryColligation, map_add, map_sub,
      thetaProfileOccurrenceDetail_add,
      thetaProfileOccurrenceDetail_sub,
      thetaProfileOccurrenceVisible_idempotent,
      thetaProfileOccurrenceVisible_detail,
      thetaProfileOccurrenceDetail_visible,
      thetaProfileOccurrenceDetail_idempotent]
    exact thetaProfileOccurrence_visible_add_detail depth state.visible
  · simp [thetaProfileScaleMemoryColligation, map_add, map_sub,
      thetaProfileOccurrenceDetail_add,
      thetaProfileOccurrenceDetail_sub,
      thetaProfileOccurrenceVisible_idempotent,
      thetaProfileOccurrenceVisible_detail,
      thetaProfileOccurrenceDetail_visible,
      thetaProfileOccurrenceDetail_idempotent]
    simpa [add_comm] using
      thetaProfileOccurrence_visible_add_detail depth state.memory

/-- The visible projection fixes every coherent legal refinement. -/
@[simp]
theorem thetaProfileOccurrenceVisible_refined
    (depth : ℕ)
    (state : ThetaProfileParentHilbert depth) :
    thetaProfileOccurrenceVisible depth
        (thetaProfileOccurrenceW depth state) =
      thetaProfileOccurrenceW depth state := by
  unfold thetaProfileOccurrenceVisible
  rw [ContinuousLinearMap.comp_apply, thetaProfileOccurrenceP_W]
  rfl

/-- A coherent legal refinement contains no new scale-detail energy. -/
@[simp]
theorem thetaProfileOccurrenceDetail_refined
    (depth : ℕ)
    (state : ThetaProfileParentHilbert depth) :
    thetaProfileOccurrenceDetail depth
        (thetaProfileOccurrenceW depth state) = 0 := by
  unfold thetaProfileOccurrenceDetail thetaProfileOccurrenceVisible
  rw [ContinuousLinearMap.comp_apply, thetaProfileOccurrenceP_W]
  change
    thetaProfileOccurrenceW depth state -
      thetaProfileOccurrenceW depth state = 0
  simp

/-- The coherent profile tower with empty memory is a fixed point of the
scale-memory colligation.  Hence coherent refinement alone cannot absorb an
affine theta source; the source must enter through an authenticated detail
port. -/
theorem thetaProfileScaleMemoryColligation_refined_emptyMemory
    (depth : ℕ)
    (state : ThetaProfileParentHilbert depth) :
    thetaProfileScaleMemoryColligation depth
        ⟨thetaProfileOccurrenceW depth state, 0⟩ =
      ⟨thetaProfileOccurrenceW depth state, 0⟩ := by
  apply ThetaProfileScaleMemoryState.ext
  · change
      thetaProfileOccurrenceVisible depth
          (thetaProfileOccurrenceW depth state) +
        thetaProfileOccurrenceDetail depth 0 =
      thetaProfileOccurrenceW depth state
    rw [thetaProfileOccurrenceVisible_refined]
    simp [thetaProfileOccurrenceDetail]
  · change
      thetaProfileOccurrenceDetail depth
          (thetaProfileOccurrenceW depth state) -
        thetaProfileOccurrenceVisible depth 0 = 0
    rw [thetaProfileOccurrenceDetail_refined]
    simp

/-- The corrected open-system wiring: a genuine incidence detail enters as
memory and is transferred losslessly into the visible occurrence carrier.
No spectral parameter or Xi predicate occurs in this identity. -/
theorem thetaProfileScaleMemoryColligation_routes_detail
    (depth : ℕ)
    (parent : ThetaProfileParentHilbert depth)
    (seed : ThetaProfileOccurrenceHilbert depth) :
    thetaProfileScaleMemoryColligation depth
        ⟨thetaProfileOccurrenceW depth parent,
          thetaProfileOccurrenceDetail depth seed⟩ =
      ⟨thetaProfileOccurrenceW depth parent +
          thetaProfileOccurrenceDetail depth seed,
        0⟩ := by
  apply ThetaProfileScaleMemoryState.ext
  · change
      thetaProfileOccurrenceVisible depth
          (thetaProfileOccurrenceW depth parent) +
        thetaProfileOccurrenceDetail depth
          (thetaProfileOccurrenceDetail depth seed) = _
    rw [thetaProfileOccurrenceVisible_refined]
    rw [thetaProfileOccurrenceDetail_idempotent]
  · change
      thetaProfileOccurrenceDetail depth
          (thetaProfileOccurrenceW depth parent) -
        thetaProfileOccurrenceVisible depth
          (thetaProfileOccurrenceDetail depth seed) = 0
    rw [thetaProfileOccurrenceDetail_refined,
      thetaProfileOccurrenceVisible_detail]
    simp

/-- Exact positive losslessness of the full-profile colligation. -/
theorem thetaProfileScaleMemoryColligation_energy
    (depth : ℕ)
    (state : ThetaProfileScaleMemoryState depth) :
    ThetaProfileScaleMemoryState.energy
        (thetaProfileScaleMemoryColligation depth state) =
      ThetaProfileScaleMemoryState.energy state := by
  have hvisMem :
      inner ℂ
          (thetaProfileOccurrenceVisible depth state.visible)
          (thetaProfileOccurrenceDetail depth state.memory) = 0 :=
    thetaProfileOccurrence_visible_orthogonal_detail_cross
      depth state.visible state.memory
  have hdetVis :
      inner ℂ
          (thetaProfileOccurrenceDetail depth state.visible)
          (thetaProfileOccurrenceVisible depth state.memory) = 0 :=
    thetaProfileOccurrence_detail_orthogonal_visible_cross
      depth state.visible state.memory
  have hfirst :
      ‖thetaProfileOccurrenceVisible depth state.visible +
          thetaProfileOccurrenceDetail depth state.memory‖ ^ 2 =
        ‖thetaProfileOccurrenceVisible depth state.visible‖ ^ 2 +
          ‖thetaProfileOccurrenceDetail depth state.memory‖ ^ 2 := by
    simpa only [pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (thetaProfileOccurrenceVisible depth state.visible)
        (thetaProfileOccurrenceDetail depth state.memory)
        hvisMem
  have hsecond :
      ‖thetaProfileOccurrenceDetail depth state.visible -
          thetaProfileOccurrenceVisible depth state.memory‖ ^ 2 =
        ‖thetaProfileOccurrenceDetail depth state.visible‖ ^ 2 +
          ‖thetaProfileOccurrenceVisible depth state.memory‖ ^ 2 := by
    have hneg :
        inner ℂ
            (thetaProfileOccurrenceDetail depth state.visible)
            (-thetaProfileOccurrenceVisible depth state.memory) = 0 := by
      rw [inner_neg_right, hdetVis]
      simp
    rw [sub_eq_add_neg]
    simpa only [pow_two, norm_neg] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (thetaProfileOccurrenceDetail depth state.visible)
        (-thetaProfileOccurrenceVisible depth state.memory)
        hneg
  have hvis :
      ‖state.visible‖ ^ 2 =
        ‖thetaProfileOccurrenceVisible depth state.visible‖ ^ 2 +
          ‖thetaProfileOccurrenceDetail depth state.visible‖ ^ 2 :=
    thetaProfileOccurrence_energy depth state.visible
  have hmem :
      ‖state.memory‖ ^ 2 =
        ‖thetaProfileOccurrenceVisible depth state.memory‖ ^ 2 +
          ‖thetaProfileOccurrenceDetail depth state.memory‖ ^ 2 :=
    thetaProfileOccurrence_energy depth state.memory
  unfold ThetaProfileScaleMemoryState.energy
  change
    ‖thetaProfileOccurrenceVisible depth state.visible +
        thetaProfileOccurrenceDetail depth state.memory‖ ^ 2 +
      ‖thetaProfileOccurrenceDetail depth state.visible -
        thetaProfileOccurrenceVisible depth state.memory‖ ^ 2 =
      ‖state.visible‖ ^ 2 + ‖state.memory‖ ^ 2
  rw [hfirst, hsecond]
  calc
    ‖thetaProfileOccurrenceVisible depth state.visible‖ ^ 2 +
          ‖thetaProfileOccurrenceDetail depth state.memory‖ ^ 2 +
        (‖thetaProfileOccurrenceDetail depth state.visible‖ ^ 2 +
          ‖thetaProfileOccurrenceVisible depth state.memory‖ ^ 2) =
      (‖thetaProfileOccurrenceVisible depth state.visible‖ ^ 2 +
          ‖thetaProfileOccurrenceDetail depth state.visible‖ ^ 2) +
        (‖thetaProfileOccurrenceVisible depth state.memory‖ ^ 2 +
          ‖thetaProfileOccurrenceDetail depth state.memory‖ ^ 2) := by
        ring
    _ = ‖state.visible‖ ^ 2 + ‖state.memory‖ ^ 2 := by
      rw [← hvis, ← hmem]

end

end NativeProfileFaithfulHatThetaScaleMemoryColligation
end AnalyticEEP
end HatHull
end EEPRH
