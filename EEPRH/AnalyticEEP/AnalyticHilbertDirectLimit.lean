import EEPRH.AnalyticEEP.AnalyticDirectLimit
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Linear direct system underlying the analytic Hat completion

This module equips the same PF-normalized cylinder tower with its algebraic
direct-system structure.  It is the first step toward transporting the
native linear and Hilbert operations to the completed analytic carrier.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

noncomputable section

/-- The `n`th nonempty native Hat `L²` cylinder. -/
abbrev AnalyticTowerObject (level : ℕ) :=
  CylinderL2 level.succ

/-- Iterated PF refinement from hierarchy level `source` to `target`. -/
def analyticTowerMap
    {source target : ℕ}
    (h : source ≤ target) :
    AnalyticTowerObject source →ₗ[ℝ]
      AnalyticTowerObject target :=
  Nat.leRecOn h
    (fun {level} previous =>
      (towerRefineL2 level).comp previous)
    LinearMap.id

@[simp]
theorem analyticTowerMap_refl
    (level : ℕ) :
    analyticTowerMap (le_refl level) =
      LinearMap.id := by
  unfold analyticTowerMap
  rw [Nat.leRecOn_self]

theorem analyticTowerMap_succ
    {source target : ℕ}
    (h : source ≤ target) :
    analyticTowerMap (Nat.le.step h) =
      (towerRefineL2 target).comp
        (analyticTowerMap h) := by
  unfold analyticTowerMap
  rw [Nat.leRecOn_succ h]

/-- Iterated PF refinement composes exactly across intermediate levels. -/
theorem analyticTowerMap_comp
    {source middle target : ℕ}
    (hsm : source ≤ middle)
    (hmt : middle ≤ target) :
    (analyticTowerMap hmt).comp
        (analyticTowerMap hsm) =
      analyticTowerMap (hsm.trans hmt) := by
  induction target, hmt using Nat.le_induction with
  | base =>
      simp
  | succ target hmt ih =>
      rw [analyticTowerMap_succ hmt]
      rw [analyticTowerMap_succ (hsm.trans hmt)]
      rw [LinearMap.comp_assoc, ih]

/-- The iterated PF refinement preserves the native Hilbert norm. -/
theorem norm_analyticTowerMap
    {source target : ℕ}
    (h : source ≤ target)
    (state : AnalyticTowerObject source) :
    ‖analyticTowerMap h state‖ = ‖state‖ := by
  induction target, h using Nat.le_induction with
  | base =>
      simp
  | succ target h ih =>
      rw [analyticTowerMap_succ h,
        LinearMap.comp_apply,
        norm_towerRefineL2,
        ih]

instance analyticTowerDirectedSystem :
    DirectedSystem AnalyticTowerObject
      (fun {_ _} h => analyticTowerMap h) where
  map_self state := by
    simp
  map_map := by
    intro _ _ _ hsm hmt state
    exact
      LinearMap.congr_fun
        (analyticTowerMap_comp hsm hmt)
        state

/-- Algebraic real-linear direct limit of native Hat cylinders. -/
abbrev AnalyticLinearDirectLimit :=
  DirectLimit
    AnalyticTowerObject
    (fun _ _ h =>
      analyticTowerMap h)

/-- Iterated PF refinement, bundled as a real-linear isometry. -/
def analyticTowerIsometry
    {source target : ℕ}
    (h : source ≤ target) :
    AnalyticTowerObject source →ₗᵢ[ℝ]
      AnalyticTowerObject target :=
  LinearIsometry.mk
    (analyticTowerMap h)
    (norm_analyticTowerMap h)

/--
The intrinsic Hat inner product on the algebraic direct limit.

Two representatives are first moved to a common hierarchy scale by the
direct-limit eliminator.  PF refinement preserves the inner product because
it is a real-linear isometry, so the answer is independent of that scale.
-/
noncomputable def analyticDirectLimitInner :
    AnalyticLinearDirectLimit →
      AnalyticLinearDirectLimit → ℝ :=
  DirectLimit.lift₂
    (fun {_ _} h => analyticTowerMap h)
    (fun {_ _} h => analyticTowerMap h)
    (fun _ left right => inner ℝ left right)
    (fun _ _ h left right =>
      (analyticTowerIsometry h).inner_map_map left right |>.symm)

@[simp]
theorem analyticDirectLimitInner_mk
    (level : ℕ)
    (left right : AnalyticTowerObject level) :
    analyticDirectLimitInner
        (⟦⟨level, left⟩⟧ :
          AnalyticLinearDirectLimit)
        (⟦⟨level, right⟩⟧ :
          AnalyticLinearDirectLimit) =
      inner ℝ left right :=
  by
    exact
      DirectLimit.lift₂_def
        (fun {_ _} h => analyticTowerMap h)
        (fun {_ _} h => analyticTowerMap h)
        (fun _ left right => inner ℝ left right)
        (fun _ _ h left right =>
          (analyticTowerIsometry h).inner_map_map
            left right |>.symm)
        level left right

@[simp]
theorem analyticDirectLimitInner_of
    (level : ℕ)
    (left right : AnalyticTowerObject level) :
    analyticDirectLimitInner
        (DirectLimit.Module.of
          ℝ ℕ AnalyticTowerObject
          (fun _ _ h => analyticTowerMap h)
          level left)
        (DirectLimit.Module.of
          ℝ ℕ AnalyticTowerObject
          (fun _ _ h => analyticTowerMap h)
          level right) =
      inner ℝ left right := by
  rw [DirectLimit.Module.of_apply,
    DirectLimit.Module.of_apply,
    analyticDirectLimitInner_mk]

/--
Positive-definite real inner-product core carried by the native Hat
direct limit.  No ambient complex coordinate system is used here.
-/
noncomputable instance analyticLinearDirectLimitInnerProductCore :
    InnerProductSpace.Core ℝ
      AnalyticLinearDirectLimit where
  inner := analyticDirectLimitInner
  conj_inner_symm := by
    intro left right
    induction left, right using DirectLimit.induction₂ with
    | _ level left right =>
        simp only [analyticDirectLimitInner_mk,
          RCLike.conj_to_real]
        exact real_inner_comm left right
  re_inner_nonneg := by
    intro state
    induction state using DirectLimit.induction with
    | _ level state =>
        simpa only [analyticDirectLimitInner_mk,
          RCLike.re_to_real] using
          (show 0 ≤ inner ℝ state state from
            real_inner_self_nonneg)
  add_left := by
    intro left middle right
    induction left, middle, right using
      DirectLimit.induction₃ with
    | _ level left middle right =>
        simp only [DirectLimit.add_def,
          analyticDirectLimitInner_mk]
        exact inner_add_left left middle right
  smul_left := by
    intro left right scalar
    induction left, right using DirectLimit.induction₂ with
    | _ level left right =>
        simp only [DirectLimit.smul_def,
          analyticDirectLimitInner_mk,
          RCLike.conj_to_real]
        exact real_inner_smul_left left right scalar
  definite := by
    intro state
    induction state using DirectLimit.induction with
    | _ level state =>
        intro hzero
        have hstate :
            state = 0 := by
          apply
            (inner_self_eq_zero
              (𝕜 := ℝ)
              (E := AnalyticTowerObject level)).mp
          simpa only [analyticDirectLimitInner_mk] using hzero
        subst state
        exact
          (DirectLimit.zero_def level).symm

/-- Norm generated by the positive native Hat direct-limit pairing. -/
noncomputable instance analyticLinearDirectLimitNormedAddCommGroup :
    NormedAddCommGroup AnalyticLinearDirectLimit :=
  InnerProductSpace.Core.toNormedAddCommGroup
    (𝕜 := ℝ)

/-- The algebraic Hat direct limit is a genuine real inner-product space. -/
noncomputable instance analyticLinearDirectLimitInnerProductSpace :
    InnerProductSpace ℝ AnalyticLinearDirectLimit :=
  InnerProductSpace.ofCore _

/-- The canonical real-linear map from a finite Hat scale to the limit. -/
def cylinderToAnalyticLinearLimit
    (level : ℕ) :
    AnalyticTowerObject level →ₗ[ℝ]
      AnalyticLinearDirectLimit :=
  DirectLimit.Module.of
    ℝ ℕ AnalyticTowerObject
    (fun _ _ h => analyticTowerMap h)
    level

@[simp]
theorem cylinderToAnalyticLinearLimit_inner
    (level : ℕ)
    (left right : AnalyticTowerObject level) :
    inner ℝ
        (cylinderToAnalyticLinearLimit level left)
        (cylinderToAnalyticLinearLimit level right) =
      inner ℝ left right :=
  analyticDirectLimitInner_of level left right

/-- Every finite Hat cylinder embeds linearly and isometrically. -/
def cylinderToAnalyticLinearLimitIsometry
    (level : ℕ) :
    AnalyticTowerObject level →ₗᵢ[ℝ]
      AnalyticLinearDirectLimit :=
  LinearMap.isometryOfInner
    (cylinderToAnalyticLinearLimit level)
    (cylinderToAnalyticLinearLimit_inner level)

/--
Completed native analytic EEP carrier with transported addition, scalar
multiplication, norm, and inner product.
-/
abbrev AnalyticHilbertCompletion :=
  UniformSpace.Completion AnalyticLinearDirectLimit

/-- Canonical linear-isometric inclusion into the completed carrier. -/
def analyticLinearLimitToCompletion :
    AnalyticLinearDirectLimit →ₗᵢ[ℝ]
      AnalyticHilbertCompletion :=
  UniformSpace.Completion.toComplₗᵢ

/-- Every finite legal Hat scale embeds linearly and isometrically. -/
def cylinderToAnalyticHilbertCompletion
    (level : ℕ) :
    AnalyticTowerObject level →ₗᵢ[ℝ]
      AnalyticHilbertCompletion :=
  analyticLinearLimitToCompletion.comp
    (cylinderToAnalyticLinearLimitIsometry level)

/-- The algebraic direct limit is dense in its Hilbert completion. -/
theorem analyticLinearLimit_dense_in_hilbertCompletion :
    DenseRange
      (analyticLinearLimitToCompletion :
        AnalyticLinearDirectLimit →
          AnalyticHilbertCompletion) :=
  by
    change
      DenseRange
        (UniformSpace.Completion.coe' :
          AnalyticLinearDirectLimit →
            AnalyticHilbertCompletion)
    exact UniformSpace.Completion.denseRange_coe

/--
The algebraic and metric direct limits identify the same finite Hat
cylinders.  This is the arbitrary-depth compatibility needed by the
direct-limit eliminator.
-/
theorem cylinderToAnalyticLimit_analyticTowerMap
    {source target : ℕ}
    (h : source ≤ target)
    (state : AnalyticTowerObject source) :
    cylinderToAnalyticLimit target
        (analyticTowerMap h state) =
      cylinderToAnalyticLimit source state := by
  induction target, h using Nat.le_induction with
  | base =>
      rw [analyticTowerMap_refl]
      rfl
  | succ target h ih =>
      rw [analyticTowerMap_succ h,
        LinearMap.comp_apply]
      change
        cylinderToAnalyticLimit target.succ
            (cylinderTowerMap target
              (analyticTowerMap h state)) =
          cylinderToAnalyticLimit source state
      rw [show
          cylinderToAnalyticLimit target.succ
                (cylinderTowerMap target
                  (analyticTowerMap h state)) =
              cylinderToAnalyticLimit target
                (analyticTowerMap h state) by
            exact
              congrFun
                (cylinderToAnalyticLimit_refine target)
                (analyticTowerMap h state)]
      exact ih

/-- Canonical comparison from the algebraic to the metric direct limit. -/
def analyticLinearLimitToMetricLimit :
    AnalyticLinearDirectLimit →
      AnalyticInductiveLimit :=
  DirectLimit.lift
    (fun {_ _} h => analyticTowerMap h)
    (fun level state =>
      cylinderToAnalyticLimit level state)
    (fun _ _ h state =>
      (cylinderToAnalyticLimit_analyticTowerMap
        h state).symm)

@[simp]
theorem analyticLinearLimitToMetricLimit_of
    (level : ℕ)
    (state : AnalyticTowerObject level) :
    analyticLinearLimitToMetricLimit
        (DirectLimit.Module.of
          ℝ ℕ AnalyticTowerObject
          (fun _ _ h => analyticTowerMap h)
          level state) =
      cylinderToAnalyticLimit level state := by
  rw [DirectLimit.Module.of_apply]
  rfl

/-- The comparison of the two native direct-limit models is an isometry. -/
theorem analyticLinearLimitToMetricLimit_isometry :
    Isometry analyticLinearLimitToMetricLimit := by
  apply Isometry.of_dist_eq
  intro left right
  induction left, right using DirectLimit.induction₂ with
  | _ level left right =>
      change
        dist
            (cylinderToAnalyticLimit level left)
            (cylinderToAnalyticLimit level right) =
          dist
            (DirectLimit.Module.of
              ℝ ℕ AnalyticTowerObject
              (fun _ _ h => analyticTowerMap h)
              level left)
            (DirectLimit.Module.of
              ℝ ℕ AnalyticTowerObject
              (fun _ _ h => analyticTowerMap h)
              level right)
      rw [
        (cylinderToAnalyticLimit_isometry level).dist_eq]
      exact
        ((cylinderToAnalyticLinearLimitIsometry
          level).isometry.dist_eq left right).symm

/-- Every metric direct-limit point has a finite algebraic representative. -/
theorem analyticLinearLimitToMetricLimit_surjective :
    Function.Surjective
      analyticLinearLimitToMetricLimit := by
  intro state
  rcases Quotient.exists_rep state with
    ⟨⟨level, state⟩, rfl⟩
  refine
    ⟨DirectLimit.Module.of
        ℝ ℕ AnalyticTowerObject
        (fun _ _ h => analyticTowerMap h)
        level state, ?_⟩
  rfl

/-- Isometric equivalence of the algebraic and metric Hat direct limits. -/
noncomputable def analyticLinearMetricIsometryEquiv :
    AnalyticLinearDirectLimit ≃ᵢ
      AnalyticInductiveLimit :=
  IsometryEquiv.mk
    (Equiv.ofBijective
      analyticLinearLimitToMetricLimit
      ⟨analyticLinearLimitToMetricLimit_isometry.injective,
        analyticLinearLimitToMetricLimit_surjective⟩)
    analyticLinearLimitToMetricLimit_isometry

/-- Uniform equivalence underlying the canonical direct-limit comparison. -/
noncomputable def analyticLinearMetricUniformEquiv :
    AnalyticLinearDirectLimit ≃ᵤ
      AnalyticInductiveLimit where
  toEquiv :=
    analyticLinearMetricIsometryEquiv.toEquiv
  uniformContinuous_toFun :=
    analyticLinearMetricIsometryEquiv.isometry.uniformContinuous
  uniformContinuous_invFun :=
    analyticLinearMetricIsometryEquiv.symm.isometry.uniformContinuous

/--
The Hilbert completion is canonically uniformly equivalent to the earlier
metric completion; no second analytic state space has been introduced.
-/
noncomputable def analyticHilbertMetricCompletionEquiv :
    AnalyticHilbertCompletion ≃ᵤ
      AnalyticCompletion :=
  UniformSpace.Completion.mapEquiv
    analyticLinearMetricUniformEquiv

/-- The completed native analytic carrier is complete. -/
example : CompleteSpace AnalyticHilbertCompletion :=
  inferInstance

end

end AnalyticEEP
end HatHull
end EEPRH
