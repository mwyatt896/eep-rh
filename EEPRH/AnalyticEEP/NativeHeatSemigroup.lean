import EEPRH.AnalyticEEP.PFCylinderAdjunction
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The intrinsic one-step Hat heat semigroup

The Perron--Frobenius normalized hierarchy refinement already provides an
isometric coarse channel

`normalizedRefine : CylinderSpace d → RefinedCylinderSpace d`

and its adjoint left inverse

`average : RefinedCylinderSpace d → CylinderSpace d`.

Their composite is therefore the native coarse projection on one published
Hat substitution step.  This module defines the complementary Hat-detail
channel and damps only that channel:

`hatHeat t f = coarseProjection f + exp(-t) • detail f`.

Everything geometric in this definition is supplied by the legal Hat
hierarchy and its exact Perron--Frobenius weights.  The real exponential is
used only to parameterize time.  No complex scalar, Gamma function, zeta
function, external spectrum, or unproved analytic assumption appears.

The main results are:

* the coarse projection is idempotent;
* coarse and detail channels are orthogonal for the intrinsic Hat trace form;
* `hatHeat` satisfies the exact semigroup law;
* its energy has the exact coarse/detail decay formula;
* it is energy-contracting for nonnegative time;
* it commutes with chirality and preserves PF coarsening;
* normalized legal refinements are fixed points of the heat flow.

The final section packages these operations into a structural expression
language evaluated entirely on native finite Hat cylinder sectors.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP

/-! ## Native coarse and detail channels -/

/-- PF-orthogonal coarse channel inside one legal Hat refinement. -/
noncomputable def coarseProjection
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  normalizedRefine (average state)

/-- Detail discarded by the PF coarsening map. -/
noncomputable def detail
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  state - coarseProjection state

/-- PF averaging is additive. -/
theorem average_add
    {depth : ℕ}
    (left right : RefinedCylinderSpace depth) :
    average (left + right) =
      average left + average right := by
  funext patch
  simp only [average_apply, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro slot hslot
  rw [smul_add]

/-- PF averaging commutes with real scalar multiplication. -/
theorem average_smul
    {depth : ℕ}
    (scalar : ℝ)
    (state : RefinedCylinderSpace depth) :
    average (scalar • state) =
      scalar • average state := by
  funext patch
  simp only [average_apply, Pi.smul_apply]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro slot hslot
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- PF averaging sends the zero refinement to zero. -/
@[simp]
theorem average_zero
    {depth : ℕ} :
    average (0 : RefinedCylinderSpace depth) = 0 := by
  funext patch
  simp [average_apply]

/-- PF averaging commutes with additive inversion. -/
theorem average_neg
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    average (-state) = -average state := by
  simpa only [neg_smul, one_smul] using
    average_smul (-1) state

/-- PF averaging commutes with subtraction. -/
theorem average_sub
    {depth : ℕ}
    (left right : RefinedCylinderSpace depth) :
    average (left - right) =
      average left - average right := by
  rw [sub_eq_add_neg, average_add, average_neg]
  rfl

/-- Square-root PF normalized refinement is additive. -/
theorem normalizedRefine_add
    {depth : ℕ}
    (left right : CylinderSpace depth) :
    normalizedRefine (left + right) =
      normalizedRefine left + normalizedRefine right := by
  funext patch slot
  simp [normalizedRefine_apply, smul_add]

/-- Square-root PF normalized refinement commutes with real scalars. -/
theorem normalizedRefine_smul
    {depth : ℕ}
    (scalar : ℝ)
    (state : CylinderSpace depth) :
    normalizedRefine (scalar • state) =
      scalar • normalizedRefine state := by
  funext patch slot
  simp only [normalizedRefine_apply, Pi.smul_apply]
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- The native coarse projection is additive. -/
theorem coarseProjection_add
    {depth : ℕ}
    (left right : RefinedCylinderSpace depth) :
    coarseProjection (left + right) =
      coarseProjection left + coarseProjection right := by
  simp only [coarseProjection, average_add,
    normalizedRefine_add]

/-- The native coarse projection commutes with real scalars. -/
theorem coarseProjection_smul
    {depth : ℕ}
    (scalar : ℝ)
    (state : RefinedCylinderSpace depth) :
    coarseProjection (scalar • state) =
      scalar • coarseProjection state := by
  simp only [coarseProjection, average_smul,
    normalizedRefine_smul]

/-- Coarsening a coarse projection does not change the coarse state. -/
@[simp]
theorem average_coarseProjection
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    average (coarseProjection state) =
      average state := by
  unfold coarseProjection
  rw [average_normalizedRefine]

/-- The native coarse projection is idempotent. -/
@[simp]
theorem coarseProjection_idempotent
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    coarseProjection (coarseProjection state) =
      coarseProjection state := by
  unfold coarseProjection
  rw [average_normalizedRefine]

/-- A normalized legal refinement lies entirely in the coarse channel. -/
@[simp]
theorem coarseProjection_normalizedRefine
    {depth : ℕ}
    (state : CylinderSpace depth) :
    coarseProjection (normalizedRefine state) =
      normalizedRefine state := by
  unfold coarseProjection
  rw [average_normalizedRefine]

/--
The canonical PF-normalized refinement has no complementary Hat-detail
component.  This public form of the identity is useful when comparing the
existing legal hierarchy with constructions that require a genuinely
arithmetic child-current detail channel.
-/
@[simp]
theorem detail_normalizedRefine
    {depth : ℕ}
    (state : CylinderSpace depth) :
    detail (normalizedRefine state) = 0 := by
  unfold detail
  rw [coarseProjection_normalizedRefine]
  exact sub_self _

/-- The detail channel has zero PF average. -/
@[simp]
theorem average_detail
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    average (detail state) = 0 := by
  simp only [detail, average_sub, average_coarseProjection,
    sub_self]

/-- The coarse projection kills every pure detail state. -/
@[simp]
theorem coarseProjection_detail
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    coarseProjection (detail state) = 0 := by
  unfold coarseProjection
  rw [average_detail]
  funext patch slot
  simp [normalizedRefine_apply]

/-- A state splits exactly into its coarse and detail channels. -/
theorem coarse_add_detail
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    coarseProjection state + detail state = state := by
  simp [detail]

/-! ## Pairing identities and native orthogonality -/

/-- The refined Hat trace pairing is additive in its left argument. -/
theorem refinedCylinderPairing_add_left
    {depth : ℕ}
    (left₁ left₂ right : RefinedCylinderSpace depth) :
    refinedCylinderPairing (left₁ + left₂) right =
      refinedCylinderPairing left₁ right +
        refinedCylinderPairing left₂ right := by
  unfold refinedCylinderPairing
  simp only [Pi.add_apply, Hat.RealEnergySector.coeff_add,
    Hat.tracePair_add_left, Finset.sum_add_distrib]

/-- The refined Hat trace pairing is additive in its right argument. -/
theorem refinedCylinderPairing_add_right
    {depth : ℕ}
    (left right₁ right₂ : RefinedCylinderSpace depth) :
    refinedCylinderPairing left (right₁ + right₂) =
      refinedCylinderPairing left right₁ +
        refinedCylinderPairing left right₂ := by
  unfold refinedCylinderPairing
  simp only [Pi.add_apply, Hat.RealEnergySector.coeff_add,
    Hat.tracePair_add_right, Finset.sum_add_distrib]

/-- The refined Hat trace pairing is homogeneous in its left argument. -/
theorem refinedCylinderPairing_smul_left
    {depth : ℕ}
    (scalar : ℝ)
    (left right : RefinedCylinderSpace depth) :
    refinedCylinderPairing (scalar • left) right =
      scalar * refinedCylinderPairing left right := by
  unfold refinedCylinderPairing
  simp_rw [Pi.smul_apply, Hat.RealEnergySector.coeff_smul,
    Hat.tracePair_smul_left]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro patch hpatch
  rw [Finset.mul_sum]

/-- The refined Hat trace pairing is homogeneous in its right argument. -/
theorem refinedCylinderPairing_smul_right
    {depth : ℕ}
    (scalar : ℝ)
    (left right : RefinedCylinderSpace depth) :
    refinedCylinderPairing left (scalar • right) =
      scalar * refinedCylinderPairing left right := by
  unfold refinedCylinderPairing
  simp_rw [Pi.smul_apply, Hat.RealEnergySector.coeff_smul,
    Hat.tracePair_smul_right]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro patch hpatch
  rw [Finset.mul_sum]

/-- The refined Hat trace pairing is symmetric. -/
theorem refinedCylinderPairing_comm
    {depth : ℕ}
    (left right : RefinedCylinderSpace depth) :
    refinedCylinderPairing left right =
      refinedCylinderPairing right left := by
  unfold refinedCylinderPairing
  apply Finset.sum_congr rfl
  intro patch hpatch
  apply Finset.sum_congr rfl
  intro slot hslot
  exact Hat.tracePair_comm _ _

/-- Refined energy is the diagonal of the native Hat trace pairing. -/
theorem refinedCylinderEnergy_eq_pairing
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    refinedCylinderEnergy state =
      refinedCylinderPairing state state :=
  rfl

/-- Native refined-cylinder energy is nonnegative. -/
theorem refinedCylinderEnergy_nonneg
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    0 ≤ refinedCylinderEnergy state := by
  unfold refinedCylinderEnergy
  exact Finset.sum_nonneg fun patch _ =>
    Finset.sum_nonneg fun slot _ =>
      Hat.energy_nonneg (state patch slot).coeff

/-- Native refined-cylinder energy is quadratic under real scaling. -/
theorem refinedCylinderEnergy_smul
    {depth : ℕ}
    (scalar : ℝ)
    (state : RefinedCylinderSpace depth) :
    refinedCylinderEnergy (scalar • state) =
      scalar ^ 2 * refinedCylinderEnergy state := by
  rw [refinedCylinderEnergy_eq_pairing,
    refinedCylinderPairing_smul_left,
    refinedCylinderPairing_smul_right,
    refinedCylinderEnergy_eq_pairing]
  ring

/-- Coarse and detail channels are orthogonal in the intrinsic Hat form. -/
theorem coarseProjection_orthogonal_detail
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    refinedCylinderPairing
        (coarseProjection state) (detail state) = 0 := by
  unfold coarseProjection
  rw [refinedCylinderPairing_normalizedRefine]
  rw [average_detail]
  unfold cylinderPairing
  simp [Hat.tracePair, Hat.trace]

/-- The native energy is additive across orthogonal coarse/detail channels. -/
theorem refinedCylinderEnergy_coarse_add_detail
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    refinedCylinderEnergy state =
      refinedCylinderEnergy (coarseProjection state) +
        refinedCylinderEnergy (detail state) := by
  conv_lhs =>
    rw [← coarse_add_detail state]
  simp only [refinedCylinderEnergy_eq_pairing,
    refinedCylinderPairing_add_left,
    refinedCylinderPairing_add_right,
    coarseProjection_orthogonal_detail,
    refinedCylinderPairing_comm
      (detail state) (coarseProjection state)]
  ring

/-! ## Intrinsic Hat heat flow -/

/-- Scalar damping assigned to one nonnegative hierarchy time. -/
noncomputable def heatDamping (time : ℝ) : ℝ :=
  Real.exp (-time)

/--
The intrinsic one-step Hat heat flow: the legal PF-coarse channel is fixed
and only the orthogonal Hat-detail channel is damped.
-/
noncomputable def hatHeat
    {depth : ℕ}
    (time : ℝ)
    (state : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  coarseProjection state +
    heatDamping time • detail state

/-- Hat heat flow leaves the coarse PF observation unchanged. -/
@[simp]
theorem average_hatHeat
    {depth : ℕ}
    (time : ℝ)
    (state : RefinedCylinderSpace depth) :
    average (hatHeat time state) = average state := by
  simp [hatHeat, average_add, average_smul,
    average_coarseProjection, average_detail]

/-- The coarse channel is fixed pointwise by the Hat heat flow. -/
@[simp]
theorem coarseProjection_hatHeat
    {depth : ℕ}
    (time : ℝ)
    (state : RefinedCylinderSpace depth) :
    coarseProjection (hatHeat time state) =
      coarseProjection state := by
  unfold coarseProjection
  rw [average_hatHeat]

/-- Hat heat multiplies the pure detail channel by the exact damping scalar. -/
@[simp]
theorem detail_hatHeat
    {depth : ℕ}
    (time : ℝ)
    (state : RefinedCylinderSpace depth) :
    detail (hatHeat time state) =
      heatDamping time • detail state := by
  unfold detail
  rw [coarseProjection_hatHeat]
  unfold hatHeat
  abel

/-- Time zero is the identity Hat heat evolution. -/
@[simp]
theorem hatHeat_zero
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    hatHeat 0 state = state := by
  rw [hatHeat, heatDamping]
  simp only [neg_zero, Real.exp_zero, one_smul]
  exact coarse_add_detail state

/-- The damping coefficients multiply under addition of times. -/
theorem heatDamping_add
    (first second : ℝ) :
    heatDamping (first + second) =
      heatDamping first * heatDamping second := by
  unfold heatDamping
  rw [show -(first + second) = -first + -second by ring,
    Real.exp_add]

/-- Exact semigroup identity for intrinsic Hat heat evolution. -/
theorem hatHeat_add
    {depth : ℕ}
    (first second : ℝ)
    (state : RefinedCylinderSpace depth) :
    hatHeat (first + second) state =
      hatHeat first (hatHeat second state) := by
  calc
    hatHeat (first + second) state =
        coarseProjection state +
          heatDamping (first + second) • detail state := rfl
    _ =
        coarseProjection state +
          heatDamping first •
            (heatDamping second • detail state) := by
      rw [heatDamping_add, smul_smul]
    _ =
        coarseProjection (hatHeat second state) +
          heatDamping first •
            detail (hatHeat second state) := by
      rw [coarseProjection_hatHeat, detail_hatHeat]
    _ = hatHeat first (hatHeat second state) := rfl

/-- Every normalized legal hierarchy refinement is stationary under heat. -/
@[simp]
theorem hatHeat_normalizedRefine
    {depth : ℕ}
    (time : ℝ)
    (state : CylinderSpace depth) :
    hatHeat time (normalizedRefine state) =
      normalizedRefine state := by
  rw [hatHeat, coarseProjection_normalizedRefine,
    detail_normalizedRefine]
  simp

/-- Exact coarse/detail energy law for the intrinsic Hat heat flow. -/
theorem refinedCylinderEnergy_hatHeat
    {depth : ℕ}
    (time : ℝ)
    (state : RefinedCylinderSpace depth) :
    refinedCylinderEnergy (hatHeat time state) =
      refinedCylinderEnergy (coarseProjection state) +
        heatDamping time ^ 2 *
          refinedCylinderEnergy (detail state) := by
  rw [hatHeat]
  have horth :
      refinedCylinderPairing
          (coarseProjection state)
          (heatDamping time • detail state) = 0 := by
    rw [refinedCylinderPairing_smul_right,
      coarseProjection_orthogonal_detail]
    ring
  simp only [refinedCylinderEnergy_eq_pairing,
    refinedCylinderPairing_add_left,
    refinedCylinderPairing_add_right,
    horth,
    refinedCylinderPairing_comm
      (heatDamping time • detail state)
      (coarseProjection state)]
  rw [refinedCylinderPairing_smul_left,
    refinedCylinderPairing_smul_right]
  ring

/-- Nonnegative Hat time cannot increase native refined-cylinder energy. -/
theorem refinedCylinderEnergy_hatHeat_le
    {depth : ℕ}
    {time : ℝ}
    (htime : 0 ≤ time)
    (state : RefinedCylinderSpace depth) :
    refinedCylinderEnergy (hatHeat time state) ≤
      refinedCylinderEnergy state := by
  have hdampPos : 0 ≤ heatDamping time :=
    (Real.exp_pos (-time)).le
  have hdampLe : heatDamping time ≤ 1 := by
    exact (Real.exp_le_one_iff).2 (by linarith)
  have hdampSq : heatDamping time ^ 2 ≤ 1 := by
    nlinarith
  have hdetail :
      0 ≤ refinedCylinderEnergy (detail state) :=
    refinedCylinderEnergy_nonneg _
  rw [refinedCylinderEnergy_hatHeat]
  have hdecomp :=
    refinedCylinderEnergy_coarse_add_detail state
  rw [hdecomp]
  nlinarith

/-! ## Chirality covariance -/

/-- Native chirality on every child-refined Hat cylinder. -/
noncomputable def refinedReflect
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  fun patch slot =>
    Hat.RealEnergySector.conjugateLinearEquiv
      (state patch slot)

/-- Refined chirality is an involution. -/
@[simp]
theorem refinedReflect_refinedReflect
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    refinedReflect (refinedReflect state) = state := by
  funext patch slot
  apply Hat.RealEnergySector.equivCoeff.injective
  change
    Hat.conj (Hat.conj (state patch slot).coeff) =
      (state patch slot).coeff
  rw [Hat.conj_conj]

/-- Normalized legal refinement commutes with chirality. -/
theorem refinedReflect_normalizedRefine
    {depth : ℕ}
    (state : CylinderSpace depth) :
    refinedReflect (normalizedRefine state) =
      normalizedRefine (reflect state) := by
  funext patch slot
  apply Hat.RealEnergySector.equivCoeff.injective
  change
    Hat.conj
      ((Real.sqrt
        (slotProbability (terminalParent patch.1) slot)) •
          (state patch).coeff) =
      (Real.sqrt
        (slotProbability (terminalParent patch.1) slot)) •
          Hat.conj (state patch).coeff
  exact Hat.conj_real_smul _ _

/-- PF averaging commutes with native chirality. -/
theorem average_refinedReflect
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    average (refinedReflect state) =
      reflect (average state) := by
  funext patch
  change
    (∑ slot,
      Real.sqrt
        (slotProbability (terminalParent patch.1) slot) •
          Hat.RealEnergySector.conjugateLinearEquiv
            (state patch slot)) =
      Hat.RealEnergySector.conjugateLinearEquiv
        (∑ slot,
          Real.sqrt
            (slotProbability (terminalParent patch.1) slot) •
              state patch slot)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro slot hslot
  rw [map_smul]

/-- Refined chirality is additive. -/
theorem refinedReflect_add
    {depth : ℕ}
    (left right : RefinedCylinderSpace depth) :
    refinedReflect (left + right) =
      refinedReflect left + refinedReflect right := by
  funext patch slot
  exact
    Hat.RealEnergySector.conjugateLinearEquiv.map_add
      (left patch slot) (right patch slot)

/-- Refined chirality commutes with real scalar multiplication. -/
theorem refinedReflect_smul
    {depth : ℕ}
    (scalar : ℝ)
    (state : RefinedCylinderSpace depth) :
    refinedReflect (scalar • state) =
      scalar • refinedReflect state := by
  funext patch slot
  exact
    Hat.RealEnergySector.conjugateLinearEquiv.map_smul
      scalar (state patch slot)

/-- Refined chirality commutes with subtraction. -/
theorem refinedReflect_sub
    {depth : ℕ}
    (left right : RefinedCylinderSpace depth) :
    refinedReflect (left - right) =
      refinedReflect left - refinedReflect right := by
  funext patch slot
  exact
    Hat.RealEnergySector.conjugateLinearEquiv.map_sub
      (left patch slot) (right patch slot)

/-- The coarse projection commutes with chirality. -/
theorem refinedReflect_coarseProjection
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    refinedReflect (coarseProjection state) =
      coarseProjection (refinedReflect state) := by
  unfold coarseProjection
  rw [refinedReflect_normalizedRefine,
    average_refinedReflect]

/-- The detail channel commutes with chirality. -/
theorem refinedReflect_detail
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    refinedReflect (detail state) =
      detail (refinedReflect state) := by
  unfold detail
  rw [refinedReflect_sub,
    refinedReflect_coarseProjection]

/-- The intrinsic Hat heat flow is chirality covariant. -/
theorem refinedReflect_hatHeat
    {depth : ℕ}
    (time : ℝ)
    (state : RefinedCylinderSpace depth) :
    refinedReflect (hatHeat time state) =
      hatHeat time (refinedReflect state) := by
  unfold hatHeat
  rw [refinedReflect_add,
    refinedReflect_coarseProjection,
    refinedReflect_smul,
    refinedReflect_detail]

/-- Chirality preserves the native refined-cylinder energy. -/
theorem refinedCylinderEnergy_refinedReflect
    {depth : ℕ}
    (state : RefinedCylinderSpace depth) :
    refinedCylinderEnergy (refinedReflect state) =
      refinedCylinderEnergy state := by
  unfold refinedCylinderEnergy refinedReflect
  apply Finset.sum_congr rfl
  intro patch hpatch
  apply Finset.sum_congr rfl
  intro slot hslot
  exact Hat.energy_conj _

/-! ## A structural native Hat analytic expression language -/

/--
Finite expressions generated by native Hat cylinder operations.

`fold` is the coefficient product in the Hat quadratic algebra; `smooth`
is the PF-normalized intrinsic heat operation defined above.
-/
inductive NativeExpression (ι : Type*) where
  | var : ι → NativeExpression ι
  | zero : NativeExpression ι
  | add :
      NativeExpression ι →
      NativeExpression ι →
      NativeExpression ι
  | scale :
      ℝ → NativeExpression ι →
      NativeExpression ι
  | fold :
      NativeExpression ι →
      NativeExpression ι →
      NativeExpression ι
  | reflect :
      NativeExpression ι →
      NativeExpression ι
  | smooth :
      ℝ → NativeExpression ι →
      NativeExpression ι

/-- Native pointwise Hat Fold on a child-refined cylinder. -/
def refinedFold
    {depth : ℕ}
    (left right : RefinedCylinderSpace depth) :
    RefinedCylinderSpace depth :=
  fun patch slot =>
    ⟨(left patch slot).coeff * (right patch slot).coeff⟩

/-- Evaluate a structural expression on one finite legal Hat cylinder level. -/
noncomputable def NativeExpression.eval
    {ι : Type*}
    {depth : ℕ}
    (environment : ι → RefinedCylinderSpace depth) :
    NativeExpression ι →
      RefinedCylinderSpace depth
  | .var name => environment name
  | .zero => 0
  | .add left right =>
      left.eval environment + right.eval environment
  | .scale scalar expression =>
      scalar • expression.eval environment
  | .fold left right =>
      refinedFold
        (left.eval environment) (right.eval environment)
  | .reflect expression =>
      refinedReflect (expression.eval environment)
  | .smooth time expression =>
      hatHeat time (expression.eval environment)

@[simp]
theorem NativeExpression.eval_smooth_smooth
    {ι : Type*}
    {depth : ℕ}
    (environment : ι → RefinedCylinderSpace depth)
    (first second : ℝ)
    (expression : NativeExpression ι) :
    (NativeExpression.smooth first
        (NativeExpression.smooth second expression)).eval environment =
      (NativeExpression.smooth (first + second) expression).eval
        environment := by
  change
    hatHeat first
        (hatHeat second (expression.eval environment)) =
      hatHeat (first + second) (expression.eval environment)
  exact (hatHeat_add first second _).symm

@[simp]
theorem NativeExpression.eval_reflect_smooth
    {ι : Type*}
    {depth : ℕ}
    (environment : ι → RefinedCylinderSpace depth)
    (time : ℝ)
    (expression : NativeExpression ι) :
    (NativeExpression.reflect
        (NativeExpression.smooth time expression)).eval environment =
      (NativeExpression.smooth time
        (NativeExpression.reflect expression)).eval environment := by
  exact refinedReflect_hatHeat time _

end AnalyticEEP
end HatHull
end EEPRH
