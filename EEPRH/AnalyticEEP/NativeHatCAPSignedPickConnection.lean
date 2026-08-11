import EEPRH.AnalyticEEP.NativeThetaWeightedHatCAPCanonicalSystemBoundary

/-!
# The signed Hat/CAP Pick connection and its exact defect boundary

The long-form arithmetic audit already contains two finite identities that
must precede any positive canonical-system promotion:

* the determinant-one Hat projective step acts by congruence on the Pick
  kernel; and
* the change between adjacent arithmetic regulators is an additive signed
  shell.

This file packages their algebraic core without assuming a zero-free region,
innerness, endpoint admission, a critical-line law, or RH.  It then states
and proves the abstract vanishing-defect estimate used by every proposed
positive Hat/CAP realization.

The important separation is explicit.  A contractive candidate routing map
is automatically norm bounded, but positivity of the arithmetic kernel also
requires its compatibility defect to vanish.  The latter conclusion is not
inserted here.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeHatCAPSignedPickConnection

open Filter

noncomputable section

/-! ## The determinant-one projective Hat step -/

/-- The projective Hat parent transport used in the Abel--Hat regulator
recurrence.  Its coefficient matrix has determinant one. -/
def hatProjectiveStep (value : ℂ) : ℂ :=
  (5 + 6 * value) / (1 + value)

/-- Scalar congruence weight of the projective step. -/
def hatProjectiveWeight (value : ℂ) : ℂ :=
  1 / (1 + value)

/-- Cross-multiplied determinant-one difference identity.  This version is
valid without any denominator hypothesis and is the primitive polynomial
identity behind the Pick-kernel congruence. -/
theorem hatProjectiveStep_cross_difference
    (left right : ℂ) :
    ((5 + 6 * left) * (1 + right) -
        (5 + 6 * right) * (1 + left)) = left - right := by
  ring

/-- Ordinary difference form away from the two projective poles. -/
theorem hatProjectiveStep_sub
    (left right : ℂ)
    (hleft : 1 + left ≠ 0)
    (hright : 1 + right ≠ 0) :
    hatProjectiveStep left - hatProjectiveStep right =
      (left - right) / ((1 + left) * (1 + right)) := by
  unfold hatProjectiveStep
  field_simp [hleft, hright]
  ring

/-- The projective step commutes with complex conjugation because all of its
coefficients are real. -/
theorem conj_hatProjectiveStep
    (value : ℂ) :
    star (hatProjectiveStep value) =
      hatProjectiveStep (star value) := by
  simp [hatProjectiveStep]

/-! ## A division-free Pick numerator -/

/-- Hermitian numerator of the upper-half-plane Pick kernel.  Keeping the
common geometric denominator separate makes the finite parent/shell identity
purely algebraic. -/
def pickNumerator
    (response : ℂ → ℂ) (z w : ℂ) : ℂ :=
  response z - star (response w)

/-- The Pick numerator is additive in the response. -/
theorem pickNumerator_add
    (left right : ℂ → ℂ) (z w : ℂ) :
    pickNumerator (fun point => left point + right point) z w =
      pickNumerator left z w + pickNumerator right z w := by
  simp [pickNumerator]
  ring

/-- Exact parent congruence for the projective Hat step. -/
theorem pickNumerator_hatProjectiveStep
    (response : ℂ → ℂ) (z w : ℂ)
    (hz : 1 + response z ≠ 0)
    (hw : 1 + star (response w) ≠ 0) :
    pickNumerator (fun point => hatProjectiveStep (response point)) z w =
      hatProjectiveWeight (response z) *
        pickNumerator response z w *
          star (hatProjectiveWeight (response w)) := by
  have hstarWeight :
      star (hatProjectiveWeight (response w)) =
        1 / (1 + star (response w)) := by
    simp [hatProjectiveWeight]
  rw [pickNumerator]
  rw [conj_hatProjectiveStep]
  rw [hatProjectiveStep_sub _ _ hz hw]
  rw [hstarWeight]
  unfold hatProjectiveWeight pickNumerator
  field_simp [hz, hw]

/-- Arithmetic shell between an independently supplied child response and
the projectively transported parent. -/
def arithmeticShell
    (parent child : ℂ → ℂ) (point : ℂ) : ℂ :=
  child point - hatProjectiveStep (parent point)

/-- The child is exactly transported parent plus arithmetic shell. -/
theorem transportedParent_add_shell
    (parent child : ℂ → ℂ) (point : ℂ) :
    hatProjectiveStep (parent point) +
        arithmeticShell parent child point = child point := by
  simp [arithmeticShell]

/-- Exact signed parent/shell Pick-numerator identity.  This is the
division-free form of the mixed Hat--Archimedean Pick identity. -/
theorem child_pickNumerator_eq_parent_add_shell
    (parent child : ℂ → ℂ) (z w : ℂ)
    (hz : 1 + parent z ≠ 0)
    (hw : 1 + star (parent w) ≠ 0) :
    pickNumerator child z w =
      hatProjectiveWeight (parent z) *
          pickNumerator parent z w *
            star (hatProjectiveWeight (parent w)) +
        pickNumerator (arithmeticShell parent child) z w := by
  calc
    pickNumerator child z w =
        pickNumerator
          (fun point =>
            hatProjectiveStep (parent point) +
              arithmeticShell parent child point) z w := by
          congr 1
          funext point
          exact (transportedParent_add_shell parent child point).symm
    _ =
        pickNumerator
            (fun point => hatProjectiveStep (parent point)) z w +
          pickNumerator (arithmeticShell parent child) z w :=
      pickNumerator_add _ _ z w
    _ = _ := by
      rw [pickNumerator_hatProjectiveStep parent z w hz hw]

/-! ## Contractive routing and the exact compatibility defect -/

variable
    {Eplus Eminus : Type*}
    [NormedAddCommGroup Eplus] [NormedSpace ℂ Eplus]
    [NormedAddCommGroup Eminus] [NormedSpace ℂ Eminus]

/-- A candidate routing from the positive parent/detail row to the negative
arithmetic row, known independently to be contractive. -/
structure ContractiveRouting (Eplus Eminus : Type*)
    [NormedAddCommGroup Eplus] [NormedSpace ℂ Eplus]
    [NormedAddCommGroup Eminus] [NormedSpace ℂ Eminus] where
  map : Eplus →L[ℂ] Eminus
  norm_le_one : ‖map‖ ≤ 1

/-- Failure of the independently constructed routing to hit the prescribed
negative feature exactly. -/
def compatibilityDefect
    (routing : ContractiveRouting Eplus Eminus)
    (positive : Eplus) (negative : Eminus) : Eminus :=
  negative - routing.map positive

/-- The negative row is routed positive row plus the exact defect. -/
theorem routed_add_compatibilityDefect
    (routing : ContractiveRouting Eplus Eminus)
    (positive : Eplus) (negative : Eminus) :
    routing.map positive +
        compatibilityDefect routing positive negative = negative := by
  simp [compatibilityDefect]

/-- Contractivity of the candidate routing on every feature vector. -/
theorem norm_routed_le
    (routing : ContractiveRouting Eplus Eminus)
    (positive : Eplus) :
    ‖routing.map positive‖ ≤ ‖positive‖ := by
  calc
    ‖routing.map positive‖ ≤ ‖routing.map‖ * ‖positive‖ :=
      routing.map.le_opNorm positive
    _ ≤ 1 * ‖positive‖ :=
      mul_le_mul_of_nonneg_right routing.norm_le_one (norm_nonneg _)
    _ = ‖positive‖ := one_mul _

/-- Signed energy of the independently prescribed positive and negative
Kolmogorov rows. -/
def signedFeatureEnergy
    (positive : Eplus) (negative : Eminus) : ℝ :=
  ‖positive‖ ^ 2 - ‖negative‖ ^ 2

/-- Finite vanishing-defect estimate.  It is the exact quantitative content
needed before a signed parent/shell factorization can be promoted to a
positive kernel. -/
theorem signedFeatureEnergy_lower_bound
    (routing : ContractiveRouting Eplus Eminus)
    (positive : Eplus) (negative : Eminus) :
    -(2 * ‖positive‖ *
          ‖compatibilityDefect routing positive negative‖ +
        ‖compatibilityDefect routing positive negative‖ ^ 2) ≤
      signedFeatureEnergy positive negative := by
  let defect := compatibilityDefect routing positive negative
  have hnegative : negative = routing.map positive + defect := by
    symm
    exact routed_add_compatibilityDefect routing positive negative
  have htriangle :
      ‖negative‖ ≤ ‖routing.map positive‖ + ‖defect‖ := by
    rw [hnegative]
    exact norm_add_le _ _
  have hroute : ‖routing.map positive‖ ≤ ‖positive‖ :=
    norm_routed_le routing positive
  have hnorm : ‖negative‖ ≤ ‖positive‖ + ‖defect‖ :=
    le_trans htriangle (add_le_add hroute (le_refl _))
  have hpositive_nonneg : 0 ≤ ‖positive‖ := norm_nonneg _
  have hnegative_nonneg : 0 ≤ ‖negative‖ := norm_nonneg _
  have hdefect_nonneg : 0 ≤ ‖defect‖ := norm_nonneg _
  unfold signedFeatureEnergy
  change
    -(2 * ‖positive‖ * ‖defect‖ + ‖defect‖ ^ 2) ≤
      ‖positive‖ ^ 2 - ‖negative‖ ^ 2
  nlinarith

/-- Exact compatibility immediately promotes the signed feature difference
to a nonnegative energy. -/
theorem signedFeatureEnergy_nonnegative_of_defect_zero
    (routing : ContractiveRouting Eplus Eminus)
    (positive : Eplus) (negative : Eminus)
    (hdefect : compatibilityDefect routing positive negative = 0) :
    0 ≤ signedFeatureEnergy positive negative := by
  have hlower := signedFeatureEnergy_lower_bound
    routing positive negative
  rw [hdefect, norm_zero] at hlower
  simpa using hlower

/-! ## The explicit remaining proposition -/

/-- The independently defined routing realizes every member of a prescribed
feature family exactly.  Instantiating this for the complete arithmetic
Hat/CAP rows is the concrete, non-circular compatibility theorem left by the
finite signed factorization. -/
def ExactFeatureCompatibility
    (routing : ContractiveRouting Eplus Eminus)
    {Index : Type*}
    (positive : Index → Eplus)
    (negative : Index → Eminus) : Prop :=
  ∀ index, compatibilityDefect routing
    (positive index) (negative index) = 0

/-- Exact feature compatibility gives pointwise nonnegative signed energy. -/
theorem signedFeatureEnergy_nonnegative_of_exactCompatibility
    (routing : ContractiveRouting Eplus Eminus)
    {Index : Type*}
    (positive : Index → Eplus)
    (negative : Index → Eminus)
    (hcompatibility : ExactFeatureCompatibility routing positive negative)
    (index : Index) :
    0 ≤ signedFeatureEnergy (positive index) (negative index) := by
  exact signedFeatureEnergy_nonnegative_of_defect_zero
    routing (positive index) (negative index)
    (hcompatibility index)

/-! ## Vanishing-defect promotion at completion -/

/-- If the positive feature rows stay uniformly bounded, their compatibility
defect tends to zero, and the signed energies converge, then the limiting
signed energy is nonnegative.  This is the exact completion theorem used in
the long-form Abel--Hat argument; it does not assert that the arithmetic
Hat/CAP defect actually tends to zero. -/
theorem signedFeatureEnergy_limit_nonnegative_of_defect_tendsto_zero
    (routing : ContractiveRouting Eplus Eminus)
    (positive : ℕ → Eplus)
    (negative : ℕ → Eminus)
    (bound limitEnergy : ℝ)
    (hbound : ∀ index, ‖positive index‖ ≤ bound)
    (hdefect :
      Tendsto
        (fun index =>
          ‖compatibilityDefect routing
            (positive index) (negative index)‖)
        atTop (nhds 0))
    (henergy :
      Tendsto
        (fun index =>
          signedFeatureEnergy (positive index) (negative index))
        atTop (nhds limitEnergy)) :
    0 ≤ limitEnergy := by
  let defectNorm : ℕ → ℝ := fun index =>
    ‖compatibilityDefect routing (positive index) (negative index)‖
  let lowerError : ℕ → ℝ := fun index =>
    -(2 * bound * defectNorm index + defectNorm index ^ 2)
  have herror : Tendsto lowerError atTop (nhds 0) := by
    have hcontinuous :
        ContinuousAt (fun value : ℝ =>
          -(2 * bound * value + value ^ 2)) 0 := by
      fun_prop
    change Tendsto
      ((fun value : ℝ => -(2 * bound * value + value ^ 2)) ∘
        defectNorm) atTop (nhds 0)
    simpa [defectNorm, Function.comp_apply] using
      hcontinuous.tendsto.comp hdefect
  have hlower : ∀ index,
      lowerError index ≤
        signedFeatureEnergy (positive index) (negative index) := by
    intro index
    have hfinite := signedFeatureEnergy_lower_bound
      routing (positive index) (negative index)
    have hdefect_nonneg : 0 ≤ defectNorm index := by
      exact norm_nonneg _
    have hbound_index := hbound index
    have hcoefficient :
        2 * ‖positive index‖ * defectNorm index + defectNorm index ^ 2 ≤
          2 * bound * defectNorm index + defectNorm index ^ 2 := by
      nlinarith
    dsimp [lowerError]
    change
      -(2 * bound * defectNorm index + defectNorm index ^ 2) ≤
        signedFeatureEnergy (positive index) (negative index)
    exact le_trans (neg_le_neg hcoefficient) (by
      simpa [defectNorm] using hfinite)
  exact le_of_tendsto_of_tendsto herror henergy
    (Filter.Eventually.of_forall hlower)

/-! ## Why contractivity alone is not the missing theorem -/

/-- The zero routing is a perfectly valid contraction on the one-dimensional
complex feature space. -/
def zeroComplexRouting : ContractiveRouting ℂ ℂ where
  map := 0
  norm_le_one := by simp

/-- A contractive routing does not force the prescribed negative row to be
its image.  This elementary countermodel prevents the compatibility theorem
from being inferred merely from positivity of the ambient CAP metric. -/
theorem zeroComplexRouting_has_nonzero_defect :
    compatibilityDefect zeroComplexRouting (0 : ℂ) (1 : ℂ) = 1 := by
  simp [compatibilityDefect, zeroComplexRouting]

/-- Correspondingly, contractivity without compatibility allows strictly
negative signed energy. -/
theorem zeroComplexRouting_signedEnergy_negative :
    signedFeatureEnergy (0 : ℂ) (1 : ℂ) = -1 := by
  simp [signedFeatureEnergy]

/-- There exists a contractive routing and prescribed rows whose signed
energy is negative.  Therefore the arithmetic compatibility/decay theorem
is logically separate from the already constructed positive routing
geometry. -/
theorem exists_contractiveRouting_with_negative_signedEnergy :
    ∃ routing : ContractiveRouting ℂ ℂ,
      ∃ positive negative : ℂ,
        signedFeatureEnergy positive negative < 0 := by
  exact ⟨zeroComplexRouting, (0 : ℂ), (1 : ℂ), by
    rw [zeroComplexRouting_signedEnergy_negative]
    norm_num⟩

end

end NativeHatCAPSignedPickConnection
end AnalyticEEP
end HatHull
end EEPRH
