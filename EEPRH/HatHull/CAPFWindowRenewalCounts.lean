import EEPRH.HatHull.CAPFWindowRenewalPolynomial

/-!
# Exact first-return counts for the oriented `F⁰` CAP graph

The oriented CAP occurrence graph has twenty-four states.  This file counts
positive backward paths that start at `F⁰`, avoid `F⁰` at every intermediate
state, and return to `F⁰` at their final step.

The count is defined directly from the authenticated oriented occurrence
table.  The proof of the scalar order-four recurrence is finite-state but not
a finite-depth experiment.  It uses an exact observability certificate for
the full transition operator:

* the first recurrence residual belongs to an invariant invisible subspace;
* invisibility is closed under the transition because the eighth observation
  is an explicit integral combination of the preceding observations; and
* every vector in that subspace has zero `F⁰` coordinate.

Consequently the recurrence holds at every subsequent depth.
-/

namespace EEPRH
namespace HatHull
namespace CAPFWindowRenewalCounts

open scoped BigOperators
open MetaTile
open CAPInternalWindowIFS
open CAPFWindowFirstReturn

/-! ## The exact finite transition system -/

/-- Integral state vectors on the twenty-four oriented CAP classes. -/
abbrev RenewalCountVector := CAPWindowClass → ℤ

/--
One backward transition through the authenticated oriented occurrence graph,
with the distinguished `F⁰` state deleted as an intermediate state.
-/
def renewalTransition
    (vector : RenewalCountVector) :
    RenewalCountVector :=
  fun target =>
    ∑ edge : CAPWindowEdge,
      if edgeTarget edge = target then
        if edgeSource edge = f0WindowClass then
          0
        else
          vector (edgeSource edge)
      else
        0

/-- The transition operator as an integral linear endomorphism. -/
def renewalTransitionHom :
    RenewalCountVector →ₗ[ℤ] RenewalCountVector where
  toFun := renewalTransition
  map_add' := by
    intro left right
    funext target
    simp only [renewalTransition, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro edge edge_mem
    split_ifs <;> simp_all
  map_smul' := by
    intro scalar vector
    funext target
    simp only [renewalTransition, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro edge edge_mem
    split_ifs <;> simp_all

@[simp] theorem renewalTransitionHom_apply
    (vector : RenewalCountVector) :
    renewalTransitionHom vector =
      renewalTransition vector :=
  rfl

/--
Depth-one first-passage counts: the number of incoming occurrences whose
source is exactly `F⁰`.
-/
def renewalTerminalVector : RenewalCountVector :=
  fun target =>
    ∑ edge : CAPWindowEdge,
      if edgeTarget edge = target ∧
          edgeSource edge = f0WindowClass then
        1
      else
        0

/-- Exact depth-`n+1` first-passage vector. -/
def renewalPassageVector (n : ℕ) : RenewalCountVector :=
  (renewalTransitionHom ^ n) renewalTerminalVector

/--
The exact number of first returns of positive depth `n+1` to the oriented
component `F⁰`.
-/
def firstReturnCount (n : ℕ) : ℤ :=
  renewalPassageVector n f0WindowClass

/-! ## Kernel-checked initial values -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
theorem firstReturnCount_zero :
    firstReturnCount 0 = 1 := by
  decide

theorem firstReturnCount_one :
    firstReturnCount 1 = 2 := by
  decide

theorem firstReturnCount_two :
    firstReturnCount 2 = 14 := by
  decide

theorem firstReturnCount_three :
    firstReturnCount 3 = 90 := by
  decide

theorem firstReturnCount_four :
    firstReturnCount 4 = 582 := by
  decide

/-! ## A finite observability certificate -/

/-- The coordinate basis vector at one oriented CAP class. -/
def renewalBasisVector
    (source : CAPWindowClass) :
    RenewalCountVector :=
  fun target =>
    if target = source then 1 else 0

/-- Observe the distinguished `F⁰` coordinate after `depth` transitions. -/
def renewalObservation
    (depth : ℕ)
    (vector : RenewalCountVector) : ℤ :=
  (renewalTransitionHom ^ depth) vector
    f0WindowClass

/-- Every integral state vector is the finite sum of its coordinate basis
vectors. -/
theorem renewal_vector_eq_sum_basis
    (vector : RenewalCountVector) :
    vector =
      ∑ source : CAPWindowClass,
        vector source • renewalBasisVector source := by
  funext target
  simp [renewalBasisVector]

/-- Every observation is the corresponding finite linear combination of
basis observations. -/
theorem renewalObservation_eq_sum_basis
    (depth : ℕ)
    (vector : RenewalCountVector) :
    renewalObservation depth vector =
      ∑ source : CAPWindowClass,
        vector source *
          renewalObservation depth
            (renewalBasisVector source) := by
  calc
    renewalObservation depth vector =
        renewalObservation depth
          (∑ source : CAPWindowClass,
            vector source •
              renewalBasisVector source) := by
      exact congrArg
        (renewalObservation depth)
        (renewal_vector_eq_sum_basis vector)
    _ = ∑ source : CAPWindowClass,
          vector source *
            renewalObservation depth
              (renewalBasisVector source) := by
      unfold renewalObservation
      rw [map_sum]
      simp only [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro source source_mem
      rw [map_smul]
      rfl

/-! ### Staged dual-observation rows

The rows below are not assumptions.  Each adjacent pair is checked against
one application of the exact occurrence transition.  Staging the certificate
prevents the kernel from unfolding the same depth-eight finite sum
exponentially many times.
-/

def renewalCertificateH : ℕ → Fin 6 → ℤ
  | 0 => ![0, 0, 0, 0, 0, 0]
  | 1 => ![1, 0, 1, 0, 1, 0]
  | 2 => ![5, 2, 5, 2, 5, 2]
  | 3 => ![26, 20, 26, 20, 26, 20]
  | 4 => ![149, 150, 149, 150, 149, 150]
  | 5 => ![913, 1028, 913, 1028, 913, 1028]
  | 6 => ![5784, 6816, 5784, 6816, 5784, 6816]
  | 7 => ![37175, 44620, 37175, 44620, 37175, 44620]
  | _ => ![240355, 290634, 240355, 290634, 240355, 290634]

def renewalCertificateT : ℕ → Fin 6 → ℤ
  | 0 => ![0, 0, 0, 0, 0, 0]
  | 1 => ![0, 0, 0, 0, 0, 0]
  | 2 => ![1, 0, 1, 0, 1, 0]
  | 3 => ![5, 2, 5, 2, 5, 2]
  | 4 => ![26, 20, 26, 20, 26, 20]
  | 5 => ![149, 150, 149, 150, 149, 150]
  | 6 => ![913, 1028, 913, 1028, 913, 1028]
  | 7 => ![5784, 6816, 5784, 6816, 5784, 6816]
  | _ => ![37175, 44620, 37175, 44620, 37175, 44620]

def renewalCertificateP : ℕ → Fin 6 → ℤ
  | 0 => ![0, 0, 0, 0, 0, 0]
  | 1 => ![0, 1, 0, 0, 1, 0]
  | 2 => ![2, 1, 3, 2, 1, 3]
  | 3 => ![14, 12, 13, 14, 12, 13]
  | 4 => ![90, 75, 88, 90, 75, 88]
  | 5 => ![582, 493, 567, 582, 493, 567]
  | 6 => ![3776, 3196, 3687, 3776, 3196, 3687]
  | 7 => ![24512, 20751, 23932, 24512, 20751, 23932]
  | _ => ![159126, 134703, 155365, 159126, 134703, 155365]

def renewalCertificateF : ℕ → Fin 6 → ℤ
  | 0 => ![1, 0, 0, 0, 0, 0]
  | 1 => ![0, 1, 0, 0, 1, 0]
  | 2 => ![0, 2, 3, 2, 2, 3]
  | 3 => ![0, 14, 16, 16, 14, 16]
  | 4 => ![0, 89, 104, 106, 89, 104]
  | 5 => ![0, 582, 671, 688, 582, 671]
  | 6 => ![0, 3778, 4358, 4464, 3778, 4358]
  | 7 => ![0, 24529, 28290, 28976, 24529, 28290]
  | _ => ![0, 159232, 183655, 188102, 159232, 183655]

/-- Explicit staged observation row at depths zero through eight. -/
def renewalCertificate
    (depth : ℕ) : RenewalCountVector
  | (H, orientation) => renewalCertificateH depth orientation
  | (T, orientation) => renewalCertificateT depth orientation
  | (P, orientation) => renewalCertificateP depth orientation
  | (F, orientation) => renewalCertificateF depth orientation

/-- The dual of the deleted-state transition. -/
def renewalDualTransition
    (row : RenewalCountVector) :
    RenewalCountVector :=
  fun source =>
    if source = f0WindowClass then
      0
    else
      ∑ edge : CAPWindowEdge,
        if edgeSource edge = source then
          row (edgeTarget edge)
        else
          0

/-- One dual step moves the staged row at depth `n` to the row at depth
`n+1`, for every `n < 8`. -/
theorem renewalCertificate_step
    (depth : ℕ)
    (depth_lt : depth < 8) :
    renewalDualTransition (renewalCertificate depth) =
      renewalCertificate (depth + 1) := by
  interval_cases depth <;>
    funext state <;>
    rcases state with ⟨kind, orientation⟩ <;>
    cases kind <;>
    fin_cases orientation <;>
    decide

/-- The initial staged row is coordinate evaluation at `F⁰`. -/
theorem renewalCertificate_zero_dot
    (vector : RenewalCountVector) :
    renewalObservation 0 vector =
      ∑ source : CAPWindowClass,
        renewalCertificate 0 source * vector source := by
  classical
  symm
  rw [Finset.sum_eq_single f0WindowClass]
  · simp [renewalObservation, renewalCertificate,
      renewalCertificateF,
      f0WindowClass]
  · intro state state_mem state_ne
    rcases state with ⟨kind, orientation⟩
    cases kind <;> fin_cases orientation <;>
      simp_all [renewalCertificate,
        renewalCertificateH, renewalCertificateT,
        renewalCertificateP, renewalCertificateF,
        f0WindowClass]
  · simp

/-- Exact finite adjointness of the primal and dual occurrence transitions. -/
theorem renewal_dual_dot
    (row vector : RenewalCountVector) :
    (∑ target : CAPWindowClass,
        row target * renewalTransition vector target) =
      ∑ source : CAPWindowClass,
        renewalDualTransition row source *
          vector source := by
  calc
    (∑ target : CAPWindowClass,
        row target * renewalTransition vector target) =
        ∑ edge : CAPWindowEdge,
          if edgeSource edge = f0WindowClass then
            0
          else
            row (edgeTarget edge) *
              vector (edgeSource edge) := by
      simp only [renewalTransition, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro edge edge_mem
      by_cases source_f0 :
          edgeSource edge = f0WindowClass
      · simp [source_f0]
      · simp [source_f0]
    _ = ∑ source : CAPWindowClass,
          renewalDualTransition row source *
            vector source := by
      symm
      calc
        (∑ source : CAPWindowClass,
            renewalDualTransition row source *
              vector source) =
            ∑ source : CAPWindowClass,
              ∑ edge : CAPWindowEdge,
                if source = f0WindowClass then
                  0
                else if edgeSource edge = source then
                  row (edgeTarget edge) * vector source
                else
                  0 := by
          apply Finset.sum_congr rfl
          intro source source_mem
          unfold renewalDualTransition
          by_cases source_f0 :
              source = f0WindowClass
          · simp [source_f0]
          · simp [source_f0, Finset.sum_mul]
        _ = ∑ edge : CAPWindowEdge,
              ∑ source : CAPWindowClass,
                if source = f0WindowClass then
                  0
                else if edgeSource edge = source then
                  row (edgeTarget edge) * vector source
                else
                  0 :=
          Finset.sum_comm
        _ = ∑ edge : CAPWindowEdge,
              if edgeSource edge = f0WindowClass then
                0
              else
                row (edgeTarget edge) *
                  vector (edgeSource edge) := by
          apply Finset.sum_congr rfl
          intro edge edge_mem
          by_cases source_f0 :
              edgeSource edge = f0WindowClass
          · rw [Finset.sum_eq_single
                (edgeSource edge)]
            · simp [source_f0]
            · intro source source_mem source_ne
              by_cases source_is_f0 :
                  source = f0WindowClass
              · simp [source_is_f0]
              · simp [source_is_f0,
                  Ne.symm source_ne]
            · simp
          · rw [Finset.sum_eq_single
                (edgeSource edge)]
            · simp [source_f0]
            · intro source source_mem source_ne
              by_cases source_is_f0 :
                  source = f0WindowClass
              · simp [source_is_f0]
              · simp [source_is_f0,
                  Ne.symm source_ne]
            · simp

/-- Moving one primal step before an observation increments its depth. -/
theorem renewalObservation_transition
    (depth : ℕ)
    (vector : RenewalCountVector) :
    renewalObservation depth
        (renewalTransitionHom vector) =
      renewalObservation (depth + 1) vector := by
  unfold renewalObservation
  rw [pow_succ]
  rfl

/-- The staged row computes the true observation at every depth at most
eight. -/
theorem renewalObservation_eq_certificate_dot
    (depth : ℕ)
    (depth_le : depth ≤ 8)
    (vector : RenewalCountVector) :
    renewalObservation depth vector =
      ∑ source : CAPWindowClass,
        renewalCertificate depth source *
          vector source := by
  induction depth generalizing vector with
  | zero =>
      exact renewalCertificate_zero_dot vector
  | succ depth inductionHypothesis =>
      have depth_lt : depth < 8 :=
        Nat.lt_of_succ_le depth_le
      rw [← renewalObservation_transition depth vector,
        inductionHypothesis (Nat.le_of_lt depth_lt)]
      change
        (∑ source : CAPWindowClass,
          renewalCertificate depth source *
            renewalTransition vector source) =
        ∑ source : CAPWindowClass,
          renewalCertificate (depth + 1) source *
            vector source
      rw [renewal_dual_dot,
        renewalCertificate_step depth depth_lt]

/-- The staged eighth row satisfies the exact integral observability
closure. -/
theorem renewalCertificate_eight :
    renewalCertificate 8 =
      -renewalCertificate 1 +
        10 • renewalCertificate 2 -
        25 • renewalCertificate 3 +
        13 • renewalCertificate 4 +
        13 • renewalCertificate 5 -
        25 • renewalCertificate 6 +
        10 • renewalCertificate 7 := by
  funext state
  rcases state with ⟨kind, orientation⟩
  cases kind <;> fin_cases orientation <;> decide

/--
The exact eight-step observability closure for every integral state vector.
-/
theorem renewalObservation_eight
    (vector : RenewalCountVector) :
    renewalObservation 8 vector =
      -renewalObservation 1 vector +
        10 * renewalObservation 2 vector -
        25 * renewalObservation 3 vector +
        13 * renewalObservation 4 vector +
        13 * renewalObservation 5 vector -
        25 * renewalObservation 6 vector +
        10 * renewalObservation 7 vector := by
  rw [renewalObservation_eq_certificate_dot 8 (by decide)]
  conv_rhs =>
    rw [renewalObservation_eq_certificate_dot 1 (by decide),
      renewalObservation_eq_certificate_dot 2 (by decide),
      renewalObservation_eq_certificate_dot 3 (by decide),
      renewalObservation_eq_certificate_dot 4 (by decide),
      renewalObservation_eq_certificate_dot 5 (by decide),
      renewalObservation_eq_certificate_dot 6 (by decide),
      renewalObservation_eq_certificate_dot 7 (by decide)]
  have rowIdentity (source : CAPWindowClass) :
      renewalCertificate 8 source =
        -renewalCertificate 1 source +
          10 * renewalCertificate 2 source -
          25 * renewalCertificate 3 source +
          13 * renewalCertificate 4 source +
          13 * renewalCertificate 5 source -
          25 * renewalCertificate 6 source +
          10 * renewalCertificate 7 source := by
    simpa using congrFun renewalCertificate_eight source
  calc
    (∑ source : CAPWindowClass,
        renewalCertificate 8 source * vector source) =
        ∑ source : CAPWindowClass,
          (-renewalCertificate 1 source +
              10 * renewalCertificate 2 source -
              25 * renewalCertificate 3 source +
              13 * renewalCertificate 4 source +
              13 * renewalCertificate 5 source -
              25 * renewalCertificate 6 source +
              10 * renewalCertificate 7 source) *
            vector source := by
      apply Finset.sum_congr rfl
      intro source source_mem
      rw [rowIdentity source]
    _ = -∑ source : CAPWindowClass,
            renewalCertificate 1 source * vector source +
          10 * ∑ source : CAPWindowClass,
            renewalCertificate 2 source * vector source -
          25 * ∑ source : CAPWindowClass,
            renewalCertificate 3 source * vector source +
          13 * ∑ source : CAPWindowClass,
            renewalCertificate 4 source * vector source +
          13 * ∑ source : CAPWindowClass,
            renewalCertificate 5 source * vector source -
          25 * ∑ source : CAPWindowClass,
            renewalCertificate 6 source * vector source +
          10 * ∑ source : CAPWindowClass,
            renewalCertificate 7 source * vector source := by
      simp only [add_mul, sub_mul, neg_mul,
        Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      rw [Finset.mul_sum Finset.univ
          (fun source : CAPWindowClass =>
            renewalCertificate 2 source *
              vector source) 10,
        Finset.mul_sum Finset.univ
          (fun source : CAPWindowClass =>
            renewalCertificate 3 source *
              vector source) 25,
        Finset.mul_sum Finset.univ
          (fun source : CAPWindowClass =>
            renewalCertificate 4 source *
              vector source) 13,
        Finset.mul_sum Finset.univ
          (fun source : CAPWindowClass =>
            renewalCertificate 5 source *
              vector source) 13,
        Finset.mul_sum Finset.univ
          (fun source : CAPWindowClass =>
            renewalCertificate 6 source *
              vector source) 25,
        Finset.mul_sum Finset.univ
          (fun source : CAPWindowClass =>
            renewalCertificate 7 source *
              vector source) 10]
      rw [Finset.sum_neg_distrib]
      simp only [mul_assoc]

/-! ## The invisible recurrence residual -/

/--
The first order-four recurrence residual, at first-return depth six.
-/
def renewalRecurrenceResidual :
    RenewalCountVector :=
  renewalPassageVector 5 -
      8 • renewalPassageVector 4 +
      11 • renewalPassageVector 3 -
      8 • renewalPassageVector 2 +
      renewalPassageVector 1

/--
An explicit compact certificate for the recurrence residual.  It is checked
against the graph-defined passage vectors below.
-/
def renewalRecurrenceResidualCertificate :
    RenewalCountVector
  | (H, orientation) =>
      ![-66, 2, 61, 61, 2, -66] orientation
  | (T, orientation) =>
      ![-2, 23, 23, -2, -18, -18] orientation
  | (P, orientation) =>
      ![-19, -71, -19, 40, 56, 22] orientation
  | (F, orientation) =>
      ![0, 9, -9, 0, 9, -9] orientation

/-- The explicit residual certificate is exactly the residual computed from
the authenticated occurrence graph. -/
theorem renewalRecurrenceResidual_eq_certificate :
    renewalRecurrenceResidual =
      renewalRecurrenceResidualCertificate := by
  funext state
  rcases state with ⟨kind, orientation⟩
  cases kind <;> fin_cases orientation <;> decide

/-- A state vector is invisible when its first eight `F⁰` observations all
vanish. -/
def RenewalInvisible
    (vector : RenewalCountVector) : Prop :=
  ∀ depth : Fin 8,
    renewalObservation depth vector = 0

/-- The recurrence residual is invisible. -/
theorem renewalRecurrenceResidual_invisible :
    RenewalInvisible renewalRecurrenceResidual := by
  intro depth
  rw [renewalRecurrenceResidual_eq_certificate,
    renewalObservation_eq_certificate_dot
      depth (Nat.le_trans depth.isLt.le (by decide))]
  fin_cases depth <;> decide

/-- Invisibility is preserved by one deleted-state graph transition. -/
theorem renewalInvisible_transition
    {vector : RenewalCountVector}
    (invisible : RenewalInvisible vector) :
    RenewalInvisible (renewalTransitionHom vector) := by
  intro depth
  fin_cases depth
  · change
      renewalObservation 0
        (renewalTransitionHom vector) = 0
    rw [renewalObservation_transition]
    exact invisible ⟨1, by decide⟩
  · change
      renewalObservation 1
        (renewalTransitionHom vector) = 0
    rw [renewalObservation_transition]
    exact invisible ⟨2, by decide⟩
  · change
      renewalObservation 2
        (renewalTransitionHom vector) = 0
    rw [renewalObservation_transition]
    exact invisible ⟨3, by decide⟩
  · change
      renewalObservation 3
        (renewalTransitionHom vector) = 0
    rw [renewalObservation_transition]
    exact invisible ⟨4, by decide⟩
  · change
      renewalObservation 4
        (renewalTransitionHom vector) = 0
    rw [renewalObservation_transition]
    exact invisible ⟨5, by decide⟩
  · change
      renewalObservation 5
        (renewalTransitionHom vector) = 0
    rw [renewalObservation_transition]
    exact invisible ⟨6, by decide⟩
  · change
      renewalObservation 6
        (renewalTransitionHom vector) = 0
    rw [renewalObservation_transition]
    exact invisible ⟨7, by decide⟩
  · change
      renewalObservation 7
        (renewalTransitionHom vector) = 0
    rw [renewalObservation_transition,
      renewalObservation_eight,
      invisible ⟨1, by decide⟩,
      invisible ⟨2, by decide⟩,
      invisible ⟨3, by decide⟩,
      invisible ⟨4, by decide⟩,
      invisible ⟨5, by decide⟩,
      invisible ⟨6, by decide⟩,
      invisible ⟨7, by decide⟩]
    norm_num

/-- Every transition iterate of an invisible vector remains invisible. -/
theorem renewalInvisible_iterate
    {vector : RenewalCountVector}
    (invisible : RenewalInvisible vector)
    (depth : ℕ) :
    RenewalInvisible
      ((renewalTransitionHom ^ depth) vector) := by
  induction depth with
  | zero =>
      simpa using invisible
  | succ depth inductionHypothesis =>
      rw [pow_succ']
      exact
        renewalInvisible_transition
          inductionHypothesis

/-- Passage vectors commute exactly with splitting off an initial block of
transitions. -/
theorem renewalPassageVector_add
    (left right : ℕ) :
    renewalPassageVector (left + right) =
      (renewalTransitionHom ^ left)
        (renewalPassageVector right) := by
  unfold renewalPassageVector
  rw [pow_add]
  rfl

/--
The graph-defined first-return counts satisfy the exact order-four
recurrence at every depth from six onward.
-/
theorem firstReturnCount_recurrence
    (depth : ℕ) :
    firstReturnCount (depth + 5) =
      8 * firstReturnCount (depth + 4) -
        11 * firstReturnCount (depth + 3) +
        8 * firstReturnCount (depth + 2) -
        firstReturnCount (depth + 1) := by
  have invisible :=
    renewalInvisible_iterate
      renewalRecurrenceResidual_invisible depth
  have zeroObservation :
      renewalObservation 0
          ((renewalTransitionHom ^ depth)
            renewalRecurrenceResidual) = 0 :=
    invisible ⟨0, by decide⟩
  change
    ((renewalTransitionHom ^ depth)
      renewalRecurrenceResidual)
        f0WindowClass = 0
    at zeroObservation
  unfold renewalRecurrenceResidual at zeroObservation
  simp only [map_add, map_sub, map_nsmul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    at zeroObservation
  rw [← renewalPassageVector_add depth 5,
    ← renewalPassageVector_add depth 4,
    ← renewalPassageVector_add depth 3,
    ← renewalPassageVector_add depth 2,
    ← renewalPassageVector_add depth 1]
    at zeroObservation
  change
    firstReturnCount (depth + 5) -
          8 * firstReturnCount (depth + 4) +
          11 * firstReturnCount (depth + 3) -
          8 * firstReturnCount (depth + 2) +
          firstReturnCount (depth + 1) = 0
    at zeroObservation
  omega

/-! ## One-based statement and the renewal numerator -/

/--
The conventional one-based count: depth zero has no positive return, while
depth `n+1` is represented by the zero-based DP state `n`.
-/
def firstReturnCountAtDepth : ℕ → ℤ
  | 0 => 0
  | depth + 1 => firstReturnCount depth

@[simp] theorem firstReturnCountAtDepth_zero :
    firstReturnCountAtDepth 0 = 0 :=
  rfl

theorem firstReturnCountAtDepth_one :
    firstReturnCountAtDepth 1 = 1 :=
  firstReturnCount_zero

theorem firstReturnCountAtDepth_two :
    firstReturnCountAtDepth 2 = 2 :=
  firstReturnCount_one

theorem firstReturnCountAtDepth_three :
    firstReturnCountAtDepth 3 = 14 :=
  firstReturnCount_two

theorem firstReturnCountAtDepth_four :
    firstReturnCountAtDepth 4 = 90 :=
  firstReturnCount_three

theorem firstReturnCountAtDepth_five :
    firstReturnCountAtDepth 5 = 582 :=
  firstReturnCount_four

/-- Conventional one-based recurrence, valid at every depth at least six. -/
theorem firstReturnCountAtDepth_recurrence
    (depth : ℕ) :
    firstReturnCountAtDepth (depth + 6) =
      8 * firstReturnCountAtDepth (depth + 5) -
        11 * firstReturnCountAtDepth (depth + 4) +
        8 * firstReturnCountAtDepth (depth + 3) -
        firstReturnCountAtDepth (depth + 2) := by
  simpa [firstReturnCountAtDepth,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      firstReturnCount_recurrence depth

/--
The first five convolution coefficients against
`1 - 8t + 11t² - 8t³ + t⁴` are exactly the coefficients
`1,-6,9,-8,1` of the imported renewal numerator.
-/
theorem firstReturn_initial_convolution :
    (firstReturnCountAtDepth 1,
      firstReturnCountAtDepth 2 -
        8 * firstReturnCountAtDepth 1,
      firstReturnCountAtDepth 3 -
        8 * firstReturnCountAtDepth 2 +
        11 * firstReturnCountAtDepth 1,
      firstReturnCountAtDepth 4 -
        8 * firstReturnCountAtDepth 3 +
        11 * firstReturnCountAtDepth 2 -
        8 * firstReturnCountAtDepth 1,
      firstReturnCountAtDepth 5 -
        8 * firstReturnCountAtDepth 4 +
        11 * firstReturnCountAtDepth 3 -
        8 * firstReturnCountAtDepth 2 +
        firstReturnCountAtDepth 1) =
      (1, -6, 9, -8, 1) := by
  rw [firstReturnCountAtDepth_one,
    firstReturnCountAtDepth_two,
    firstReturnCountAtDepth_three,
    firstReturnCountAtDepth_four,
    firstReturnCountAtDepth_five]
  norm_num

end CAPFWindowRenewalCounts
end HatHull
end EEPRH
