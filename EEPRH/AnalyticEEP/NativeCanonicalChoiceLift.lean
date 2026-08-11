import EEPRH.HatHull.CompleteArithmetic
import EEPRH.HatHull.HierarchyRecovery
import EEPRH.AnalyticEEP.NativeIntrinsicXiState
import EEPRH.AnalyticEEP.NativeAnalyticEEPBoundaryFirewall

/-!
# Canonical EEP hierarchy choice and its exact verification boundary

Surjectivity of a representation map gives an arbitrary section by choice.
The completed Hat hierarchy has a stronger, explicit section:
`branchForSemantic` encodes every coherent semantic prefix in legal
`H`-inside-`H` hierarchy slots. This file packages its right-inverse,
fixed-carrier Fold, and cofinal-recovery laws under paper-facing names.

It also records the exact role of choice in the admission-reflection route.
Choice selects a global completion only after the corresponding completion
fibre has been proved nonempty.  Forward EEP admission is a property of that
selected global current; reflection then supplies the reverse inequality and
hence equality.  The explicit canonical EEP lift is stronger than arbitrary
choice on the representation fibre, but it does not make a logically distinct
admission fibre nonempty by itself.

The recovery theorem used here is the proved cofinal *scale-tail* theorem.
It does not assert spatial-complement recovery for every point of the full
two-dimensional Hat hull.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalChoiceLift

open NativeIntrinsicXiState
open NativeAnalyticEEPBoundaryFirewall
open NativeAnalyticEEP.NativeAnalyticEEPPoint
open NativeRiemannReduction
open NativeXiMellinSelectionBoundary
open NativeSpectralEulerHalfPlane
open NativeCompletedXiEEP
open NativeEulerLegalHierarchyState

noncomputable section

/-! ## Arbitrary choice versus a structured section -/

/-- The generic section supplied by surjectivity and classical choice. -/
def arbitrarySection
    {X Y : Type*}
    (projection : X → Y)
    (surjective : Function.Surjective projection) :
    Y → X :=
  fun value => Classical.choose (surjective value)

/-- Choice proves only the right-inverse equation. -/
theorem arbitrarySection_rightInverse
    {X Y : Type*}
    (projection : X → Y)
    (surjective : Function.Surjective projection) :
    Function.RightInverse
      (arbitrarySection projection surjective)
      projection := by
  intro value
  exact Classical.choose_spec (surjective value)

/-! ## The explicit Hat hierarchy lift -/

/-- The explicit legal hierarchy lift constructed from semantic prefixes. -/
def canonicalHierarchyLift
    (state : hierarchySeriesArithmetic.SemanticState) :
    hierarchySystem.Branch :=
  branchForSemantic state

/-- The explicit hierarchy lift is a section of semantic evaluation. -/
theorem canonicalHierarchyLift_rightInverse :
    Function.RightInverse canonicalHierarchyLift
      hierarchySeriesArithmetic.branchState := by
  intro state
  exact branchState_branchForSemantic state

/--
Folding canonical representatives computes the canonical folded semantic
value, up to exactly the equivalence used to form the completed carrier.
-/
theorem canonicalHierarchyLift_fold_compatible_mod_semantic
    (left right : hierarchySeriesArithmetic.SemanticState) :
    SameCompleteValue
      (hierarchySeriesArithmetic.foldBranch
        (canonicalHierarchyLift left)
        (canonicalHierarchyLift right))
      (canonicalHierarchyLift
        (hierarchySeriesArithmetic.opState left right)) := by
  unfold SameCompleteValue canonicalHierarchyLift
  rw [ScaleIndexedEEPArithmetic.branchState_foldBranch]
  simp

/-- The canonical lift inserted into the completed quotient. -/
def canonicalCompletedLift
    (state : hierarchySeriesArithmetic.SemanticState) :
    HatCompleteEEP :=
  HatCompleteEEP.ofBranch (canonicalHierarchyLift state)

@[simp]
theorem canonicalCompletedLift_semantic
    (state : hierarchySeriesArithmetic.SemanticState) :
    (canonicalCompletedLift state).semantic = state := by
  exact branchState_branchForSemantic state

/-- In the completed quotient, canonical representative Fold is exact. -/
theorem canonicalCompletedLift_fold
    (left right : hierarchySeriesArithmetic.SemanticState) :
    (canonicalCompletedLift left).fold
        (canonicalCompletedLift right) =
      canonicalCompletedLift
        (hierarchySeriesArithmetic.opState left right) := by
  apply HatCompleteEEP.semantic_injective
  rw [HatCompleteEEP.semantic_fold]
  simp

/-- Every cofinal scale tail faithfully determines a canonical semantic lift. -/
theorem canonicalHierarchyLift_cofinal_injective
    (cutoff : ℕ) :
    Function.Injective
      (fun state : hierarchySeriesArithmetic.SemanticState =>
        cofinalTailView cutoff (canonicalHierarchyLift state)) := by
  intro left right htail
  have hbranch :
      canonicalHierarchyLift left = canonicalHierarchyLift right :=
    cofinalTailView_injective cutoff htail
  have hsemantic :=
    congrArg hierarchySeriesArithmetic.branchState hbranch
  simpa [canonicalHierarchyLift] using hsemantic

/-- Cofinal observation commutes with Fold on canonical representatives. -/
theorem canonicalHierarchyLift_cofinal_fold
    (cutoff : ℕ)
    (left right : hierarchySeriesArithmetic.SemanticState) :
    cofinalTailView cutoff
        (hierarchySeriesArithmetic.foldBranch
          (canonicalHierarchyLift left)
          (canonicalHierarchyLift right)) =
      foldCofinalTail cutoff
        (cofinalTailView cutoff (canonicalHierarchyLift left))
        (cofinalTailView cutoff (canonicalHierarchyLift right)) :=
  cofinalTailView_foldBranch cutoff _ _

/-! ## Why scalar choice cannot replace the analytic sign theorem -/

/--
At a native Xi zero there is no left inverse from the scalar coordinate back
to the full intrinsic state.
-/
theorem no_scalar_reconstruction_at_nativeXi_zero
    {sigma tau : ℝ}
    (hXi : nativeXiEEP sigma tau = 0) :
    ¬ ∃ reconstruct : PhaseScalar → IntrinsicXiState sigma tau,
      Function.LeftInverse reconstruct
        (coordinate : IntrinsicXiState sigma tau → PhaseScalar) := by
  rintro ⟨reconstruct, hleft⟩
  exact
    (coordinate_not_injective_of_nativeXiEEP_eq_zero hXi)
      hleft.injective

/--
Hierarchy legality and projective recovery persist at every outer zero, while
the intrinsic Mellin mode remains nonzero. This is the exact reason that the
canonical hierarchy lift does not by itself imply analytic passivity.
-/
theorem outer_zero_has_legal_hierarchy_but_nonzero_mode
    {sigma tau : ℝ}
    (houter :
      (NativeAnalyticEEP.NativeAnalyticEEPPoint.point sigma tau).outerBoundary =
        0) :
    evaluateRootPhase
          ((NativeAnalyticEEP.NativeAnalyticEEPPoint.point sigma tau).finiteHierarchy 0) =
        0 ∧
      (∀ {lower upper : ℕ} (h : lower ≤ upper),
        finitePhaseRefine h
            ((NativeAnalyticEEP.NativeAnalyticEEPPoint.point sigma tau).finiteHierarchy lower) =
          (NativeAnalyticEEP.NativeAnalyticEEPPoint.point sigma tau).finiteHierarchy upper) ∧
      (NativeAnalyticEEP.NativeAnalyticEEPPoint.point sigma tau).mellinMode ≠ 0 :=
  outer_zero_is_legally_recovered_but_noncollapsed houter

/-! ## Choice and the forward-admission fibre -/

/--
A full global EEP completion at a fixed spectral parameter, together with the
forward-admission property used by the reflection argument.
-/
structure ForwardAdmissibleCompletion (sigma tau : ℝ) where
  current : NativeAnalyticEEP.NativeAnalyticEEPPoint
  current_eq : current = point sigma tau
  closed : outerBoundary current = 0
  admitted :
    ‖spectralForwardHierarchyTransfer (sigma, tau) (mellinMode current)‖ ≤
      ‖mellinMode current‖

/-- Every native zero has a nonempty forward-admissible completion fibre. -/
def EveryZeroHasForwardAdmissibleCompletion : Prop :=
  ∀ sigma tau : ℝ,
    nativeXiEEP sigma tau = 0 →
      Nonempty (ForwardAdmissibleCompletion sigma tau)

/--
Nonemptiness of all forward-admissible completion fibres is exactly the
paper-facing forward EEP admission law.
-/
theorem everyZeroHasForwardAdmissibleCompletion_iff_admission :
    EveryZeroHasForwardAdmissibleCompletion ↔ EEPForwardAdmission := by
  constructor
  · intro hfibres sigma tau hzero
    obtain ⟨completion⟩ := hfibres sigma tau hzero
    have hadmitted := completion.admitted
    rw [completion.current_eq] at hadmitted
    exact hadmitted
  · intro hadmission sigma tau hzero
    refine ⟨⟨point sigma tau, rfl, ?_, ?_⟩⟩
    · simpa using hzero
    · exact hadmission sigma tau (by simpa using hzero)

/--
Classical choice selects one coherent admitted completion from each proved
nonempty zero fibre.  Its input deliberately includes the nonemptiness
theorem: choice performs global selection; it does not establish admission.
-/
noncomputable def chooseForwardAdmissibleCompletion
    (hfibres : EveryZeroHasForwardAdmissibleCompletion)
    (sigma tau : ℝ)
    (hzero : nativeXiEEP sigma tau = 0) :
    ForwardAdmissibleCompletion sigma tau :=
  Classical.choice (hfibres sigma tau hzero)

/--
Once the admitted fibres are nonempty, choice plus reflection yields Mathlib's
Riemann hypothesis through the direct EEP admission theorem.
-/
theorem riemannHypothesis_of_choice_on_admitted_completions
    (hfibres : EveryZeroHasForwardAdmissibleCompletion) :
    RiemannHypothesis := by
  exact riemannHypothesis_of_eepForwardAdmission
    ((everyZeroHasForwardAdmissibleCompletion_iff_admission).1 hfibres)

end

end NativeCanonicalChoiceLift
end AnalyticEEP
end HatHull
end EEPRH
