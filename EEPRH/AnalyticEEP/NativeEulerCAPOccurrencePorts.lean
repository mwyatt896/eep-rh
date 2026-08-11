import EEPRH.AnalyticEEP.NativeEulerCAPRelativePorts
import EEPRH.HatHull.CAPSourceDisplacementTable
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lossless occurrence ports for one finite Hat substitution

The four CAP face types refine through twenty-two authenticated child
occurrences.  Summing occurrences of the same child type produces the usual
four-by-four CAP face substitution, but that summation forgets the parent and
slot labels.  Those labels are precisely the finite detail ports needed by a
lossless factorization.

This file retains the dependent occurrence label `(parent, slot)` and equips
it with the canonical reciprocal-cardinality weight.  Replicating one parent
state to all of its actual child slots is then an exact positive isometry.
The theorem is finite, symbolic, and derived from the published Hat child
inventories; no square-root defect, passivity premise, or spectral parameter
is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPOccurrencePorts

open scoped BigOperators
open MetaTile
open CAPSourceDisplacementTable

noncomputable section

/-- One of the twenty-two authenticated parent/child-slot occurrences. -/
abbrev CAPOccurrence :=
  Σ parent : MetaTile, ChildSlot parent

instance : Fintype CAPOccurrence :=
  inferInstance

/-- Parent face of an occurrence port. -/
def CAPOccurrence.parent (occurrence : CAPOccurrence) : MetaTile :=
  occurrence.1

/-- Actual child face occupying an occurrence port. -/
def CAPOccurrence.child (occurrence : CAPOccurrence) : MetaTile :=
  childType occurrence.1 occurrence.2

/-- Exact source-authenticated sixfold orientation of an occurrence port. -/
def CAPOccurrence.orientation (occurrence : CAPOccurrence) : Fin 6 :=
  sourceChildOrientation occurrence.1 occurrence.2

/-- Exact source-authenticated CAP displacement digit of an occurrence. -/
def CAPOccurrence.displacement (occurrence : CAPOccurrence) :
    CAPReturnFourierModule.CAPCoeff :=
  sourceChildDisplacementCoefficient occurrence.1 occurrence.2

/-- The occurrence carrier really has the twenty-two published slots. -/
theorem card_capOccurrence :
    Fintype.card CAPOccurrence = 22 := by
  decide

/-- Every parent metatile has a nonempty authenticated child inventory. -/
theorem childSlot_card_pos (parent : MetaTile) :
    0 < Fintype.card (ChildSlot parent) := by
  cases parent <;> decide

/-- Parent-indexed finite port state. -/
abbrev ParentCAPPort (E : Type*) :=
  MetaTile → E

/-- Fully labelled occurrence port state. -/
abbrev OccurrenceCAPPort (E : Type*) :=
  CAPOccurrence → E

/-- Positive input energy before one Hat substitution. -/
def parentCAPPortEnergy
    {E : Type*} [SeminormedAddCommGroup E]
    (state : ParentCAPPort E) : ℝ :=
  ∑ parent : MetaTile, ‖state parent‖ ^ 2

/--
Canonical positive occurrence energy.  Every slot of a parent receives
weight `1 / numberOfChildren(parent)`.
-/
def occurrenceCAPPortEnergy
    {E : Type*} [SeminormedAddCommGroup E]
    (state : OccurrenceCAPPort E) : ℝ :=
  ∑ occurrence : CAPOccurrence,
    (Fintype.card (ChildSlot occurrence.1) : ℝ)⁻¹ *
      ‖state occurrence‖ ^ 2

/-- Retain every source occurrence rather than summing equal child types. -/
def occurrenceLift
    {E : Type*}
    (state : ParentCAPPort E) : OccurrenceCAPPort E :=
  fun occurrence => state occurrence.1

/-- One parent's weighted child slots carry exactly its input energy. -/
theorem sum_childSlot_weighted_energy
    {E : Type*} [SeminormedAddCommGroup E]
    (state : ParentCAPPort E)
    (parent : MetaTile) :
    ∑ _slot : ChildSlot parent,
        (Fintype.card (ChildSlot parent) : ℝ)⁻¹ *
          ‖state parent‖ ^ 2 =
      ‖state parent‖ ^ 2 := by
  rw [Finset.sum_const, Finset.card_univ]
  simp only [nsmul_eq_mul]
  have hcard :
      (Fintype.card (ChildSlot parent) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (childSlot_card_pos parent))
  field_simp

/--
The occurrence lift is exactly lossless in the canonical positive finite
energy.  This is the primitive `Wₙ*Wₙ = I` statement before any child
ports are coarsened or any boundary ports are closed.
-/
theorem occurrenceCAPPortEnergy_occurrenceLift
    {E : Type*} [SeminormedAddCommGroup E]
    (state : ParentCAPPort E) :
    occurrenceCAPPortEnergy (occurrenceLift state) =
      parentCAPPortEnergy state := by
  unfold occurrenceCAPPortEnergy parentCAPPortEnergy occurrenceLift
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro parent _
  exact sum_childSlot_weighted_energy state parent

/-- The occurrence lift is injective because every parent has a child port. -/
theorem occurrenceLift_injective
    {E : Type*}
    [Zero E]
    (state : ParentCAPPort E)
    (hzero : occurrenceLift state = 0) :
    state = 0 := by
  funext parent
  let slot : ChildSlot parent :=
    ⟨0, by
      simpa [Fintype.card_fin] using childSlot_card_pos parent⟩
  have happ := congrFun hzero ⟨parent, slot⟩
  exact happ

/-- The child type and orientation retained by the lossless occurrence port. -/
def occurrenceSignature
    (occurrence : CAPOccurrence) : MetaTile × Fin 6 :=
  (occurrence.child, occurrence.orientation)

/--
The ordinary CAP face-substitution entry is obtained only after coarsening
the lossless ports by child type and summing their orientation phases.
-/
theorem faceSubstitutionEntry_eq_occurrence_sum
    (child parent : AP.Face) :
    CAPAPFaceSubstitution.faceSubstitutionEntry child parent =
      ∑ slot : ChildSlot
          (CAPAPFaceSubstitution.faceMetaTile parent),
        if childType
              (CAPAPFaceSubstitution.faceMetaTile parent) slot =
            CAPAPFaceSubstitution.faceMetaTile child then
          AP.xi ^
            (sourceChildOrientation
              (CAPAPFaceSubstitution.faceMetaTile parent) slot).1
        else 0 :=
  rfl

end

end NativeEulerCAPOccurrencePorts
end AnalyticEEP
end HatHull
end EEPRH
