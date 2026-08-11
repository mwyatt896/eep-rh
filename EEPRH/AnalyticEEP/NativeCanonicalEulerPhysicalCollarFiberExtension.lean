import EEPRH.AnalyticEEP.NativeCanonicalEulerPhysicalCollarInclusionGate

/-!
# Gate K3: the exact contact-fibre substitution and its descent test

The first K3 audit proved that the fifteen-state physical-collar carrier is
not a subcarrier of the raw AP face labels: distinct collar states can have
the same raw AP signature.  This file carries out the next honest step.

It constructs the complete finite contact substitution directly from the
authenticated `normalizedContactSuccessors` relation.  It then lifts the
closed-form cross-role incidence to that retained-fibre carrier and proves
the one-step and all-depth naturality squares.

The mandatory descent test is also performed.  The transition does not
descend through the raw AP signature: the two colliding states have different
successor-signature ledgers.  Consequently the contact substitution cannot
yet be identified with a restriction/lift of the existing raw 24-face `S₂`.
No `K_cross` row or analytic readout is manufactured across that failed
interface.  Gate K4 is not entered.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerPhysicalCollarFiberExtension

open scoped BigOperators
open CAPAPOrientedCellularChains
open CAPDirectedEdgePairRefinement
open NativeCanonicalEulerClosedFormCrossRoleStructuralCommutation
open NativeCanonicalEulerFusedHodgeCrossRoleThetaSourceOccurrenceGreen
open NativeCanonicalEulerPhysicalCollarInclusionGate
open NativeContinuousThetaCAPHilbertCarrier
open NativeEEPRoleLabelledHyperseam

noncomputable section

/-! ## The retained-fibre contact substitution -/

/-- Exact finite child-contact relation on the fifteen-state carrier. -/
def physicalCollarTransition
    (child parent : PhysicalCollarState) : Prop :=
  physicalCollarPair child ∈
    normalizedContactSuccessors (physicalCollarPair parent)

instance physicalCollarTransitionDecidable
    (child parent : PhysicalCollarState) :
    Decidable (physicalCollarTransition child parent) := by
  unfold physicalCollarTransition
  infer_instance

/-- Complex incidence coefficient of the exact contact relation.  The
successor lists are duplicate-free, so this is its literal `0/1` matrix. -/
def physicalCollarTransitionCoefficient
    (child parent : PhysicalCollarState) : ℂ :=
  if physicalCollarTransition child parent then 1 else 0

/-- Complete analytic profile on the retained collar fibre. -/
abbrev PhysicalCollarSourceProfileState :=
  PhysicalCollarState → ContinuousThetaCAPCoefficientHilbert

/-- Role-side copy of the same retained-fibre carrier. -/
abbrev PhysicalCollarRoleProfileState :=
  PhysicalCollarState → ContinuousThetaCAPCoefficientHilbert

/-- Contact substitution on the retained collar fibre.  This is deliberately
named `ContactInflation`: the descent theorem below shows that it is not yet
the raw AP face substitution `S₂`. -/
def physicalCollarContactInflationLinear :
    PhysicalCollarSourceProfileState →ₗ[ℂ]
      PhysicalCollarSourceProfileState where
  toFun state child :=
    ∑ parent : PhysicalCollarState,
      physicalCollarTransitionCoefficient child parent • state parent
  map_add' left right := by
    funext child
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' scalar state := by
    funext child
    change
      (∑ parent : PhysicalCollarState,
          physicalCollarTransitionCoefficient child parent •
            (scalar • state parent)) =
        scalar •
          ∑ parent : PhysicalCollarState,
            physicalCollarTransitionCoefficient child parent • state parent
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro parent _
    simp only [smul_smul]
    congr 1
    ring

@[simp]
theorem physicalCollarContactInflationLinear_apply
    (state : PhysicalCollarSourceProfileState)
    (child : PhysicalCollarState) :
    physicalCollarContactInflationLinear state child =
      ∑ parent : PhysicalCollarState,
        physicalCollarTransitionCoefficient child parent • state parent :=
  rfl

/-! ## Closed-form role transport on the full collar signature -/

/-- The two-ended collar character.  Both incident AP faces and their
orientations are retained; the second face is read with the opposite
orientation character. -/
def physicalCollarRoleCharacter
    (role : EEPPortRole) (state : PhysicalCollarState) : ℂ :=
  apFaceRoleCharacter role (physicalCollarAPSignature state).1 *
    star (apFaceRoleCharacter role (physicalCollarAPSignature state).2)

@[simp]
theorem norm_physicalCollarRoleCharacter
    (role : EEPPortRole) (state : PhysicalCollarState) :
    ‖physicalCollarRoleCharacter role state‖ = 1 := by
  unfold physicalCollarRoleCharacter
  rw [norm_mul, norm_apFaceRoleCharacter, norm_star,
    norm_apFaceRoleCharacter, one_mul]

/-- Forced unitary quotient character on a contact transition. -/
def physicalCollarRoleTransitionPhase
    (role : EEPPortRole)
    (child parent : PhysicalCollarState) : ℂ :=
  physicalCollarRoleCharacter role child *
    star (physicalCollarRoleCharacter role parent)

@[simp]
theorem norm_physicalCollarRoleTransitionPhase
    (role : EEPPortRole)
    (child parent : PhysicalCollarState) :
    ‖physicalCollarRoleTransitionPhase role child parent‖ = 1 := by
  unfold physicalCollarRoleTransitionPhase
  rw [norm_mul, norm_physicalCollarRoleCharacter, norm_star,
    norm_physicalCollarRoleCharacter, one_mul]

/-- Contact transport with the forced two-ended role character. -/
def physicalCollarRoleTransportLinear
    (role : EEPPortRole) :
    PhysicalCollarRoleProfileState →ₗ[ℂ]
      PhysicalCollarRoleProfileState where
  toFun state child :=
    ∑ parent : PhysicalCollarState,
      (physicalCollarTransitionCoefficient child parent *
          physicalCollarRoleTransitionPhase role child parent) •
        state parent
  map_add' left right := by
    funext child
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' scalar state := by
    funext child
    change
      (∑ parent : PhysicalCollarState,
          (physicalCollarTransitionCoefficient child parent *
              physicalCollarRoleTransitionPhase role child parent) •
            (scalar • state parent)) =
        scalar •
          ∑ parent : PhysicalCollarState,
            (physicalCollarTransitionCoefficient child parent *
                physicalCollarRoleTransitionPhase role child parent) •
              state parent
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro parent _
    simp only [smul_smul]
    congr 1
    ring

/-- Closed-form source-to-role incidence on the retained contact fibre. -/
def physicalCollarCrossRoleIncidenceLinear
    (role : EEPPortRole) :
    PhysicalCollarSourceProfileState →ₗ[ℂ]
      PhysicalCollarRoleProfileState where
  toFun state collar :=
    physicalCollarRoleCharacter role collar •
      crossRoleSourceInjectionProfileCLM (state collar)
  map_add' left right := by
    funext collar
    simp [map_add, smul_add]
  map_smul' scalar state := by
    funext collar
    simp [map_smul, smul_smul, mul_comm]

theorem star_physicalCollarRoleCharacter_mul_self
    (role : EEPPortRole) (state : PhysicalCollarState) :
    star (physicalCollarRoleCharacter role state) *
        physicalCollarRoleCharacter role state = 1 := by
  rw [show star (physicalCollarRoleCharacter role state) =
      starRingEnd ℂ (physicalCollarRoleCharacter role state) by rfl]
  rw [Complex.conj_mul', norm_physicalCollarRoleCharacter]
  norm_num

/-! ## One-step and multi-depth retained-fibre naturality -/

/-- The exact K3 contact-fibre naturality square. -/
theorem physicalCollarCrossRoleIncidence_contact_naturality
    (role : EEPPortRole)
    (state : PhysicalCollarSourceProfileState) :
    physicalCollarCrossRoleIncidenceLinear role
        (physicalCollarContactInflationLinear state) =
      physicalCollarRoleTransportLinear role
        (physicalCollarCrossRoleIncidenceLinear role state) := by
  funext child
  change
    physicalCollarRoleCharacter role child •
        crossRoleSourceInjectionProfileCLM
          (∑ parent : PhysicalCollarState,
            physicalCollarTransitionCoefficient child parent •
              state parent) =
      ∑ parent : PhysicalCollarState,
        (physicalCollarTransitionCoefficient child parent *
            physicalCollarRoleTransitionPhase role child parent) •
          (physicalCollarRoleCharacter role parent •
            crossRoleSourceInjectionProfileCLM (state parent))
  rw [map_sum]
  simp_rw [map_smul]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro parent _
  rw [smul_smul, smul_smul]
  congr 1
  unfold physicalCollarRoleTransitionPhase
  calc
    physicalCollarRoleCharacter role child *
        physicalCollarTransitionCoefficient child parent =
        physicalCollarTransitionCoefficient child parent *
          physicalCollarRoleCharacter role child * 1 := by ring
    _ = physicalCollarTransitionCoefficient child parent *
          physicalCollarRoleCharacter role child *
            (star (physicalCollarRoleCharacter role parent) *
              physicalCollarRoleCharacter role parent) := by
          rw [star_physicalCollarRoleCharacter_mul_self]
    _ = physicalCollarTransitionCoefficient child parent *
          (physicalCollarRoleCharacter role child *
            star (physicalCollarRoleCharacter role parent)) *
          physicalCollarRoleCharacter role parent := by ring

/-- Operator form of the retained-fibre naturality square. -/
theorem physicalCollarCrossRoleIncidence_contact_naturality_operator
    (role : EEPPortRole) :
    (physicalCollarCrossRoleIncidenceLinear role).comp
        physicalCollarContactInflationLinear =
      (physicalCollarRoleTransportLinear role).comp
        (physicalCollarCrossRoleIncidenceLinear role) := by
  apply LinearMap.ext
  intro state
  exact physicalCollarCrossRoleIncidence_contact_naturality role state

/-- Recursive contact inflation, avoiding any large-depth frontier. -/
def physicalCollarContactInflationIterate :
    ℕ → PhysicalCollarSourceProfileState →
      PhysicalCollarSourceProfileState
  | 0 => id
  | depth + 1 =>
      physicalCollarContactInflationLinear ∘
        physicalCollarContactInflationIterate depth

/-- Recursive role transport on the same finite automaton. -/
def physicalCollarRoleTransportIterate
    (role : EEPPortRole) :
    ℕ → PhysicalCollarRoleProfileState →
      PhysicalCollarRoleProfileState
  | 0 => id
  | depth + 1 =>
      physicalCollarRoleTransportLinear role ∘
        physicalCollarRoleTransportIterate role depth

/-- The contact-fibre square commutes at every depth by structural
induction from the one-step theorem. -/
theorem physicalCollarCrossRoleIncidence_contact_naturality_iterate
    (role : EEPPortRole)
    (depth : ℕ)
    (state : PhysicalCollarSourceProfileState) :
    physicalCollarCrossRoleIncidenceLinear role
        (physicalCollarContactInflationIterate depth state) =
      physicalCollarRoleTransportIterate role depth
        (physicalCollarCrossRoleIncidenceLinear role state) := by
  induction depth with
  | zero => rfl
  | succ depth inductionHypothesis =>
      change
        physicalCollarCrossRoleIncidenceLinear role
            (physicalCollarContactInflationLinear
              (physicalCollarContactInflationIterate depth state)) =
          physicalCollarRoleTransportLinear role
            (physicalCollarRoleTransportIterate role depth
              (physicalCollarCrossRoleIncidenceLinear role state))
      rw [physicalCollarCrossRoleIncidence_contact_naturality,
        inductionHypothesis]

/-! ## Mandatory descent test to the raw AP signature -/

/-- Exact successor states, ordered by the fixed fifteen-state carrier. -/
def physicalCollarSuccessorStates
    (parent : PhysicalCollarState) : List PhysicalCollarState :=
  (List.ofFn fun child : PhysicalCollarState => child).filter
    fun child => decide (physicalCollarTransition child parent)

/-- Raw AP signatures seen after one contact refinement. -/
def physicalCollarSuccessorSignatureLedger
    (parent : PhysicalCollarState) :
    List (OrientedFaceGenerator × OrientedFaceGenerator) :=
  (physicalCollarSuccessorStates parent).map
    physicalCollarAPSignature

set_option maxHeartbeats 2000000 in
/-- The colliding raw states have different exact successor-signature
ledgers.  Collar memory is therefore dynamically load-bearing. -/
theorem collarCollision_successorSignatureLedger_ne :
    physicalCollarSuccessorSignatureLedger collarCollisionStateA ≠
      physicalCollarSuccessorSignatureLedger collarCollisionStateB := by
  decide

/-- A transition descends to raw AP signatures only if its complete
successor ledger is determined by the raw signature alone. -/
def ContactTransitionFactorsThroughRawAPSignature : Prop :=
  ∃ rawTransition :
      (OrientedFaceGenerator × OrientedFaceGenerator) →
        List (OrientedFaceGenerator × OrientedFaceGenerator),
    ∀ parent,
      physicalCollarSuccessorSignatureLedger parent =
        rawTransition (physicalCollarAPSignature parent)

/-- The exact contact substitution does not descend through the raw AP
signature.  The failure occurs already after one refinement step. -/
theorem not_contactTransitionFactorsThroughRawAPSignature :
    ¬ ContactTransitionFactorsThroughRawAPSignature := by
  rintro ⟨rawTransition, hfactor⟩
  apply collarCollision_successorSignatureLedger_ne
  calc
    physicalCollarSuccessorSignatureLedger collarCollisionStateA =
        rawTransition
          (physicalCollarAPSignature collarCollisionStateA) :=
      hfactor collarCollisionStateA
    _ = rawTransition
          (physicalCollarAPSignature collarCollisionStateB) := by
      rw [collarCollision_signature_eq]
    _ = physicalCollarSuccessorSignatureLedger collarCollisionStateB :=
      (hfactor collarCollisionStateB).symm

/-- Exact outcome of the K3 fibre-extension attempt. -/
structure PhysicalCollarFiberExtensionCertificate : Prop where
  oneStepNaturality :
    ∀ role,
      (physicalCollarCrossRoleIncidenceLinear role).comp
          physicalCollarContactInflationLinear =
        (physicalCollarRoleTransportLinear role).comp
          (physicalCollarCrossRoleIncidenceLinear role)
  allDepthNaturality :
    ∀ (role : EEPPortRole) (depth : ℕ)
      (state : PhysicalCollarSourceProfileState),
      physicalCollarCrossRoleIncidenceLinear role
          (physicalCollarContactInflationIterate depth state) =
        physicalCollarRoleTransportIterate role depth
          (physicalCollarCrossRoleIncidenceLinear role state)
  rawAPDescentFails :
    ¬ ContactTransitionFactorsThroughRawAPSignature

theorem physicalCollarFiberExtensionCertificate :
    PhysicalCollarFiberExtensionCertificate where
  oneStepNaturality :=
    physicalCollarCrossRoleIncidence_contact_naturality_operator
  allDepthNaturality :=
    physicalCollarCrossRoleIncidence_contact_naturality_iterate
  rawAPDescentFails :=
    not_contactTransitionFactorsThroughRawAPSignature

end


end NativeCanonicalEulerPhysicalCollarFiberExtension
end AnalyticEEP
end HatHull
end EEPRH
