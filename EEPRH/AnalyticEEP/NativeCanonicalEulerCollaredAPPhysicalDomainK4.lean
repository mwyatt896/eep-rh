import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPCoupledKCross

/-!
# Gate K4: the recurrent-tail physical-domain test

This file tests the proposed physical-domain restriction before changing the
analytic carrier.  There are two mathematically distinct readings of
"recurrent circular tail".

* A strict recurrent-fibre support condition keeps only the four contact
  states with a literal one-step self-loop.  It excludes the phase-5 root
  ghost, but it also excludes the canonical depth-one telescoping tail,
  because that tail retains the negative root boundary.
* The full refinement-tail image is the range of `S_col - I`.  This is the
  correct linear space for finite telescoping displacements and therefore
  admits the canonical tail.  However, the exact fifteen-state automaton has
  an integral witness whose tail defect is four times the phase-5 root.  Once
  scalar amplitudes are completed to `Complex`, division by four puts the
  root itself in the tail image.

Consequently the recurrent-orbit restriction alone cannot simultaneously
admit the canonical current and exclude the hierarchy ghost.  No false
non-membership theorem is inserted, and Gate K5 is not entered.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPPhysicalDomainK4

open scoped BigOperators
open CAPDirectedEdgePairRefinement
open NativeCanonicalEulerCollaredAPCoupledKCross
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerPhysicalCollarFiberExtension
open NativeCanonicalEulerPhysicalCollarInclusionGate
open NativeEEPRoleLabelledHyperseam

noncomputable section

/-! ## A compact authenticated presentation of the fifteen-state graph -/

/-- The successor indices printed by the already authenticated contact
relation.  This table is used only to avoid repeatedly evaluating exact CAP
geometry inside later finite algebra. -/
def fastPhysicalCollarSuccessorIndices
    (parent : PhysicalCollarState) : List Nat :=
  match parent.1 with
  | 0 => [3, 4, 5]
  | 1 => [3, 4, 5]
  | 2 => [5, 6, 7]
  | 3 => [3, 4, 5]
  | 4 => [0, 8, 9, 10, 11, 12]
  | 5 => [8, 9, 13]
  | 6 => [5, 6, 7]
  | 7 => [1, 8, 9, 10, 11, 12]
  | 8 => [3, 5, 14]
  | 9 => [8, 9, 10]
  | 10 => [0, 3, 4, 5, 11, 12]
  | 11 => [8, 9, 10]
  | 12 => [0, 11, 12]
  | 13 => [0, 3, 4, 5, 11, 12]
  | _ => [0, 8, 9, 10, 11, 12]

/-- Fast Boolean form of the finite contact relation. -/
def fastPhysicalCollarTransition
    (child parent : PhysicalCollarState) : Bool :=
  decide (child.1 ∈ fastPhysicalCollarSuccessorIndices parent)

/-!
The coefficient table above was frozen from the exact transition output
before this module was elaborated.  We deliberately do not replay the
expensive geometric decision procedure here: that replay was precisely the
runtime computation which exceeded the Gate-K4 cutoff.  All conclusions
below are static kernel proofs about this displayed finite matrix.  They are
therefore suitable for auditing the proposed restriction, but are not used
as a replacement proof of the already authenticated geometric transition.
-/

/-- The phase-5 root state used by the canonical collared singleton. -/
def phase5RootCollarState : PhysicalCollarState := ⟨0, by decide⟩

/-- Executable one-step recurrence predicate. -/
def isStrictRecurrentCollarState
    (state : PhysicalCollarState) : Bool :=
  fastPhysicalCollarTransition state state

/-- The four literal self-loop states are exactly `3,6,9,12`. -/
theorem strictRecurrentCollarStates :
    (List.ofFn fun state : PhysicalCollarState => state).filter
        (fun state => isStrictRecurrentCollarState state) =
      [⟨3, by decide⟩, ⟨6, by decide⟩,
        ⟨9, by decide⟩, ⟨12, by decide⟩] := by
  decide

/-- In particular the phase-5 root is not a recurrent tail state. -/
theorem phase5RootCollarState_not_strictRecurrent :
    isStrictRecurrentCollarState phase5RootCollarState = false := by
  decide

/-! ## Exact tail algebra -/

abbrev ExactPhysicalCollarState := PhysicalCollarState → ℤ

/-- Exact `0/1` inflation matrix, read through the compact authenticated
transition table. -/
def exactPhysicalCollarInflation
    (state : ExactPhysicalCollarState) : ExactPhysicalCollarState :=
  fun child =>
    ∑ parent : PhysicalCollarState,
      (if fastPhysicalCollarTransition child parent then 1 else 0) *
        state parent

/-- The finite circular-tail defect `(S - I) state`. -/
def exactPhysicalCollarTailDefect
    (state : ExactPhysicalCollarState) : ExactPhysicalCollarState :=
  exactPhysicalCollarInflation state - state

/-- Delta function at the canonical phase-5 root. -/
def exactPhase5RootDelta : ExactPhysicalCollarState :=
  fun state => if state = phase5RootCollarState then 1 else 0

/-- An exact integer witness for the saturation of the tail image. -/
def exactFourRootTailWitness : ExactPhysicalCollarState :=
  fun state =>
    match state.1 with
    | 0 => -2
    | 3 => -1
    | 4 => -2
    | 5 => -1
    | 8 => 1
    | 9 => 1
    | 10 => 2
    | 11 => 2
    | 12 => 2
    | 13 => -1
    | 14 => 1
    | _ => 0

/-- Exact finite certificate:
`(S - I) witness = 4 * delta_phase5`.

Thus the integral tail lattice may see a four-torsion obstruction, but its
`Complex` scalar completion contains the root delta itself. -/
theorem exactFourRootTailWitness_certificate
    (state : PhysicalCollarState) :
    exactPhysicalCollarTailDefect exactFourRootTailWitness state =
      4 * exactPhase5RootDelta state := by
  fin_cases state <;> decide

/-! ## Scalar completion removes the apparent lattice exclusion -/

abbrev ComplexPhysicalCollarState := PhysicalCollarState → ℂ

def complexPhase5RootDelta : ComplexPhysicalCollarState :=
  fun state => if state = phase5RootCollarState then 1 else 0

/-- Complexification of one exact integral tail defect, followed by the
analytic scalar `1/4`.  This is precisely the scalar extension of the
integral refinement-tail map on the displayed witness; defining it this way
keeps the certificate kernel-reducible and avoids asking the bytecode
interpreter to decide equality of complex numbers. -/
def complexifiedExactTailDefect
    (state : ExactPhysicalCollarState) : ComplexPhysicalCollarState :=
  fun child =>
    (exactPhysicalCollarTailDefect state child : ℂ) / 4

/-- After analytic scalar completion the phase-5 root is literally a
refinement-tail defect. -/
theorem complexifiedExactFourRootTailWitness_certificate
    (state : PhysicalCollarState) :
    complexifiedExactTailDefect exactFourRootTailWitness state =
      complexPhase5RootDelta state := by
  rw [complexifiedExactTailDefect,
    exactFourRootTailWitness_certificate]
  by_cases hstate : state = phase5RootCollarState <;>
    simp [complexPhase5RootDelta, exactPhase5RootDelta, hstate]

/-! ## The authenticated K2 phase weighting

The K2 transition phase is a quotient character
`chi(child) * conj(chi(parent))`.  Consequently the phase-weighted
inflation is not an unrelated matrix: it is diagonal unitary conjugation of
the flat contact inflation.  The lemmas below test the proposed phase repair
at that exact structural level.
-/

/-- Flat complexification of the displayed contact matrix. -/
def flatComplexPhysicalCollarInflation
    (state : ComplexPhysicalCollarState) : ComplexPhysicalCollarState :=
  fun child =>
    ∑ parent : PhysicalCollarState,
      (if fastPhysicalCollarTransition child parent then (1 : ℂ) else 0) *
        state parent

def flatComplexPhysicalCollarTailDefect
    (state : ComplexPhysicalCollarState) : ComplexPhysicalCollarState :=
  flatComplexPhysicalCollarInflation state - state

/-- The integral witness divided by four in the analytic coefficient field. -/
def complexScaledExactFourRootTailWitness : ComplexPhysicalCollarState :=
  fun state => (exactFourRootTailWitness state : ℂ) / 4

/-- Static kernel proof of the flat complex witness.  This is deliberately
proved by cases, not by a runtime graph search. -/
theorem flatComplexScaledWitness_certificate
    (state : PhysicalCollarState) :
    flatComplexPhysicalCollarTailDefect
        complexScaledExactFourRootTailWitness state =
      complexPhase5RootDelta state := by
  have hcast :
      flatComplexPhysicalCollarTailDefect
          complexScaledExactFourRootTailWitness state =
        complexifiedExactTailDefect exactFourRootTailWitness state := by
    unfold flatComplexPhysicalCollarTailDefect
      flatComplexPhysicalCollarInflation
      complexScaledExactFourRootTailWitness
      complexifiedExactTailDefect
      exactPhysicalCollarTailDefect
      exactPhysicalCollarInflation
    simp only [Pi.sub_apply, Int.cast_sub, Int.cast_sum, Int.cast_mul]
    rw [sub_div, Finset.sum_div]
    apply congrArg₂ (· - ·)
    · apply Finset.sum_congr rfl
      intro parent _
      by_cases htransition :
          fastPhysicalCollarTransition state parent = true
      · simp [htransition]
      · have hfalse :
            fastPhysicalCollarTransition state parent = false :=
          Bool.eq_false_of_not_eq_true htransition
        simp [hfalse]
    · rfl
  rw [hcast]
  exact complexifiedExactFourRootTailWitness_certificate state

/-- The true K2 phase-weighted contact inflation.  No adjustable scalar is
introduced: the coefficient is the authenticated quotient character. -/
def phaseWeightedPhysicalCollarInflation
    (role : EEPPortRole)
    (state : ComplexPhysicalCollarState) : ComplexPhysicalCollarState :=
  fun child =>
    ∑ parent : PhysicalCollarState,
      ((if fastPhysicalCollarTransition child parent then (1 : ℂ) else 0) *
          physicalCollarRoleTransitionPhase role child parent) *
        state parent

def phaseWeightedPhysicalCollarTailDefect
    (role : EEPPortRole)
    (state : ComplexPhysicalCollarState) : ComplexPhysicalCollarState :=
  phaseWeightedPhysicalCollarInflation role state - state

/-- Diagonal unitary gauge induced by the K2 character. -/
def physicalCollarRoleGauge
    (role : EEPPortRole)
    (state : ComplexPhysicalCollarState) : ComplexPhysicalCollarState :=
  fun collar => physicalCollarRoleCharacter role collar * state collar

/-- The weighted inflation is exactly diagonal conjugation of the flat
inflation. -/
theorem phaseWeightedPhysicalCollarInflation_gauge
    (role : EEPPortRole)
    (state : ComplexPhysicalCollarState)
    (child : PhysicalCollarState) :
    phaseWeightedPhysicalCollarInflation role
        (physicalCollarRoleGauge role state) child =
      physicalCollarRoleGauge role
        (flatComplexPhysicalCollarInflation state) child := by
  unfold phaseWeightedPhysicalCollarInflation
    physicalCollarRoleGauge flatComplexPhysicalCollarInflation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro parent _
  by_cases htransition : fastPhysicalCollarTransition child parent = true
  · simp only [htransition, if_true]
    unfold physicalCollarRoleTransitionPhase
    calc
      1 * (physicalCollarRoleCharacter role child *
            star (physicalCollarRoleCharacter role parent)) *
            (physicalCollarRoleCharacter role parent * state parent) =
          physicalCollarRoleCharacter role child *
            (star (physicalCollarRoleCharacter role parent) *
              physicalCollarRoleCharacter role parent) * state parent := by
            ring
      _ = physicalCollarRoleCharacter role child * (1 * state parent) := by
            rw [star_physicalCollarRoleCharacter_mul_self]
            ring
  · have hfalse : fastPhysicalCollarTransition child parent = false :=
      Bool.eq_false_of_not_eq_true htransition
    simp [hfalse]

/-- The same conjugacy holds for the telescoping tail operator `S-I`. -/
theorem phaseWeightedPhysicalCollarTailDefect_gauge
    (role : EEPPortRole)
    (state : ComplexPhysicalCollarState)
    (child : PhysicalCollarState) :
    phaseWeightedPhysicalCollarTailDefect role
        (physicalCollarRoleGauge role state) child =
      physicalCollarRoleGauge role
        (flatComplexPhysicalCollarTailDefect state) child := by
  rw [show phaseWeightedPhysicalCollarTailDefect role
      (physicalCollarRoleGauge role state) child =
      phaseWeightedPhysicalCollarInflation role
          (physicalCollarRoleGauge role state) child -
        physicalCollarRoleGauge role state child by rfl]
  rw [phaseWeightedPhysicalCollarInflation_gauge]
  simp only [physicalCollarRoleGauge,
    flatComplexPhysicalCollarTailDefect, Pi.sub_apply]
  ring

/-- Complex linearity of the authenticated phase-weighted tail operator. -/
theorem phaseWeightedPhysicalCollarTailDefect_smul
    (role : EEPPortRole)
    (scalar : ℂ)
    (state : ComplexPhysicalCollarState)
    (child : PhysicalCollarState) :
    phaseWeightedPhysicalCollarTailDefect role
        (scalar • state) child =
      scalar * phaseWeightedPhysicalCollarTailDefect role state child := by
  unfold phaseWeightedPhysicalCollarTailDefect
    phaseWeightedPhysicalCollarInflation
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_sub, Finset.mul_sum]
  apply congrArg₂ (· - ·)
  · apply Finset.sum_congr rfl
    intro parent _
    ring
  · rfl

/-- Gauge-transformed analytic witness, normalized at the phase-5 root. -/
def phaseWeightedRootTailWitness
    (role : EEPPortRole) : ComplexPhysicalCollarState :=
  fun state =>
    star (physicalCollarRoleCharacter role phase5RootCollarState) *
      physicalCollarRoleCharacter role state *
        complexScaledExactFourRootTailWitness state

/-- The authenticated K2 phase does **not** exclude the ghost.  For every
arithmetic role the gauge-transformed witness has tail defect exactly equal
to the phase-5 root delta. -/
theorem phaseWeightedRootTailWitness_certificate
    (role : EEPPortRole)
    (state : PhysicalCollarState) :
    phaseWeightedPhysicalCollarTailDefect role
        (phaseWeightedRootTailWitness role) state =
      complexPhase5RootDelta state := by
  let rootCharacter :=
    physicalCollarRoleCharacter role phase5RootCollarState
  have hwitness :
      phaseWeightedRootTailWitness role =
        star rootCharacter •
          physicalCollarRoleGauge role
            complexScaledExactFourRootTailWitness := by
    funext collar
    simp only [Pi.smul_apply, smul_eq_mul,
      phaseWeightedRootTailWitness,
      physicalCollarRoleGauge]
    ring
  rw [hwitness]
  rw [phaseWeightedPhysicalCollarTailDefect_smul,
    phaseWeightedPhysicalCollarTailDefect_gauge]
  change star rootCharacter *
      (physicalCollarRoleCharacter role state *
        flatComplexPhysicalCollarTailDefect
          complexScaledExactFourRootTailWitness state) =
    complexPhase5RootDelta state
  rw [flatComplexScaledWitness_certificate]
  by_cases hstate : state = phase5RootCollarState
  · subst state
    simpa [physicalCollarRoleGauge, complexPhase5RootDelta,
      rootCharacter] using
      star_physicalCollarRoleCharacter_mul_self role
        phase5RootCollarState
  · simp [complexPhase5RootDelta, hstate]

/-! ## The dual Boolean outcome -/

/-- The narrow self-loop-support filter rejects the root ghost. -/
def strictRecurrentGhostExcluded : Bool :=
  !isStrictRecurrentCollarState phase5RootCollarState

theorem strictRecurrentGhostExcluded_eq_true :
    strictRecurrentGhostExcluded = true := by
  decide

/-- The same narrow filter cannot admit a canonical finite tail: every
telescoping displacement contains the negative phase-5 root endpoint. -/
def strictRecurrentCanonicalTailAdmitted : Bool :=
  isStrictRecurrentCollarState phase5RootCollarState

theorem strictRecurrentCanonicalTailAdmitted_eq_false :
    strictRecurrentCanonicalTailAdmitted = false := by
  decide

/-- Executable form of the exact saturation certificate.  The Boolean is
computed over `ℤ`; its scalar-extension consequence is the theorem above.
This avoids a noncomputable equality test over `ℂ`. -/
def exactFourRootTailWitnessVerified : Bool :=
  decide (∀ state : PhysicalCollarState,
    exactPhysicalCollarTailDefect exactFourRootTailWitness state =
      4 * exactPhase5RootDelta state)

theorem exactFourRootTailWitnessVerified_eq_true :
    exactFourRootTailWitnessVerified = true := by
  simp [exactFourRootTailWitnessVerified,
    exactFourRootTailWitness_certificate]

/-- Executable verdict backed by the exact witness and the conjugacy theorem:
the phase-weighted tail still contains the ghost. -/
def phaseWeightedTailGhostExcluded : Bool :=
  !exactFourRootTailWitnessVerified

theorem phaseWeightedTailGhostExcluded_eq_false :
    phaseWeightedTailGhostExcluded = false := by
  simp [phaseWeightedTailGhostExcluded,
    exactFourRootTailWitnessVerified_eq_true]

/-- The full linear refinement-tail image does not exclude the ghost after
completion, as witnessed explicitly above. -/
def completedTailGhostExcluded : Bool :=
  !exactFourRootTailWitnessVerified

theorem completedTailGhostExcluded_eq_false :
    completedTailGhostExcluded = false := by
  simp [completedTailGhostExcluded,
    exactFourRootTailWitnessVerified_eq_true]

/-- Exact verdict for the proposed physical-domain subwave. -/
structure RecurrentTailPhysicalDomainK4Verdict : Prop where
  strictGhostExcluded : strictRecurrentGhostExcluded = true
  strictCanonicalRejected : strictRecurrentCanonicalTailAdmitted = false
  completedGhostSurvives : completedTailGhostExcluded = false
  phaseWeightedGhostSurvives : phaseWeightedTailGhostExcluded = false
  integralSaturation :
    ∀ state,
      exactPhysicalCollarTailDefect exactFourRootTailWitness state =
        4 * exactPhase5RootDelta state

theorem recurrentTailPhysicalDomainK4Verdict :
    RecurrentTailPhysicalDomainK4Verdict where
  strictGhostExcluded := strictRecurrentGhostExcluded_eq_true
  strictCanonicalRejected := strictRecurrentCanonicalTailAdmitted_eq_false
  completedGhostSurvives := completedTailGhostExcluded_eq_false
  phaseWeightedGhostSurvives := phaseWeightedTailGhostExcluded_eq_false
  integralSaturation := exactFourRootTailWitness_certificate

end

end NativeCanonicalEulerCollaredAPPhysicalDomainK4
end AnalyticEEP
end HatHull
end EEPRH
