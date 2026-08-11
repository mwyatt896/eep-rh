import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPFaceDrivenK4
import EEPRH.AnalyticEEP.NativeCanonicalEulerFusedHodgeDuhamelSourceAwareGreen

/-!
# Panel 5: the finite PSD gate on the face-driven collared carrier

Gate K4 removed the free edge variable and excluded the old silent
anti-diagonal.  This file now separates the two quadratic forms which must
not be conflated:

* the localized Hilbert Gram form `Re <u,u>`, which is automatically
  positive on every finite collared face profile; and
* the source-aware Dirichlet-to-Neumann form
  `Re <childProfile, sourceProfile>` on the face-driven kernel.

The second form is the one required by the audited RH route.  The exact
integral root-column test below is performed before complex completion.  It
shows that the face-driven restriction alone does not make that boundary
form positive: the authenticated phase-5 root refines to a nonzero child
column while it has no root self-loop, giving a strictly negative
child/source pairing.

Thus Panel 5 is initialized with its correct finite metric and exact
boundary matrix, but the claimed PSD implication is refuted at depth zero.
The final section distinguishes that one-ended candidate from the genuine
two-ended Green--Stokes balance.  Subtracting the return trace from the root
trace gives exactly twice the retained source norm, hence a universal finite
PSD theorem on the complete collared face carrier.  Identifying this finite
energy with the independently constructed canonical Duhamel energy still
requires a typed same-current intertwiner.
No continuous completion, Xi-zero premise, critical-line law, or RH theorem
is used.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPFaceDrivenK5

open scoped BigOperators RealInnerProductSpace
open NativeCanonicalEulerCollaredAPTwoComplex
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerCollaredAPFaceDrivenK4
open NativeCanonicalEulerPhysicalCollarFiberExtension
open NativeCanonicalEulerPhysicalCollarInclusionGate
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeDuhamelFiniteCarrier
open NativeCanonicalEulerFusedHodgeDuhamelPhysicalMixedTrace
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open CAPAPDirectedWords

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-! ## The genuine localized Hilbert Gram form -/

/-- Real part of the finite collared-face Hilbert pairing. -/
def collaredAPFaceRealPairing
    (left right : CollaredAPSourceProfileState) : ℝ :=
  ∑ face : CollaredAP2FaceGenerator,
    (inner ℂ (left face) (right face)).re

/-- Localized positive energy `Re <u,u>` on the complete 180-face carrier. -/
def collaredAPFaceGramEnergy
    (state : CollaredAPSourceProfileState) : ℝ :=
  collaredAPFaceRealPairing state state

theorem collaredAPFaceGramEnergy_eq_sum_norm_sq
    (state : CollaredAPSourceProfileState) :
    collaredAPFaceGramEnergy state =
      ∑ face : CollaredAP2FaceGenerator, ‖state face‖ ^ 2 := by
  unfold collaredAPFaceGramEnergy collaredAPFaceRealPairing
  apply Finset.sum_congr rfl
  intro face _
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)
    (state face)).symm

theorem collaredAPFaceGramEnergy_nonnegative
    (state : CollaredAPSourceProfileState) :
    0 ≤ collaredAPFaceGramEnergy state := by
  rw [collaredAPFaceGramEnergy_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The face-driven physical kernel at one finite depth. -/
structure FaceDrivenPhysicalKernelState (sigma tau : ℝ) where
  current : FaceDrivenCollaredAPK4Current sigma tau
  kernel : faceDrivenCollaredAPK4 current = 0

/-- The localized parent-profile Gram form on the physical kernel. -/
def faceDrivenPhysicalKernelGramEnergy
    {sigma tau : ℝ}
    (state : FaceDrivenPhysicalKernelState sigma tau) : ℝ :=
  collaredAPFaceGramEnergy state.current.parentProfile

theorem faceDrivenPhysicalKernelGramEnergy_nonnegative
    {sigma tau : ℝ}
    (state : FaceDrivenPhysicalKernelState sigma tau) :
    0 ≤ faceDrivenPhysicalKernelGramEnergy state :=
  collaredAPFaceGramEnergy_nonnegative state.current.parentProfile

/-- Every canonical finite depth lies in the restricted kernel. -/
def canonicalFaceDrivenPhysicalKernelState
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) : FaceDrivenPhysicalKernelState sigma tau where
  current := canonicalFaceDrivenCollaredAPK4Current cutoff depth
  kernel := faceDrivenCollaredAPK4_canonical_eq_zero cutoff depth

theorem canonicalFaceDrivenPhysicalKernelGramEnergy_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) :
    0 ≤ faceDrivenPhysicalKernelGramEnergy
      (canonicalFaceDrivenPhysicalKernelState cutoff depth) :=
  faceDrivenPhysicalKernelGramEnergy_nonnegative _

/-! ## The distinct DtN boundary form -/

/-- The RH-relevant finite child/source boundary pairing. -/
def faceDrivenDtNBoundaryPairing
    {sigma tau : ℝ}
    (current : FaceDrivenCollaredAPK4Current sigma tau) : ℝ :=
  collaredAPFaceRealPairing current.childProfile current.sourceProfile

/-- The face-driven hierarchy defect before using the kernel equation. -/
def faceDrivenSourceDefect
    {sigma tau : ℝ}
    (current : FaceDrivenCollaredAPK4Current sigma tau) :
    CollaredAPSourceProfileState :=
  current.parentProfile - current.childProfile

/-- Root trace paired with the hierarchy defect. -/
def faceDrivenRootSourceTrace
    {sigma tau : ℝ}
    (current : FaceDrivenCollaredAPK4Current sigma tau) : ℝ :=
  2 * collaredAPFaceRealPairing current.parentProfile
    (faceDrivenSourceDefect current)

/-- Return trace paired with the same hierarchy defect. -/
def faceDrivenReturnSourceTrace
    {sigma tau : ℝ}
    (current : FaceDrivenCollaredAPK4Current sigma tau) : ℝ :=
  2 * collaredAPFaceRealPairing current.childProfile
    (faceDrivenSourceDefect current)

/-- Correct two-ended Hilbert Green--Stokes energy. -/
def faceDrivenTwoEndedStokesEnergy
    {sigma tau : ℝ}
    (current : FaceDrivenCollaredAPK4Current sigma tau) : ℝ :=
  faceDrivenRootSourceTrace current -
    faceDrivenReturnSourceTrace current

/-- The two boundary traces differ by twice the Hilbert Gram energy of the
same hierarchy defect. -/
theorem faceDrivenTwoEndedStokesEnergy_eq_two_gram
    {sigma tau : ℝ}
    (current : FaceDrivenCollaredAPK4Current sigma tau) :
    faceDrivenTwoEndedStokesEnergy current =
      2 * collaredAPFaceGramEnergy (faceDrivenSourceDefect current) := by
  classical
  unfold faceDrivenTwoEndedStokesEnergy faceDrivenRootSourceTrace
    faceDrivenReturnSourceTrace faceDrivenSourceDefect
    collaredAPFaceGramEnergy collaredAPFaceRealPairing
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro face _
  simp only [Pi.sub_apply, inner_sub_left, Complex.sub_re]

/-- Universal Hilbert-space PSD theorem on the full face-driven carrier. -/
theorem faceDrivenTwoEndedStokesEnergy_nonnegative
    {sigma tau : ℝ}
    (current : FaceDrivenCollaredAPK4Current sigma tau) :
    0 ≤ faceDrivenTwoEndedStokesEnergy current := by
  rw [faceDrivenTwoEndedStokesEnergy_eq_two_gram]
  exact mul_nonneg (by norm_num)
    (collaredAPFaceGramEnergy_nonnegative (faceDrivenSourceDefect current))

/-- On the physical kernel, the retained source profile is definitionally
the same hierarchy defect used by the two-ended Green law. -/
theorem faceDrivenPhysicalKernel_sourceProfile_eq_defect
    {sigma tau : ℝ}
    (state : FaceDrivenPhysicalKernelState sigma tau) :
    state.current.sourceProfile = faceDrivenSourceDefect state.current := by
  have hrows := congrArg FaceDrivenCollaredAPK4Rows.hierarchyRow state.kernel
  funext face
  have hface := congrFun hrows face
  change
    -state.current.parentProfile face + state.current.childProfile face +
        state.current.sourceProfile face = 0 at hface
  change
    state.current.sourceProfile face =
      state.current.parentProfile face - state.current.childProfile face
  apply eq_sub_iff_add_eq.mpr
  apply sub_eq_zero.mp
  abel_nf at hface ⊢
  exact hface

/-- Same-current Green--Stokes energy, written with the actual source field
stored in a kernel current. -/
def faceDrivenPhysicalKernelStokesEnergy
    {sigma tau : ℝ}
    (state : FaceDrivenPhysicalKernelState sigma tau) : ℝ :=
  2 * collaredAPFaceRealPairing state.current.parentProfile
        state.current.sourceProfile -
    2 * collaredAPFaceRealPairing state.current.childProfile
        state.current.sourceProfile

theorem faceDrivenPhysicalKernelStokesEnergy_eq_twoEnded
    {sigma tau : ℝ}
    (state : FaceDrivenPhysicalKernelState sigma tau) :
    faceDrivenPhysicalKernelStokesEnergy state =
      faceDrivenTwoEndedStokesEnergy state.current := by
  unfold faceDrivenPhysicalKernelStokesEnergy
    faceDrivenTwoEndedStokesEnergy faceDrivenRootSourceTrace
    faceDrivenReturnSourceTrace
  rw [faceDrivenPhysicalKernel_sourceProfile_eq_defect state]

theorem faceDrivenPhysicalKernelStokesEnergy_eq_two_sourceGram
    {sigma tau : ℝ}
    (state : FaceDrivenPhysicalKernelState sigma tau) :
    faceDrivenPhysicalKernelStokesEnergy state =
      2 * collaredAPFaceGramEnergy state.current.sourceProfile := by
  rw [faceDrivenPhysicalKernelStokesEnergy_eq_twoEnded,
    faceDrivenTwoEndedStokesEnergy_eq_two_gram,
    faceDrivenPhysicalKernel_sourceProfile_eq_defect]

theorem faceDrivenPhysicalKernelStokesEnergy_nonnegative
    {sigma tau : ℝ}
    (state : FaceDrivenPhysicalKernelState sigma tau) :
    0 ≤ faceDrivenPhysicalKernelStokesEnergy state := by
  rw [faceDrivenPhysicalKernelStokesEnergy_eq_two_sourceGram]
  exact mul_nonneg (by norm_num)
    (collaredAPFaceGramEnergy_nonnegative state.current.sourceProfile)

/-- Canonical all-depth two-ended finite Stokes energy. -/
def canonicalFaceDrivenPhysicalKernelStokesEnergy
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) : ℝ :=
  faceDrivenPhysicalKernelStokesEnergy
    (canonicalFaceDrivenPhysicalKernelState cutoff depth)

theorem canonicalFaceDrivenPhysicalKernelStokesEnergy_nonnegative
    {sigma tau : ℝ}
    (cutoff : FusedHodgeThetaCutoff sigma tau)
    (depth : ℕ) :
    0 ≤ canonicalFaceDrivenPhysicalKernelStokesEnergy cutoff depth :=
  faceDrivenPhysicalKernelStokesEnergy_nonnegative _

/-- Exact scalar pairing on the integral 180-face skeleton. -/
def exactCollaredAPFacePairing
    (left right : ExactCollaredAPFaceState) : ℤ :=
  ∑ face : CollaredAP2FaceGenerator, left face * right face

/-- Pullback of the child/source boundary form along the face-driven graph
`child = S parent`, `source = parent - child`. -/
def exactFaceDrivenDtNBoundaryPairing
    (parent : ExactCollaredAPFaceState) : ℤ :=
  exactCollaredAPFacePairing
    (exactCollaredAPFaceInflation parent)
    (parent - exactCollaredAPFaceInflation parent)

/-- The exact finite PSD assertion which Panel 5 must test. -/
def FaceDrivenExactDtNIsPositiveSemidefinite : Prop :=
  ∀ parent : ExactCollaredAPFaceState,
    0 ≤ exactFaceDrivenDtNBoundaryPairing parent

/-! ## Exact phase-5 root-column test -/

abbrev phase5RootFace : CollaredAP2FaceGenerator :=
  canonicalPhase5CollaredAPFace

/-- The phase-5 root does not refine to itself in the collared cover. -/
theorem phase5RootFace_not_self_refines :
    ¬ CollaredAP2FaceRefines phase5RootFace phase5RootFace := by
  decide

@[simp]
theorem collaredSubstitution2Integral_phase5Root_self :
    collaredSubstitution2Integral phase5RootFace phase5RootFace = 0 := by
  simp [collaredSubstitution2Integral, phase5RootFace_not_self_refines]

/-- The exact phase-5 root has at least one authenticated collared child. -/
theorem exists_phase5RootFace_refined_child :
    ∃ child : CollaredAP2FaceGenerator,
      collaredSubstitution2Integral child phase5RootFace = 1 := by
  have htransition :
      physicalCollarTransition (3 : PhysicalCollarState)
        (0 : PhysicalCollarState) := by
    decide
  obtain ⟨frame, hframe⟩ :=
    (physicalCollarTransition_iff_exists_refinementFrame
      (3 : PhysicalCollarState) (0 : PhysicalCollarState)).mp htransition
  let child : CollaredAP2FaceGenerator :=
    (((3 : PhysicalCollarState), addLetterRotation 0 frame), 0)
  have hrefines : CollaredAP2FaceRefines child phase5RootFace := by
    refine ⟨rfl, frame, hframe, rfl⟩
  refine ⟨child, ?_⟩
  simp [collaredSubstitution2Integral, hrefines]

/-- Squared norm of the exact phase-5 substitution column. -/
def exactPhase5RootColumnEnergy : ℤ :=
  ∑ child : CollaredAP2FaceGenerator,
    (collaredSubstitution2Integral child phase5RootFace) ^ 2

theorem exactPhase5RootColumnEnergy_pos :
    0 < exactPhase5RootColumnEnergy := by
  obtain ⟨child, hchild⟩ := exists_phase5RootFace_refined_child
  have hone :
      0 < (collaredSubstitution2Integral child phase5RootFace) ^ 2 := by
    rw [hchild]
    norm_num
  unfold exactPhase5RootColumnEnergy
  exact Finset.sum_pos' (fun other _ =>
    sq_nonneg (collaredSubstitution2Integral other phase5RootFace))
    ⟨child, Finset.mem_univ child, hone⟩

@[simp]
theorem exactCollaredAPFaceInflation_phase5Delta
    (child : CollaredAP2FaceGenerator) :
    exactCollaredAPFaceInflation exactCanonicalCollaredAPFaceDelta child =
      collaredSubstitution2Integral child phase5RootFace := by
  simp [exactCollaredAPFaceInflation,
    exactCanonicalCollaredAPFaceDelta, phase5RootFace]

/-- The exact boundary pairing of the authenticated root delta is the
negative substitution-column energy. -/
theorem exactFaceDrivenDtNBoundaryPairing_phase5Delta :
    exactFaceDrivenDtNBoundaryPairing exactCanonicalCollaredAPFaceDelta =
      -exactPhase5RootColumnEnergy := by
  classical
  unfold exactFaceDrivenDtNBoundaryPairing exactCollaredAPFacePairing
    exactPhase5RootColumnEnergy
  have hinflation :
      exactCollaredAPFaceInflation exactCanonicalCollaredAPFaceDelta =
        fun child => collaredSubstitution2Integral child phase5RootFace := by
    funext child
    exact exactCollaredAPFaceInflation_phase5Delta child
  rw [hinflation]
  simp only [Pi.sub_apply, mul_sub]
  rw [Finset.sum_sub_distrib]
  have hfirst :
      (∑ face : CollaredAP2FaceGenerator,
        collaredSubstitution2Integral face phase5RootFace *
          exactCanonicalCollaredAPFaceDelta face) = 0 := by
    apply Finset.sum_eq_zero
    intro face _
    by_cases hface : face = phase5RootFace
    · subst face
      simp
    · simp [exactCanonicalCollaredAPFaceDelta, phase5RootFace, hface]
  rw [hfirst]
  simp only [zero_sub]
  congr 1

theorem exactFaceDrivenDtNBoundaryPairing_phase5Delta_neg :
    exactFaceDrivenDtNBoundaryPairing exactCanonicalCollaredAPFaceDelta < 0 := by
  rw [exactFaceDrivenDtNBoundaryPairing_phase5Delta]
  linarith [exactPhase5RootColumnEnergy_pos]

/-- Decisive Panel-5 result: removing the silent anti-diagonal does not by
itself make the source-aware DtN boundary matrix PSD. -/
theorem not_faceDrivenExactDtNIsPositiveSemidefinite :
    ¬ FaceDrivenExactDtNIsPositiveSemidefinite := by
  intro hpsd
  have hnonneg := hpsd exactCanonicalCollaredAPFaceDelta
  exact (not_lt_of_ge hnonneg)
    exactFaceDrivenDtNBoundaryPairing_phase5Delta_neg

/-! ## The source-aware Stokes stabilization audit -/

/-- Exact norm-square counterterm of the retained source profile.  Unlike an
ad hoc scalar correction, this term is already a quadratic form on the full
180-face domain. -/
def exactFaceDrivenSourceEnergy
    (parent : ExactCollaredAPFaceState) : ℤ :=
  let source := parent - exactCollaredAPFaceInflation parent
  exactCollaredAPFacePairing source source

/-! ### The genuine two-ended finite Green--Stokes form -/

/-- Root/source trace of the exact face-driven current.  The factor `2`
matches the normalization of the already proved Duhamel mixed-trace law. -/
def exactFaceDrivenRootSourceTrace
    (parent : ExactCollaredAPFaceState) : ℤ :=
  let source := parent - exactCollaredAPFaceInflation parent
  2 * exactCollaredAPFacePairing parent source

/-- Return/source trace of the same exact face-driven current. -/
def exactFaceDrivenReturnSourceTrace
    (parent : ExactCollaredAPFaceState) : ℤ :=
  let child := exactCollaredAPFaceInflation parent
  let source := parent - child
  2 * exactCollaredAPFacePairing child source

/-- The finite physical energy is the difference between the two boundary
traces of one current, not either boundary trace in isolation. -/
def exactFaceDrivenTwoEndedStokesEnergy
    (parent : ExactCollaredAPFaceState) : ℤ :=
  exactFaceDrivenRootSourceTrace parent -
    exactFaceDrivenReturnSourceTrace parent

/-- Exact finite Green--Stokes identity on the complete 180-face carrier. -/
theorem exactFaceDrivenTwoEndedStokesEnergy_eq_two_sourceEnergy
    (parent : ExactCollaredAPFaceState) :
    exactFaceDrivenTwoEndedStokesEnergy parent =
      2 * exactFaceDrivenSourceEnergy parent := by
  classical
  unfold exactFaceDrivenTwoEndedStokesEnergy
    exactFaceDrivenRootSourceTrace exactFaceDrivenReturnSourceTrace
    exactFaceDrivenSourceEnergy exactCollaredAPFacePairing
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro face _
  dsimp
  ring

theorem exactFaceDrivenSourceEnergy_nonnegative
    (parent : ExactCollaredAPFaceState) :
    0 ≤ exactFaceDrivenSourceEnergy parent := by
  classical
  unfold exactFaceDrivenSourceEnergy exactCollaredAPFacePairing
  exact Finset.sum_nonneg fun face _ =>
    mul_self_nonneg
      (parent face - exactCollaredAPFaceInflation parent face)

/-- Panel-5 finite PSD theorem for the correct two-ended physical form. -/
theorem exactFaceDrivenTwoEndedStokesEnergy_nonnegative
    (parent : ExactCollaredAPFaceState) :
    0 ≤ exactFaceDrivenTwoEndedStokesEnergy parent := by
  rw [exactFaceDrivenTwoEndedStokesEnergy_eq_two_sourceEnergy]
  exact mul_nonneg (by norm_num) (exactFaceDrivenSourceEnergy_nonnegative parent)

/-- Universal finite PSD statement for the two-ended face-driven form. -/
def FaceDrivenExactTwoEndedStokesIsPositiveSemidefinite : Prop :=
  ∀ parent : ExactCollaredAPFaceState,
    0 ≤ exactFaceDrivenTwoEndedStokesEnergy parent

theorem faceDrivenExactTwoEndedStokesIsPositiveSemidefinite :
    FaceDrivenExactTwoEndedStokesIsPositiveSemidefinite :=
  exactFaceDrivenTwoEndedStokesEnergy_nonnegative

/-- The older one-ended candidate: bare child/source response plus the
retained source norm.  It is kept as an audit object; the physical PSD form
above uses the difference of root and return traces. -/
def exactFaceDrivenSourceAwareStokesPairing
    (parent : ExactCollaredAPFaceState) : ℤ :=
  exactFaceDrivenDtNBoundaryPairing parent +
    exactFaceDrivenSourceEnergy parent

/-- Algebraic Green rewrite of the stabilized form. -/
theorem exactFaceDrivenSourceAwareStokesPairing_eq_parent_source
    (parent : ExactCollaredAPFaceState) :
    exactFaceDrivenSourceAwareStokesPairing parent =
      exactCollaredAPFacePairing parent
        (parent - exactCollaredAPFaceInflation parent) := by
  classical
  unfold exactFaceDrivenSourceAwareStokesPairing
    exactFaceDrivenDtNBoundaryPairing exactFaceDrivenSourceEnergy
    exactCollaredAPFacePairing
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro face _
  dsimp
  ring

/-- The authenticated root obstruction is repaired by the genuine source
term, with one unit of positive margin.  This is a local test only; it does
not assert positivity on every face profile. -/
theorem exactFaceDrivenSourceAwareStokesPairing_phase5Delta :
    exactFaceDrivenSourceAwareStokesPairing
        exactCanonicalCollaredAPFaceDelta = 1 := by
  classical
  rw [exactFaceDrivenSourceAwareStokesPairing_eq_parent_source]
  unfold exactCollaredAPFacePairing
  rw [Finset.sum_eq_single phase5RootFace]
  · simp [exactCanonicalCollaredAPFaceDelta,
      exactCollaredAPFaceInflation_phase5Delta,
      collaredSubstitution2Integral_phase5Root_self]
  · intro other _ hne
    simp [exactCanonicalCollaredAPFaceDelta, hne]
  · simp

/-- The proposed source-aware finite PSD gate, stated separately from the
already refuted bare DtN gate. -/
def FaceDrivenExactSourceAwareStokesIsPositiveSemidefinite : Prop :=
  ∀ parent : ExactCollaredAPFaceState,
    0 ≤ exactFaceDrivenSourceAwareStokesPairing parent

/-- A generic counterterm may be called a stabilizer only after it is proved
to dominate the boundary defect on every exact face profile. -/
def ExactFaceDrivenCountertermStabilizes
    (counterterm : ExactCollaredAPFaceState → ℤ) : Prop :=
  ∀ parent : ExactCollaredAPFaceState,
    0 ≤ exactFaceDrivenDtNBoundaryPairing parent + counterterm parent

/-- Any genuine stabilizer must at least cancel the exact phase-5 root
column defect.  This prevents a desired counterterm from being inserted by
name without the required finite inequality. -/
theorem counterterm_must_dominate_phase5RootColumnEnergy
    (counterterm : ExactCollaredAPFaceState → ℤ)
    (hstabilizes : ExactFaceDrivenCountertermStabilizes counterterm) :
    exactPhase5RootColumnEnergy ≤
      counterterm exactCanonicalCollaredAPFaceDelta := by
  have hroot := hstabilizes exactCanonicalCollaredAPFaceDelta
  rw [exactFaceDrivenDtNBoundaryPairing_phase5Delta] at hroot
  linarith

/-- The retained source norm passes the necessary root test strictly. -/
theorem exactFaceDrivenSourceEnergy_phase5Delta :
    exactFaceDrivenSourceEnergy exactCanonicalCollaredAPFaceDelta =
      exactPhase5RootColumnEnergy + 1 := by
  have hstokes :=
    exactFaceDrivenSourceAwareStokesPairing_phase5Delta
  unfold exactFaceDrivenSourceAwareStokesPairing at hstokes
  rw [exactFaceDrivenDtNBoundaryPairing_phase5Delta] at hstokes
  linarith

/-- The independently constructed fused Duhamel energy is positive.  This
is deliberately recorded beside, not equated to, the face-driven Stokes
form: a typed isometric trace/intertwining theorem is still required for
that transport. -/
theorem canonicalFusedDuhamelPhysicalEnergy_nonnegative
    (sigma tau : ℝ) (depth : ℕ) :
    0 ≤
      canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau depth :=
  canonicalFusedThetaDuhamelFinitePhysicalEnergy_nonnegative sigma tau depth

/-- Typed target for the remaining collared-to-Duhamel synthesis map.  The
map must be fixed and linear, preserve the complete 180-face Gram energy,
and carry the canonical collared hierarchy defect to the already proved
positive Duhamel occurrence defect.  `hierarchyDepth` records the permitted
cofinal synchronization of the two independently constructed refinements.
No inhabitant is declared in this file. -/
structure FaceDrivenDuhamelTraceIntertwiner where
  toLinearMap :
    CollaredAPSourceProfileState →ₗ[ℝ]
      PositiveThetaProfileOccurrenceHilbert 0
  hierarchyDepth : ℕ → ℕ
  gramPreserving :
    ∀ profile : CollaredAPSourceProfileState,
      ‖toLinearMap profile‖ ^ 2 = collaredAPFaceGramEnergy profile
  canonicalDefect :
    ∀ sigma tau : ℝ, ∀ n : ℕ,
      toLinearMap
          (canonicalFaceDrivenPhysicalKernelState
            (canonicalFusedHodgeThetaCutoffNat sigma tau n)
            (hierarchyDepth n)).current.sourceProfile =
        canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau n

/-- Any genuine typed intertwiner identifies the two independently proved
finite physical energies exactly. -/
theorem faceDrivenDuhamelTraceIntertwiner_energyAgreement
    (bridge : FaceDrivenDuhamelTraceIntertwiner)
    (sigma tau : ℝ) (n : ℕ) :
    canonicalFaceDrivenPhysicalKernelStokesEnergy
        (canonicalFusedHodgeThetaCutoffNat sigma tau n)
        (bridge.hierarchyDepth n) =
      canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau n := by
  rw [canonicalFaceDrivenPhysicalKernelStokesEnergy,
    faceDrivenPhysicalKernelStokesEnergy_eq_two_sourceGram,
    ← bridge.gramPreserving,
    bridge.canonicalDefect,
    canonicalFusedThetaDuhamelFinitePhysicalEnergy_eq_two_norm_sq]

/-- Honest post-K5 completion target.  Finite positivity is now a theorem;
the remaining datum is the typed collared-to-Duhamel intertwiner. -/
structure FaceDrivenSourceAwareStokesCompletionTarget : Prop where
  finitePSD : FaceDrivenExactTwoEndedStokesIsPositiveSemidefinite
  hasDuhamelIntertwiner : Nonempty FaceDrivenDuhamelTraceIntertwiner

/-- Finite-only Panel-5 verdict. -/
structure FaceDrivenK5FiniteVerdict : Prop where
  localizedGramPSD :
    ∀ state : CollaredAPSourceProfileState,
      0 ≤ collaredAPFaceGramEnergy state
  canonicalAllDepthGramPSD :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ),
      0 ≤ faceDrivenPhysicalKernelGramEnergy
        (canonicalFaceDrivenPhysicalKernelState cutoff depth)
  dtnMatrixNotPSD : ¬ FaceDrivenExactDtNIsPositiveSemidefinite
  exactTwoEndedPSD : FaceDrivenExactTwoEndedStokesIsPositiveSemidefinite
  hilbertTwoEndedPSD :
    ∀ {sigma tau : ℝ}
      (current : FaceDrivenCollaredAPK4Current sigma tau),
      0 ≤ faceDrivenTwoEndedStokesEnergy current
  kernelSameCurrentEnergyIdentity :
    ∀ {sigma tau : ℝ}
      (state : FaceDrivenPhysicalKernelState sigma tau),
      faceDrivenPhysicalKernelStokesEnergy state =
        2 * collaredAPFaceGramEnergy state.current.sourceProfile
  canonicalAllDepthStokesPSD :
    ∀ {sigma tau : ℝ}
      (cutoff : FusedHodgeThetaCutoff sigma tau) (depth : ℕ),
      0 ≤ canonicalFaceDrivenPhysicalKernelStokesEnergy cutoff depth
  sourceAwareRootRepaired :
    exactFaceDrivenSourceAwareStokesPairing
        exactCanonicalCollaredAPFaceDelta = 1
  duhamelEnergyPositive :
    ∀ sigma tau : ℝ, ∀ depth : ℕ,
      0 ≤
        canonicalFusedThetaDuhamelFinitePhysicalEnergy sigma tau depth

theorem faceDrivenK5FiniteVerdict : FaceDrivenK5FiniteVerdict where
  localizedGramPSD := collaredAPFaceGramEnergy_nonnegative
  canonicalAllDepthGramPSD :=
    canonicalFaceDrivenPhysicalKernelGramEnergy_nonnegative
  dtnMatrixNotPSD := not_faceDrivenExactDtNIsPositiveSemidefinite
  exactTwoEndedPSD := faceDrivenExactTwoEndedStokesIsPositiveSemidefinite
  hilbertTwoEndedPSD := faceDrivenTwoEndedStokesEnergy_nonnegative
  kernelSameCurrentEnergyIdentity :=
    faceDrivenPhysicalKernelStokesEnergy_eq_two_sourceGram
  canonicalAllDepthStokesPSD :=
    canonicalFaceDrivenPhysicalKernelStokesEnergy_nonnegative
  sourceAwareRootRepaired :=
    exactFaceDrivenSourceAwareStokesPairing_phase5Delta
  duhamelEnergyPositive := canonicalFusedDuhamelPhysicalEnergy_nonnegative

end

end NativeCanonicalEulerCollaredAPFaceDrivenK5
end AnalyticEEP
end HatHull
end EEPRH
