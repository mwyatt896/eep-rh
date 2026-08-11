import EEPRH.AnalyticEEP.NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61

/-!
# Gate K6.2: structural commutation audit

This file checks the proposed collared--Duhamel commuting square against the
exact maps compiled in K6.1.

There are two independent, genuinely commuting motions:

* logarithmic translation of the complete continuous coefficient profile;
* collared AP substitution of the 180 face coordinates.

The first acts fibrewise and the second acts on the face index.  They commute
at every depth, with all substitution coefficients, orientations, and chiral
data left unchanged.

The stronger diagonal square requested in the original K6.2 plan does not
hold for the K6.1 seed synthesis.  One collared substitution sends a nonzero
seed profile to the authenticated phase-5 child face, whereas the K6.1 range
contains only seed-face singletons.  Consequently the substituted state is
not in `PhysicalCollaredDuhamelSpace`, and the expression
`collaredToDuhamelIntertwiner (S2_col x)` is not well-typed on that range.

This is a finite support obstruction, not an analytic or scalar-normalization
problem.  No Xi zero, admission, critical-line, or RH premise occurs.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerCollaredAPDuhamelCommutationK62

open NativeCanonicalEulerCollaredAPDuhamelCoherentPhysicalSynthesisK61
open NativeCanonicalEulerCollaredAPDuhamelGeneratorFeasibilityK60C
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerCollaredAPTwoComplex
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeInteriorEquation
open NativeContinuousThetaCAPHilbertCarrier
open NativeThetaProfileLogShift

noncomputable section

set_option maxRecDepth 100000

/-! ## The actual bounded continuous Duhamel scale transport -/

/-- The project's fixed logarithmic theta/Duhamel transport, bundled as a
continuous complex-linear map. -/
def continuousDuhamelScaleTransport (a : ℝ) :
    ContinuousThetaCAPCoefficientHilbert →L[ℂ]
      ContinuousThetaCAPCoefficientHilbert :=
  (thetaProfileLogShiftEquiv a).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem continuousDuhamelScaleTransport_apply
    (a : ℝ) (profile : ContinuousThetaCAPCoefficientHilbert) :
    continuousDuhamelScaleTransport a profile =
      thetaProfileLogShift a profile :=
  rfl

/-- Fibrewise transport on all 180 collared faces.  It changes no contact
state, frame, incident side, orientation sign, or substitution coefficient. -/
def collaredAPFacewiseDuhamelTransport (a : ℝ) :
    CollaredAPSourceProfileState →L[ℂ] CollaredAPSourceProfileState :=
  ContinuousLinearMap.pi fun face =>
    (continuousDuhamelScaleTransport a).comp
      (ContinuousLinearMap.proj face)

@[simp]
theorem collaredAPFacewiseDuhamelTransport_apply
    (a : ℝ) (state : CollaredAPSourceProfileState)
    (face : CollaredAP2FaceGenerator) :
    collaredAPFacewiseDuhamelTransport a state face =
      thetaProfileLogShift a (state face) :=
  rfl

/-! ## The two motions genuinely commute -/

/-- Generator-level form of the honest square: a fibre shift can be moved
through the literal collared substitution sum without changing any
coefficient. -/
theorem collaredAPTopologicalInflation_facewiseDuhamel_generator
    (a : ℝ) (state : CollaredAPSourceProfileState)
    (child : CollaredAP2FaceGenerator) :
    collaredAPFacewiseDuhamelTransport a
        (collaredAPTopologicalInflationLinear state) child =
      collaredAPTopologicalInflationLinear
        (collaredAPFacewiseDuhamelTransport a state) child := by
  change
    thetaProfileLogShift a
        (∑ parent : CollaredAP2FaceGenerator,
          collaredAPSubstitutionCoefficient child parent • state parent) =
      ∑ parent : CollaredAP2FaceGenerator,
        collaredAPSubstitutionCoefficient child parent •
          thetaProfileLogShift a (state parent)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro parent _
  exact (map_smul (thetaProfileLogShift a)
    (collaredAPSubstitutionCoefficient child parent) (state parent))

/-- Complex-linear global extension of the generator calculation. -/
theorem collaredAPTopologicalInflation_facewiseDuhamel
    (a : ℝ) (state : CollaredAPSourceProfileState) :
    collaredAPFacewiseDuhamelTransport a
        (collaredAPTopologicalInflationLinear state) =
      collaredAPTopologicalInflationLinear
        (collaredAPFacewiseDuhamelTransport a state) := by
  funext child
  exact collaredAPTopologicalInflation_facewiseDuhamel_generator
    a state child

/-- The same structural square at every collared hierarchy depth. -/
theorem collaredAPTopologicalInflationIterate_facewiseDuhamel
    (a : ℝ) (depth : ℕ) (state : CollaredAPSourceProfileState) :
    collaredAPFacewiseDuhamelTransport a
        (collaredAPTopologicalInflationIterate depth state) =
      collaredAPTopologicalInflationIterate depth
        (collaredAPFacewiseDuhamelTransport a state) := by
  induction depth with
  | zero => rfl
  | succ depth inductionHypothesis =>
      change
        collaredAPFacewiseDuhamelTransport a
            (collaredAPTopologicalInflationLinear
              (collaredAPTopologicalInflationIterate depth state)) =
          collaredAPTopologicalInflationLinear
            (collaredAPTopologicalInflationIterate depth
              (collaredAPFacewiseDuhamelTransport a state))
      rw [collaredAPTopologicalInflation_facewiseDuhamel,
        inductionHypothesis]

/-- K6.1 synthesis is natural for fibre transport itself. -/
theorem collaredDuhamelSynthesis_scaleTransport
    (a : ℝ) (profile : ContinuousThetaCAPCoefficientHilbert) :
    collaredDuhamelSynthesis
        (continuousDuhamelScaleTransport a profile) =
      collaredAPFacewiseDuhamelTransport a
        (collaredDuhamelSynthesis profile) := by
  funext face
  by_cases hface : face = primaryK60CParentFace
  · subst face
    simp [collaredDuhamelSynthesis_apply,
      canonicalCollaredAPSingleton, primaryK60CParentFace]
  · simp [collaredDuhamelSynthesis_apply,
      canonicalCollaredAPSingleton, hface]

/-- The scale-port commuting rectangle after any number of literal collared
substitutions.  This is the strongest square supported by the current
carrier without identifying the two independent motions. -/
theorem collaredDuhamelSynthesis_scaleTransport_allDepth
    (a : ℝ) (depth : ℕ)
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    collaredAPTopologicalInflationIterate depth
        (collaredDuhamelSynthesis
          (continuousDuhamelScaleTransport a profile)) =
      collaredAPFacewiseDuhamelTransport a
        (collaredAPTopologicalInflationIterate depth
          (collaredDuhamelSynthesis profile)) := by
  rw [collaredDuhamelSynthesis_scaleTransport]
  exact
    (collaredAPTopologicalInflationIterate_facewiseDuhamel
      a depth (collaredDuhamelSynthesis profile)).symm

/-- The fixed affine theta-source port satisfies the same lossless
bicommutation law.  This statement retains the source profile; it does not
replace it by zero or a homogeneous two-term model. -/
theorem fixedAffineThetaSource_transport_allDepth
    {sigma tau : ℝ} (cutoff : FusedHodgeThetaCutoff sigma tau)
    (a : ℝ) (depth : ℕ) :
    collaredAPTopologicalInflationIterate depth
        (collaredDuhamelSynthesis
          (continuousDuhamelScaleTransport a
            (fusedThetaSourceProfile cutoff))) =
      collaredAPFacewiseDuhamelTransport a
        (canonicalCollaredAPSourceProfile cutoff depth) := by
  simpa [canonicalCollaredAPSourceProfile,
    collaredDuhamelSynthesis_apply] using
    (collaredDuhamelSynthesis_scaleTransport_allDepth
      a depth (fusedThetaSourceProfile cutoff))

/-! ## Finite obstruction to the proposed diagonal square -/

theorem primaryK60CChildFace_ne_parent :
    primaryK60CChildFace ≠ primaryK60CParentFace := by
  decide

/-- The exact child coordinate produced by one substitution of a seed
singleton.  Its coefficient is the authenticated integer `1`. -/
theorem collaredAPTopologicalInflation_singleton_primaryChild
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    collaredAPTopologicalInflationLinear
        (collaredDuhamelSynthesis profile) primaryK60CChildFace =
      profile := by
  change
    (∑ parent : CollaredAP2FaceGenerator,
      collaredAPSubstitutionCoefficient primaryK60CChildFace parent •
        canonicalCollaredAPSingleton profile parent) = profile
  rw [Finset.sum_eq_single primaryK60CParentFace]
  · simp [collaredAPSubstitutionCoefficient,
      canonicalCollaredAPSingleton, primaryK60CParentFace]
  · intro parent _ hparent
    simp [canonicalCollaredAPSingleton, hparent]
  · simp

/-- The K6.1 seed synthesis has zero at the authenticated child, regardless
of which continuous profile is inserted. -/
theorem collaredDuhamelSynthesis_primaryChild
    (profile : ContinuousThetaCAPCoefficientHilbert) :
    collaredDuhamelSynthesis profile primaryK60CChildFace = 0 := by
  simp [collaredDuhamelSynthesis_apply, canonicalCollaredAPSingleton,
    primaryK60CChildFace_ne_parent]

/-- The advertised diagonal generator square is false for every nonzero
profile and for every bounded fibre transport parameter.  The failure is
already visible at one authenticated child coordinate. -/
theorem not_collaredDuhamelSynthesis_scaleTransport_eq_topologicalInflation
    (a : ℝ) (profile : ContinuousThetaCAPCoefficientHilbert)
    (hprofile : profile ≠ 0) :
    collaredDuhamelSynthesis
        (continuousDuhamelScaleTransport a profile) ≠
      collaredAPTopologicalInflationLinear
        (collaredDuhamelSynthesis profile) := by
  intro heq
  have hchild := congrArg
    (fun state : CollaredAPSourceProfileState =>
      state primaryK60CChildFace) heq
  rw [collaredDuhamelSynthesis_primaryChild,
    collaredAPTopologicalInflation_singleton_primaryChild] at hchild
  exact hprofile hchild.symm

/-- One collared substitution of a nonzero seed lies outside the K6.1
physical range. -/
theorem collaredAPTopologicalInflation_seed_not_mem_physicalRange
    (profile : ContinuousThetaCAPCoefficientHilbert)
    (hprofile : profile ≠ 0) :
    collaredAPTopologicalInflationLinear
        (collaredDuhamelSynthesis profile) ∉
      PhysicalCollaredDuhamelSpace := by
  intro hmem
  rcases hmem with ⟨candidate, hcandidate⟩
  change collaredDuhamelSynthesis candidate =
    collaredAPTopologicalInflationLinear
      (collaredDuhamelSynthesis profile) at hcandidate
  have hchild := congrArg
    (fun state : CollaredAPSourceProfileState =>
      state primaryK60CChildFace) hcandidate
  rw [collaredDuhamelSynthesis_primaryChild,
    collaredAPTopologicalInflation_singleton_primaryChild] at hchild
  exact hprofile hchild.symm

/-- Therefore the literal collared substitution cannot be restricted to an
endomorphism of the K6.1 physical space.  This is why the inverse-form
K6.2 square is presently ill-typed. -/
theorem no_collaredAPTopologicalInflation_endomorphism_on_K61_range
    (profile : ContinuousThetaCAPCoefficientHilbert)
    (hprofile : profile ≠ 0) :
    ¬ ∃ restricted :
        PhysicalCollaredDuhamelSpace → PhysicalCollaredDuhamelSpace,
      ∀ state : PhysicalCollaredDuhamelSpace,
        (restricted state : CollaredAPSourceProfileState) =
          collaredAPTopologicalInflationLinear
            (state : CollaredAPSourceProfileState) := by
  rintro ⟨restricted, hrestricted⟩
  let seed : PhysicalCollaredDuhamelSpace :=
    ⟨collaredDuhamelSynthesis profile, ⟨profile, rfl⟩⟩
  have himage :
      collaredAPTopologicalInflationLinear
          (collaredDuhamelSynthesis profile) ∈
        PhysicalCollaredDuhamelSpace := by
    rw [← hrestricted seed]
    exact (restricted seed).property
  exact collaredAPTopologicalInflation_seed_not_mem_physicalRange
    profile hprofile himage

end

end NativeCanonicalEulerCollaredAPDuhamelCommutationK62
end AnalyticEEP
end HatHull
end EEPRH
