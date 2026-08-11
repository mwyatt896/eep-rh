import EEPRH.AnalyticEEP.NativeCanonicalEulerXiZeroMainStokesLocalIncidenceGate

/-!
# Source-aware affine orbit and the two-clock refinement audit

The local-incidence gate proves that the stationary cross-role theta source
is not in the linear K6.1 coherent occurrence range at any positive analytic
radius.  Consequently it must not be inserted into that range by a chosen
inverse.  This file implements the honest replacement: a flat affine carrier
with two occurrence tracks.

* `coherentDefect` is the K6.2 collared orbit of the parameter-dependent
  Duhamel scale/return defect;
* `affineSource` is the independently authenticated K6.4 cross-role source
  occurrence.

Both tracks belong to one record and are evaluated in the same ambient
positive occurrence Hilbert space, but neither is asserted to lie in the
other's range.  The carrier is bi-indexed.  Its `radius` clock changes the
analytic cutoff, while its `depth` clock changes only the collared AP
realization.

The vertical (collared-depth) cocycle is proved to vanish exactly.  The
horizontal (analytic-radius) cocycle is exposed separately in normal form.
This is a decisive guardrail: the vertical identity cannot be used as a
telescope for the unresolved radius-indexed Stokes gap without an additional
primitive incidence theorem relating the horizontal cocycle to an oriented
collared boundary.

No Xi-zero, admission, critical-line, closure, or RH premise occurs.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerXiZeroAffineSourceOrbit

open NativeCanonicalEulerCollaredAPDuhamelContinuousCompletionK64
open NativeCanonicalEulerCollaredAPDuhamelEnergyK63
open NativeCanonicalEulerCollaredAPDuhamelOrbitK62
open NativeCanonicalEulerCollaredAPDuhamelShallowCarrierK60B
open NativeCanonicalEulerCollaredAPFaceDrivenK5
open NativeCanonicalEulerCollaredAPFaceDrivenK4
open NativeCanonicalEulerCollaredAPKCrossClosure
open NativeCanonicalEulerFusedHodgeCarrier
open NativeCanonicalEulerFusedHodgeCanonicalFiniteStokesGate
open NativeCanonicalEulerFusedHodgeDuhamelFiniteCarrier
open NativeCanonicalEulerFusedHodgePositiveCrossRoleOccurrenceGreen
open NativeCanonicalEulerFusedHodgeProfileXiCompletion
open NativeCanonicalEulerXiZeroMainStokesLocalIncidenceGate

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-! ## Flat dual-track affine carrier -/

/-- One source-aware affine orbit state.  The continuous source occurrence is
an independent affine coordinate, not a member of the coherent linear range.
The shallow current retains the complete K4/K5 topology and all analytic
ports, while `coherentDefect` records the exact collared-depth realization of
the Duhamel defect. -/
structure SourceAwareAffineOrbitCurrent
    (sigma tau : ℝ) (depth : ℕ) where
  shallow : CollaredDuhamelCurrent sigma tau
  coherentDefect : CollaredOrbitSpace depth
  affineSource : PositiveThetaProfileOccurrenceHilbert 0

/-- Forgetting the affine and coherent occurrence coordinates returns the
literal K4 current already used by K5. -/
def sourceAwareAffineForgetK4
    {sigma tau : ℝ} {depth : ℕ}
    (current : SourceAwareAffineOrbitCurrent sigma tau depth) :
    FaceDrivenCollaredAPK4Current sigma tau :=
  collaredDuhamelForgetK4 current.shallow

/-- Read the coherent Duhamel occurrence from its authenticated collared
orbit. -/
def sourceAwareAffineCoherentRead
    {sigma tau : ℝ} {depth : ℕ}
    (current : SourceAwareAffineOrbitCurrent sigma tau depth) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  collaredOrbitPositiveDuhamelAnalysis depth current.coherentDefect

/-- The source-aware occurrence defect.  This subtraction takes place only
after both independently authenticated tracks have entered the same ambient
positive CAP occurrence Hilbert space. -/
def sourceAwareAffineOccurrenceDefect
    {sigma tau : ℝ} {depth : ℕ}
    (current : SourceAwareAffineOrbitCurrent sigma tau depth) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  sourceAwareAffineCoherentRead current - current.affineSource

/-! ## Canonical bi-indexed current -/

/-- The canonical affine state at analytic cutoff `radius` and collared AP
depth `depth`.  The two indices are deliberately separate. -/
def canonicalSourceAwareAffineOrbitCurrent
    (sigma tau : ℝ) (radius depth : ℕ) :
    SourceAwareAffineOrbitCurrent sigma tau depth where
  shallow := canonicalCollaredDuhamelCurrent sigma tau radius depth
  coherentDefect := canonicalK63CollaredDefect sigma tau radius depth
  affineSource := canonicalK64PositiveThetaSourceOccurrence sigma tau radius

/-- Foundational affine theorem 1: at depth zero the source read is exactly
the existing K6.4 stationary-H singleton occurrence. -/
@[simp]
theorem canonicalAffine_depthZero_sourceRead
    (sigma tau : ℝ) (radius : ℕ) :
    (canonicalSourceAwareAffineOrbitCurrent sigma tau radius 0).affineSource =
      canonicalK64PositiveThetaSourceOccurrence sigma tau radius :=
  rfl

/-- Foundational affine theorem 2: dropping the new affine data recovers the
complete canonical K4 record definitionally, hence also the K5 equations
which are formulated on that record. -/
theorem sourceAwareAffineForgetK4_canonical
    (sigma tau : ℝ) (radius depth : ℕ) :
    sourceAwareAffineForgetK4
        (canonicalSourceAwareAffineOrbitCurrent sigma tau radius depth) =
      canonicalFaceDrivenCollaredAPK4Current
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius) depth := by
  exact collaredDuhamelForgetK4_canonical sigma tau radius depth

/-- The forgotten canonical affine current lies in the exact K4 kernel. -/
theorem sourceAwareAffineForgetK4_canonical_eq_zero
    (sigma tau : ℝ) (radius depth : ℕ) :
    faceDrivenCollaredAPK4
        (sourceAwareAffineForgetK4
          (canonicalSourceAwareAffineOrbitCurrent
            sigma tau radius depth)) = 0 := by
  exact faceDrivenCollaredAPK4_forget_canonical_eq_zero
    sigma tau radius depth

/-- The exact K5 physical-kernel state recovered from the forgotten current.
This packages the previous equality without changing the K5 carrier. -/
def sourceAwareAffineCanonicalK5State
    (sigma tau : ℝ) (radius depth : ℕ) :
    FaceDrivenPhysicalKernelState sigma tau where
  current := sourceAwareAffineForgetK4
    (canonicalSourceAwareAffineOrbitCurrent sigma tau radius depth)
  kernel := sourceAwareAffineForgetK4_canonical_eq_zero
    sigma tau radius depth

theorem sourceAwareAffineCanonicalK5State_eq_existing
    (sigma tau : ℝ) (radius depth : ℕ) :
    sourceAwareAffineCanonicalK5State sigma tau radius depth =
      canonicalFaceDrivenPhysicalKernelState
        (canonicalFusedHodgeThetaCutoffNat sigma tau radius) depth := by
  unfold sourceAwareAffineCanonicalK5State
  congr 1

/-- Foundational affine theorem 3a: the coherent coordinate of the canonical
record is the exact parameter-dependent finite Duhamel defect. -/
theorem sourceAwareAffineCoherentRead_canonical
    (sigma tau : ℝ) (radius depth : ℕ) :
    sourceAwareAffineCoherentRead
        (canonicalSourceAwareAffineOrbitCurrent sigma tau radius depth) =
      canonicalFusedThetaDuhamelFinitePositiveScaleDefect
        sigma tau radius := by
  exact collaredOrbitPositiveDuhamelAnalysis_canonicalDefect
    sigma tau radius depth

/-- Foundational affine theorem 3b: the Duhamel and affine-source reads are
the two projections of one canonical record. -/
theorem sourceAwareAffineCanonical_pairRead
    (sigma tau : ℝ) (radius depth : ℕ) :
    (sourceAwareAffineCoherentRead
        (canonicalSourceAwareAffineOrbitCurrent sigma tau radius depth),
      (canonicalSourceAwareAffineOrbitCurrent
        sigma tau radius depth).affineSource) =
      (canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau radius,
        canonicalK64PositiveThetaSourceOccurrence sigma tau radius) := by
  rw [sourceAwareAffineCoherentRead_canonical]
  rfl

/-- Same-current normal form of the realized affine defect. -/
theorem sourceAwareAffineOccurrenceDefect_canonical
    (sigma tau : ℝ) (radius depth : ℕ) :
    sourceAwareAffineOccurrenceDefect
        (canonicalSourceAwareAffineOrbitCurrent sigma tau radius depth) =
      canonicalFusedThetaDuhamelFinitePositiveScaleDefect sigma tau radius -
        canonicalK64PositiveThetaSourceOccurrence sigma tau radius := by
  unfold sourceAwareAffineOccurrenceDefect
  rw [sourceAwareAffineCoherentRead_canonical]
  rfl

/-! ## Vertical refinement: the collared-depth clock -/

/-- Advance the shallow K4/K5 hierarchy by one collared AP substitution.
The analytic ports are retained because this transition does not change the
analytic cutoff radius. -/
def collaredDuhamelVerticalAdvance
    {sigma tau : ℝ} (current : CollaredDuhamelCurrent sigma tau) :
    CollaredDuhamelCurrent sigma tau where
  cutoff := current.cutoff
  parentProfile := current.childProfile
  childProfile := collaredAPTopologicalInflationLinear current.childProfile
  defectProfile := current.childProfile -
    collaredAPTopologicalInflationLinear current.childProfile
  thetaSourcePort := current.thetaSourcePort
  roleProfile := fun role =>
    collaredAPCrossRoleIncidenceLinear role current.childProfile
  scalePort := current.scalePort
  boundaryReturnPort := current.boundaryReturnPort

/-- Vertical affine transition.  The coherent orbit advances by the literal
collared substitution and the stationary affine source is retained. -/
def sourceAwareAffineVerticalTransition
    {sigma tau : ℝ} {depth : ℕ}
    (current : SourceAwareAffineOrbitCurrent sigma tau depth) :
    SourceAwareAffineOrbitCurrent sigma tau (depth + 1) where
  shallow := collaredDuhamelVerticalAdvance current.shallow
  coherentDefect := collaredOrbitTransition depth current.coherentDefect
  affineSource := current.affineSource

@[simp]
theorem sourceAwareAffineVerticalTransition_source
    {sigma tau : ℝ} {depth : ℕ}
    (current : SourceAwareAffineOrbitCurrent sigma tau depth) :
    (sourceAwareAffineVerticalTransition current).affineSource =
      current.affineSource :=
  rfl

/-- Positive occurrence analysis is invariant under the purely topological
vertical transition. -/
theorem collaredOrbitPositiveDuhamelAnalysis_transition
    (depth : ℕ) (state : CollaredOrbitSpace depth) :
    collaredOrbitPositiveDuhamelAnalysis (depth + 1)
        (collaredOrbitTransition depth state) =
      collaredOrbitPositiveDuhamelAnalysis depth state := by
  rcases state.property with ⟨profile, hprofile⟩
  have hstate : state =
      ⟨collaredOrbitSynthesis depth profile, ⟨profile, rfl⟩⟩ := by
    apply Subtype.ext
    exact hprofile.symm
  subst state
  rw [collaredOrbitTransition_synthesis,
    collaredOrbitPositiveDuhamelAnalysis_synthesis,
    collaredOrbitPositiveDuhamelAnalysis_synthesis]

/-- The affine occurrence read is unchanged by collared-depth refinement. -/
theorem sourceAwareAffineOccurrenceDefect_verticalTransition
    {sigma tau : ℝ} {depth : ℕ}
    (current : SourceAwareAffineOrbitCurrent sigma tau depth) :
    sourceAwareAffineOccurrenceDefect
        (sourceAwareAffineVerticalTransition current) =
      sourceAwareAffineOccurrenceDefect current := by
  unfold sourceAwareAffineOccurrenceDefect sourceAwareAffineCoherentRead
  change
    collaredOrbitPositiveDuhamelAnalysis (depth + 1)
          (collaredOrbitTransition depth current.coherentDefect) -
        current.affineSource =
      collaredOrbitPositiveDuhamelAnalysis depth current.coherentDefect -
        current.affineSource
  rw [collaredOrbitPositiveDuhamelAnalysis_transition]

/-- The vertical affine refinement cocycle is therefore exactly zero. -/
def sourceAwareAffineVerticalCocycle
    {sigma tau : ℝ} {depth : ℕ}
    (current : SourceAwareAffineOrbitCurrent sigma tau depth) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  sourceAwareAffineOccurrenceDefect
      (sourceAwareAffineVerticalTransition current) -
    sourceAwareAffineOccurrenceDefect current

theorem sourceAwareAffineVerticalCocycle_eq_zero
    {sigma tau : ℝ} {depth : ℕ}
    (current : SourceAwareAffineOrbitCurrent sigma tau depth) :
    sourceAwareAffineVerticalCocycle current = 0 := by
  unfold sourceAwareAffineVerticalCocycle
  rw [sourceAwareAffineOccurrenceDefect_verticalTransition]
  exact sub_self _

/-- On canonical states the shallow vertical advance is exactly the next K4
hierarchy depth, with the analytic radius held fixed. -/
theorem collaredDuhamelVerticalAdvance_canonical
    (sigma tau : ℝ) (radius depth : ℕ) :
    collaredDuhamelVerticalAdvance
        (canonicalCollaredDuhamelCurrent sigma tau radius depth) =
      canonicalCollaredDuhamelCurrent sigma tau radius (depth + 1) := by
  rfl

theorem sourceAwareAffineVerticalTransition_canonical
    (sigma tau : ℝ) (radius depth : ℕ) :
    sourceAwareAffineVerticalTransition
        (canonicalSourceAwareAffineOrbitCurrent sigma tau radius depth) =
      canonicalSourceAwareAffineOrbitCurrent
        sigma tau radius (depth + 1) := by
  rw [SourceAwareAffineOrbitCurrent.mk.injEq]
  constructor
  · exact collaredDuhamelVerticalAdvance_canonical
      sigma tau radius depth
  · constructor
    · exact collaredOrbitTransition_synthesis depth
        (canonicalK63CoefficientDefect sigma tau radius)
    · rfl

/-- The canonical occurrence defect is independent of the collared-depth
clock. -/
theorem sourceAwareAffineOccurrenceDefect_depth_independent
    (sigma tau : ℝ) (radius leftDepth rightDepth : ℕ) :
    sourceAwareAffineOccurrenceDefect
        (canonicalSourceAwareAffineOrbitCurrent
          sigma tau radius leftDepth) =
      sourceAwareAffineOccurrenceDefect
        (canonicalSourceAwareAffineOrbitCurrent
          sigma tau radius rightDepth) := by
  rw [sourceAwareAffineOccurrenceDefect_canonical,
    sourceAwareAffineOccurrenceDefect_canonical]

/-! ## Horizontal refinement: the analytic-radius clock -/

/-- The actual horizontal cocycle.  This changes the analytic theta cutoff
while leaving the collared realization depth fixed. -/
def canonicalSourceAwareAffineRadiusCocycle
    (sigma tau : ℝ) (radius depth : ℕ) :
    PositiveThetaProfileOccurrenceHilbert 0 :=
  sourceAwareAffineOccurrenceDefect
      (canonicalSourceAwareAffineOrbitCurrent
        sigma tau (radius + 1) depth) -
    sourceAwareAffineOccurrenceDefect
      (canonicalSourceAwareAffineOrbitCurrent sigma tau radius depth)

/-- Exact normal form of the horizontal cocycle.  It contains both the
Duhamel increment and the affine stationary-H source increment. -/
theorem canonicalSourceAwareAffineRadiusCocycle_normalForm
    (sigma tau : ℝ) (radius depth : ℕ) :
    canonicalSourceAwareAffineRadiusCocycle sigma tau radius depth =
      (canonicalFusedThetaDuhamelFinitePositiveScaleDefect
          sigma tau (radius + 1) -
        canonicalK64PositiveThetaSourceOccurrence
          sigma tau (radius + 1)) -
      (canonicalFusedThetaDuhamelFinitePositiveScaleDefect
          sigma tau radius -
        canonicalK64PositiveThetaSourceOccurrence sigma tau radius) := by
  unfold canonicalSourceAwareAffineRadiusCocycle
  rw [sourceAwareAffineOccurrenceDefect_canonical,
    sourceAwareAffineOccurrenceDefect_canonical]

/-- The horizontal cocycle is independent of collared depth, but it is not
identified with the zero vertical cocycle.  A primitive cross-clock incidence
law is still required to turn it into an oriented boundary coboundary. -/
theorem canonicalSourceAwareAffineRadiusCocycle_depth_independent
    (sigma tau : ℝ) (radius leftDepth rightDepth : ℕ) :
    canonicalSourceAwareAffineRadiusCocycle
        sigma tau radius leftDepth =
      canonicalSourceAwareAffineRadiusCocycle
        sigma tau radius rightDepth := by
  rw [canonicalSourceAwareAffineRadiusCocycle_normalForm,
    canonicalSourceAwareAffineRadiusCocycle_normalForm]

end

end NativeCanonicalEulerXiZeroAffineSourceOrbit
end AnalyticEEP
end HatHull
end EEPRH
