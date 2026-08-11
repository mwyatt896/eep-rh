import EEPRH.AnalyticEEP.NativeCanonicalEulerRoleLabelledAPPathExecution
import EEPRH.AnalyticEEP.NativeEulerCAPAugmentedSignedGreen

/-!
# Execution of the canonical Euler AP filling factorization

The proposed final topological bridge asks a canonical Euler endpoint path to
factor as

`path = face boundary + Euler boundary coefficient * exterior path`.

This file executes that proposal on the already-authenticated finite carrier.
It first constructs an occurrence-sensitive AP face current: unlike the
earlier abstract endpoint path, the child face and sixth-root orientation are
read from the actual `(parent, slot)` occurrence.  Cellular Stokes proves that
every current assembled from such faces is cohomologically exact.

The canonical spectral endpoint already present in the project is the
multiplicative Euler boundary tangent.  Its scalar exterior seam is exactly
the finite Euler boundary response.  Its AP class, however, is the pole
variation.  Consequently a closed finite Euler boundary makes this canonical
AP path exact if and only if the pole variation also vanishes.  Away from the
removed points `0` and `1`, that variation is nonzero.

Thus the proposed filling identity is not a consequence of the current
primitive incidence and Fold rules.  This is an exact finite obstruction,
not an assumption or a numerical test.  A successful continuation would need
a new arithmetic--topological routing law which changes the canonical AP
class; merely summing the authenticated AP faces cannot do so.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerAPFillingFactorizationExecution

open scoped BigOperators QuadraticAlgebra
open CAPAPFaceSubstitution
open NativeCanonicalEulerAPStokesExecution
open NativeCanonicalEulerEndpointSector
open NativeCanonicalEulerRoleLabelledAPPathExecution
open NativeEulerCAPAugmentedSignedGreen
open NativeEulerCAPFoldTangent
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPTileFirst
open NativePrimitiveEulerCAPIntertwining
open NativeSpectralEulerHalfPlane
open ClassicalAnalyticLegalHierarchyState

noncomputable section

/-! ## Occurrence-sensitive AP faces -/

/-- The actual oriented child face attached to one authenticated CAP
occurrence.  Both the child type and its sixth-root orientation are read from
the published `(parent, slot)` occurrence. -/
def authenticatedOccurrenceAPFaceCurrent
    (occurrence : CAPOccurrence) : EulerCAPFaceCurrent PhaseScalar :=
  fun face =>
    if face = metaTileFace occurrence.child then
      (AP.xi : AP.XiCoeff PhaseScalar) ^ occurrence.orientation.1
    else
      0

/-- A role coefficient weights the actual occurrence face, not an abstract
copy of the AP carrier. -/
def weightedAuthenticatedOccurrenceAPFaceCurrent
    (weight : AP.XiCoeff PhaseScalar)
    (occurrence : CAPOccurrence) : EulerCAPFaceCurrent PhaseScalar :=
  fun face => weight * authenticatedOccurrenceAPFaceCurrent occurrence face

/-- Every occurrence-sensitive face current still obeys cellular Stokes. -/
theorem publishedCocycle_vanishes_on_authenticatedOccurrenceBoundary
    (cochain : AP.Edge → AP.XiCoeff PhaseScalar)
    (hcocycle : AP.IsCocycle cochain)
    (weight : AP.XiCoeff PhaseScalar)
    (occurrence : CAPOccurrence) :
    apEdgePairing cochain
        (eulerCAPFaceBoundary
          (weightedAuthenticatedOccurrenceAPFaceCurrent
            weight occurrence)) = 0 := by
  exact apEdgePairing_faceBoundary_eq_zero
    cochain hcocycle
      (weightedAuthenticatedOccurrenceAPFaceCurrent weight occurrence)

/-- The same is true after summing arbitrary role and occurrence weights.
This is the strongest AP path obtainable solely as the boundary of the
currently authenticated face carrier. -/
theorem publishedCocycle_vanishes_on_anyOccurrenceFaceFilling
    (cochain : AP.Edge → AP.XiCoeff PhaseScalar)
    (hcocycle : AP.IsCocycle cochain)
    (weights : EulerCAPCellKind → CAPOccurrence →
      AP.XiCoeff PhaseScalar) :
    apEdgePairing cochain
        (eulerCAPFaceBoundary
          (∑ kind : EulerCAPCellKind,
            ∑ occurrence : CAPOccurrence,
              weightedAuthenticatedOccurrenceAPFaceCurrent
                (weights kind occurrence) occurrence)) = 0 := by
  exact apEdgePairing_faceBoundary_eq_zero
    cochain hcocycle _

/-! ## The canonical multiplicative Euler endpoint -/

/-- Six-port endpoint of the canonical multiplicative Euler boundary
tangent used by the existing signed-Green route. -/
def canonicalMultiplicativeEulerEndpoint
    (cutoff : ℕ) (s : ℂ) : CanonicalEulerEndpoint :=
  endpointOfFoldVariation
    (multiplicativeEulerBoundaryTangent cutoff s)

@[simp]
theorem canonicalMultiplicativeEulerEndpoint_APObservation
    (cutoff : ℕ) (s : ℂ) :
    (canonicalEulerAPObservation
      (canonicalMultiplicativeEulerEndpoint cutoff s)).1 =
        ![0, 0, junctionPoleSource cutoff s, 0] := by
  funext index
  fin_cases index <;>
    simp [canonicalMultiplicativeEulerEndpoint,
      canonicalEulerAPObservation, endpointOfFoldVariation,
      multiplicativeEulerBoundaryTangent]

/-- Its scalar AP seam is exactly the finite completed Euler response. -/
@[simp]
theorem canonicalMultiplicativeEulerEndpoint_exteriorSeam
    (cutoff : ℕ) (s : ℂ) :
    canonicalEulerExteriorSeam
        (canonicalMultiplicativeEulerEndpoint cutoff s) =
      junctionBoundarySource cutoff s := by
  simp [canonicalMultiplicativeEulerEndpoint,
    canonicalEulerExteriorSeam, endpointOfFoldVariation,
    multiplicativeEulerBoundaryTangent,
    junctionBoundarySource]
  ring

/-- The canonical multiplicative path is exact precisely when its pole
variation vanishes.  Closing only the exterior Euler response is not part of
this equivalence. -/
theorem canonicalMultiplicativeEulerAPPath_exact_iff_pole_zero
    (cutoff : ℕ) (s : ℂ) :
    CanonicalEulerAPPathIsExact
        (canonicalMultiplicativeEulerEndpoint cutoff s) ↔
      junctionPoleSource cutoff s = 0 := by
  rw [canonicalEulerAPPath_exact_iff_H1_zero,
    canonicalMultiplicativeEulerEndpoint_APObservation]
  constructor
  · intro hzero
    simpa using congrFun hzero 2
  · intro hpole
    funext index
    fin_cases index <;> simp [hpole]

/-- The finite pole factor is nonzero away from its two removed points. -/
theorem junctionPoleSource_ne_zero_of_ne_zero_one
    (cutoff : ℕ) (s : ℂ)
    (hszero : s ≠ 0) (hsone : s ≠ 1) :
    junctionPoleSource cutoff s ≠ 0 := by
  intro hzero
  have hmap :
      complexToNativePhase (s * (s - 1) / 2) =
        complexToNativePhase 0 := by
    simpa [junctionPoleSource, primitiveEulerCAPSource,
      poleCell] using hzero
  have hcomplex : s * (s - 1) / 2 = 0 :=
    complexToNativePhase_injective hmap
  have hproduct : s * (s - 1) = 0 := by
    rcases (div_eq_zero_iff).mp hcomplex with hproduct | htwo
    · exact hproduct
    · norm_num at htwo
  rcases mul_eq_zero.mp hproduct with hs | hs
  · exact hszero hs
  · exact hsone (sub_eq_zero.mp hs)

/-- Therefore the canonical multiplicative AP path is not exact at any
nonremoved spectral parameter. -/
theorem canonicalMultiplicativeEulerAPPath_not_exact_of_ne_zero_one
    (cutoff : ℕ) (s : ℂ)
    (hszero : s ≠ 0) (hsone : s ≠ 1) :
    ¬ CanonicalEulerAPPathIsExact
        (canonicalMultiplicativeEulerEndpoint cutoff s) := by
  rw [canonicalMultiplicativeEulerAPPath_exact_iff_pole_zero]
  exact junctionPoleSource_ne_zero_of_ne_zero_one
    cutoff s hszero hsone

/-- Even when the finite Euler exterior seam closes, its canonical
multiplicative AP path remains non-exact away from `0` and `1`. -/
theorem finiteEulerBoundaryZero_leaves_nonexactCanonicalAPPath
    (cutoff : ℕ) (s : ℂ)
    (hboundary : junctionBoundarySource cutoff s = 0)
    (hszero : s ≠ 0) (hsone : s ≠ 1) :
    canonicalEulerExteriorSeam
        (canonicalMultiplicativeEulerEndpoint cutoff s) = 0 ∧
      ¬ CanonicalEulerAPPathIsExact
        (canonicalMultiplicativeEulerEndpoint cutoff s) := by
  exact ⟨by simpa using hboundary,
    canonicalMultiplicativeEulerAPPath_not_exact_of_ne_zero_one
      cutoff s hszero hsone⟩

/-! ## Exact obstruction to the proposed factorization -/

/-- Proposed AP Stokes factorization with an arbitrary exterior path. -/
def HasAPBoundaryFactorization
    (endpoint : CanonicalEulerEndpoint)
    (coefficient : PhaseScalar) : Prop :=
  ∃ filling : NormalizedAPFaceFilling,
    ∃ exterior : NormalizedChiralAPPath PhaseScalar,
      canonicalEulerAPPath endpoint =
        fun sector edge =>
          normalizedAPFaceBoundary filling sector edge +
            pureAPCoefficient coefficient * exterior sector edge

/-- When the exterior coefficient is zero, the proposed factorization is
exactly AP face exactness. -/
theorem hasAPBoundaryFactorization_zero_iff_exact
    (endpoint : CanonicalEulerEndpoint) :
    HasAPBoundaryFactorization endpoint 0 ↔
      CanonicalEulerAPPathIsExact endpoint := by
  constructor
  · rintro ⟨filling, exterior, hfactor⟩
    refine ⟨filling, ?_⟩
    rw [hfactor]
    funext sector edge
    change
      normalizedAPFaceBoundary filling sector edge +
          (0 : AP.XiCoeff PhaseScalar) * exterior sector edge =
        normalizedAPFaceBoundary filling sector edge
    simp
  · rintro ⟨filling, hfilling⟩
    refine ⟨filling, 0, ?_⟩
    rw [hfilling]
    funext sector edge
    change
      normalizedAPFaceBoundary filling sector edge =
        normalizedAPFaceBoundary filling sector edge +
          (0 : AP.XiCoeff PhaseScalar) *
            (0 : NormalizedChiralAPPath PhaseScalar) sector edge
    simp

/-- No proposed face-plus-exterior factorization can hold for the canonical
multiplicative endpoint at a nonremoved finite Euler zero.  The obstruction
is independent of how the exterior path is chosen. -/
theorem no_APBoundaryFactorization_at_nonremovedFiniteEulerZero
    (cutoff : ℕ) (s : ℂ)
    (hboundary : junctionBoundarySource cutoff s = 0)
    (hszero : s ≠ 0) (hsone : s ≠ 1) :
    ¬ HasAPBoundaryFactorization
        (canonicalMultiplicativeEulerEndpoint cutoff s)
        (junctionBoundarySource cutoff s) := by
  rw [hboundary, hasAPBoundaryFactorization_zero_iff_exact]
  exact canonicalMultiplicativeEulerAPPath_not_exact_of_ne_zero_one
    cutoff s hszero hsone

/-- Bundled execution result.  Primitive occurrence faces are exact, while
the canonical multiplicative Euler path at a nonremoved closed boundary is
not; hence the desired factorization cannot be obtained from the present
incidence table. -/
theorem canonicalEulerAPFillingFactorization_execution
    (cutoff : ℕ) (s : ℂ)
    (hboundary : junctionBoundarySource cutoff s = 0)
    (hszero : s ≠ 0) (hsone : s ≠ 1) :
    canonicalEulerExteriorSeam
        (canonicalMultiplicativeEulerEndpoint cutoff s) = 0 ∧
      ¬ CanonicalEulerAPPathIsExact
        (canonicalMultiplicativeEulerEndpoint cutoff s) ∧
      ¬ HasAPBoundaryFactorization
        (canonicalMultiplicativeEulerEndpoint cutoff s)
        (junctionBoundarySource cutoff s) := by
  exact ⟨by simpa using hboundary,
    canonicalMultiplicativeEulerAPPath_not_exact_of_ne_zero_one
      cutoff s hszero hsone,
    no_APBoundaryFactorization_at_nonremovedFiniteEulerZero
      cutoff s hboundary hszero hsone⟩

end

end NativeCanonicalEulerAPFillingFactorizationExecution
end AnalyticEEP
end HatHull
end EEPRH
