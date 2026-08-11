import EEPRH.AnalyticEEP.NativeCanonicalEulerAPStokesExecution
import EEPRH.AnalyticEEP.NativeEEPRoleLabelledHyperseam

/-!
# The canonical Euler role-labelled AP path current

The existing Euler/CAP carrier stores closed AP face currents.  Their
cellular boundaries pair trivially with every AP cocycle, so they cannot
realize the nonzero Hat `H¹` endpoint coordinates.  This file constructs the
missing object at the correct cellular degree.

Two explicit AP one-cycles are dual to the published cocycles `mu1` and
`mu2`.  A second tagged copy represents the conjugate sixth-root sector after
the usual conjugation identification with the displayed `r = xi` complex.
The resulting four-coordinate path packet is therefore an actual AP
one-chain, not a coordinate declared to be cohomology.

The construction is finite, exact, and independent of Xi zeros, passivity,
norm inequalities, or RH.  It proves:

* the two elementary chains are AP cycles;
* cocycle evaluation is exactly the identity on four coordinates;
* the canonical Euler endpoint `H¹` observation is the cocycle readout of a
  role-labelled AP path current;
* these currents are not face boundaries when their readout is nonzero; and
* scalar exterior-seam closure still does not force the new path current to
  be exact.

The last point is the precise remaining arithmetic--topological gate: a
canonical Euler/Xi theorem must kill the AP path class, not merely the scalar
seam.  This file does not insert that theorem as an assumption.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeCanonicalEulerRoleLabelledAPPathExecution

open scoped BigOperators QuadraticAlgebra
open NativeCanonicalEulerAPStokesExecution
open NativeCanonicalEulerEndpointSector
open NativeEEPRoleLabelledHyperseam
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPTileFirst
open NativeIntrinsicEulerCAPCurrent
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Explicit AP one-cycles dual to the published cocycles -/

/-- An AP one-chain in the displayed sixth-root sector. -/
abbrev APPathCurrent (R : Type*) [CommRing R] :=
  AP.Edge → AP.XiCoeff R

/-- Cellular boundary of an AP one-chain. -/
def apPathBoundary
    {R : Type*} [CommRing R]
    (path : APPathCurrent R) : AP.XiCoeff R :=
  ∑ edge : AP.Edge, AP.boundary1 edge * path edge

/-- A closed AP one-chain. -/
def IsAPPathCycle
    {R : Type*} [CommRing R]
    (path : APPathCurrent R) : Prop :=
  apPathBoundary path = 0

/-- First rational AP cycle.  It uses one `X` edge and half an `L` edge. -/
def dualAPCycleOne
    {R : Type*} [Field R] : APPathCurrent R :=
  ![0, 0, 1, 0, ⟨(2 : R)⁻¹, 0⟩]

/-- Second rational AP cycle: the `F` edge. -/
def dualAPCycleTwo
    {R : Type*} [Field R] : APPathCurrent R :=
  ![0, 0, 0, 1, 0]

/-- The first dual chain is a genuine AP cycle. -/
theorem dualAPCycleOne_isCycle
    {R : Type*} [Field R] [CharZero R] :
    IsAPPathCycle (dualAPCycleOne (R := R)) := by
  apply QuadraticAlgebra.ext
  · simp [IsAPPathCycle, apPathBoundary, dualAPCycleOne,
      AP.boundary1, AP.xi_cube, Fin.sum_univ_succ,
      QuadraticAlgebra.re_mul]
    field_simp
    ring
  · simp [IsAPPathCycle, apPathBoundary, dualAPCycleOne,
      AP.boundary1, AP.xi_cube, Fin.sum_univ_succ,
      QuadraticAlgebra.im_mul]

/-- The second dual chain is a genuine AP cycle. -/
theorem dualAPCycleTwo_isCycle
    {R : Type*} [Field R] [CharZero R] :
    IsAPPathCycle (dualAPCycleTwo (R := R)) := by
  ext <;>
    simp [IsAPPathCycle, apPathBoundary, dualAPCycleTwo,
      AP.boundary1, AP.xi, Fin.sum_univ_succ,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

/-- `mu1` evaluates to one on the first dual cycle. -/
theorem mu1_dualAPCycleOne
    {R : Type*} [Field R] [CharZero R] :
    apEdgePairing (AP.mu1 (R := R)) dualAPCycleOne = 1 := by
  ext <;>
    simp [apEdgePairing, dualAPCycleOne, AP.mu1, AP.xi,
      Fin.sum_univ_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;>
    field_simp <;> ring

/-- `mu2` vanishes on the first dual cycle. -/
theorem mu2_dualAPCycleOne
    {R : Type*} [Field R] [CharZero R] :
    apEdgePairing (AP.mu2 (R := R)) dualAPCycleOne = 0 := by
  ext <;>
    simp [apEdgePairing, dualAPCycleOne, AP.mu2, AP.xi,
      Fin.sum_univ_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul]

/-- `mu1` vanishes on the second dual cycle. -/
theorem mu1_dualAPCycleTwo
    {R : Type*} [Field R] [CharZero R] :
    apEdgePairing (AP.mu1 (R := R)) dualAPCycleTwo = 0 := by
  ext <;>
    simp [apEdgePairing, dualAPCycleTwo, AP.mu1, AP.xi,
      Fin.sum_univ_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul]

/-- `mu2` evaluates to one on the second dual cycle. -/
theorem mu2_dualAPCycleTwo
    {R : Type*} [Field R] [CharZero R] :
    apEdgePairing (AP.mu2 (R := R)) dualAPCycleTwo = 1 := by
  ext <;>
    simp [apEdgePairing, dualAPCycleTwo, AP.mu2, AP.xi,
      Fin.sum_univ_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul]

/-! ## Four-coordinate normalized chiral path packet -/

/-- Two normalized sixth-root sectors.  Sector one is the displayed
`r = xi` complex; sector two is the conjugate complex transported back to
the same displayed coefficient convention. -/
abbrev NormalizedChiralAPPath (R : Type*) [CommRing R] :=
  Fin 2 → APPathCurrent R

/-- Embed a scalar coefficient as a pure coefficient of the quadratic AP
ring. -/
def pureAPCoefficient (value : PhaseScalar) : AP.XiCoeff PhaseScalar :=
  ⟨value, 0⟩

/-- Coordinate of a four-class Hat `H¹` vector in `(sector,basis)` order. -/
def h1SectorCoordinate
    (coordinates : Hat.H1 PhaseScalar)
    (sector basis : Fin 2) : PhaseScalar :=
  match sector.1, basis.1 with
  | 0, 0 => coordinates 0
  | 0, _ => coordinates 1
  | _, 0 => coordinates 2
  | _, _ => coordinates 3

/-- Synthesize a genuine AP cycle packet from four Hat-cohomology
coordinates using the explicit dual cycles. -/
def apPathOfH1
    (coordinates : Hat.H1 PhaseScalar) :
    NormalizedChiralAPPath PhaseScalar :=
  fun sector edge =>
    pureAPCoefficient (h1SectorCoordinate coordinates sector 0) *
        dualAPCycleOne edge +
      pureAPCoefficient (h1SectorCoordinate coordinates sector 1) *
        dualAPCycleTwo edge

/-- Cellular boundary is linear on the two explicit AP cycles. -/
theorem apPathBoundary_dualCombination
    (first second : AP.XiCoeff PhaseScalar) :
    apPathBoundary
        (fun edge =>
          first * dualAPCycleOne edge +
            second * dualAPCycleTwo edge) =
      first * apPathBoundary dualAPCycleOne +
        second * apPathBoundary dualAPCycleTwo := by
  unfold apPathBoundary
  simp_rw [mul_add, Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum]
  apply congrArg₂ (fun left right => left + right)
  · apply Finset.sum_congr rfl
    intro edge _
    ring
  · apply Finset.sum_congr rfl
    intro edge _
    ring

/-- Every synthesized sector is a closed AP one-chain. -/
theorem apPathOfH1_isCycle
    (coordinates : Hat.H1 PhaseScalar) (sector : Fin 2) :
    IsAPPathCycle (apPathOfH1 coordinates sector) := by
  unfold IsAPPathCycle apPathOfH1
  rw [apPathBoundary_dualCombination,
    dualAPCycleOne_isCycle, dualAPCycleTwo_isCycle]
  simp

/-- Read the two published cocycle coordinates in one normalized sector. -/
def normalizedSectorReadout
    (path : APPathCurrent PhaseScalar) : Fin 2 → PhaseScalar :=
  ![(apEdgePairing (AP.mu1 (R := PhaseScalar)) path).re,
    (apEdgePairing (AP.mu2 (R := PhaseScalar)) path).re]

/-- Read all four published cocycle coordinates from the two sectors. -/
def normalizedAPPathReadout
    (path : NormalizedChiralAPPath PhaseScalar) :
    Hat.H1 PhaseScalar :=
  ![(normalizedSectorReadout (path 0)) 0,
    (normalizedSectorReadout (path 0)) 1,
    (normalizedSectorReadout (path 1)) 0,
    (normalizedSectorReadout (path 1)) 1]

/-- The chain-level synthesis/readout is exactly the identity on all four
coordinates. -/
@[simp]
theorem normalizedAPPathReadout_apPathOfH1
    (coordinates : Hat.H1 PhaseScalar) :
    normalizedAPPathReadout (apPathOfH1 coordinates) = coordinates := by
  funext index
  fin_cases index <;>
    simp [normalizedAPPathReadout, normalizedSectorReadout,
      apPathOfH1, h1SectorCoordinate, pureAPCoefficient,
      apEdgePairing, dualAPCycleOne, dualAPCycleTwo, AP.mu1,
      AP.mu2, AP.xi, Fin.sum_univ_succ,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

/-- The zero path packet has zero cocycle readout. -/
@[simp]
theorem normalizedAPPathReadout_zero :
    normalizedAPPathReadout
        (0 : NormalizedChiralAPPath PhaseScalar) = 0 := by
  funext index
  fin_cases index <;>
    simp [normalizedAPPathReadout, normalizedSectorReadout,
      apEdgePairing, Fin.sum_univ_succ]

/-! ## Role-labelled, occurrence-authenticated Euler path current -/

/-- Contribution of one arithmetic role to the four canonical endpoint
cohomology coordinates.  Composite roles are produced by Fold and do not
introduce independent `H¹` source coordinates. -/
def endpointRoleH1
    (role : EEPPortRole)
    (endpoint : CanonicalEulerEndpoint) : Hat.H1 PhaseScalar :=
  match role with
  | .prime => ![endpoint 0, 0, 0, 0]
  | .archimedean => ![0, endpoint 1, 0, 0]
  | .pole => ![0, 0, endpoint 2, 0]
  | .collar => 0
  | .boundary => 0

/-- A role-labelled AP path current at one authenticated CAP occurrence.
The occurrence selects the actual geometric address; the abstract AP edge
types are the translationally invariant cellular labels. -/
def authenticatedEndpointRoleAPPath
    (role : EEPPortRole) (_occurrence : CAPOccurrence)
    (endpoint : CanonicalEulerEndpoint) :
    NormalizedChiralAPPath PhaseScalar :=
  apPathOfH1 (endpointRoleH1 role endpoint)

/-- The complete canonical Euler AP path current. -/
def canonicalEulerAPPath
    (endpoint : CanonicalEulerEndpoint) :
    NormalizedChiralAPPath PhaseScalar :=
  apPathOfH1 (canonicalEulerAPObservation endpoint).1

/-- Its cocycle readout is exactly the previously defined Hat `H¹`
observation, now realized at chain level. -/
@[simp]
theorem canonicalEulerAPPath_readout
    (endpoint : CanonicalEulerEndpoint) :
    normalizedAPPathReadout (canonicalEulerAPPath endpoint) =
      (canonicalEulerAPObservation endpoint).1 := by
  exact normalizedAPPathReadout_apPathOfH1 _

/-- The complete path is the sum of the three primitive role paths. -/
theorem canonicalEulerAPPath_eq_role_sum
    (endpoint : CanonicalEulerEndpoint) (occurrence : CAPOccurrence) :
    canonicalEulerAPPath endpoint =
      fun sector edge =>
        authenticatedEndpointRoleAPPath .prime occurrence endpoint
            sector edge +
          authenticatedEndpointRoleAPPath .archimedean occurrence endpoint
              sector edge +
            authenticatedEndpointRoleAPPath .pole occurrence endpoint
                sector edge := by
  funext sector edge
  fin_cases sector <;> fin_cases edge <;>
    ext <;> simp [canonicalEulerAPPath, canonicalEulerAPObservation,
      authenticatedEndpointRoleAPPath, endpointRoleH1, apPathOfH1,
      h1SectorCoordinate, pureAPCoefficient, dualAPCycleOne,
      dualAPCycleTwo] <;> ring

/-- Every sector of the canonical Euler path is a genuine AP cycle. -/
theorem canonicalEulerAPPath_isCycle
    (endpoint : CanonicalEulerEndpoint) (sector : Fin 2) :
    IsAPPathCycle (canonicalEulerAPPath endpoint sector) := by
  exact apPathOfH1_isCycle _ sector

/-! ## Non-boundary and scalar-seam separation -/

/-- The first explicit AP dual cycle is not the boundary of any AP face
current. -/
theorem dualAPCycleOne_not_faceBoundary :
    ¬ ∃ faceCurrent : EulerCAPFaceCurrent PhaseScalar,
      eulerCAPFaceBoundary faceCurrent = dualAPCycleOne := by
  rintro ⟨faceCurrent, hboundary⟩
  have hzero := apEdgePairing_faceBoundary_eq_zero
    (AP.mu1 (R := PhaseScalar)) AP.mu1_cocycle faceCurrent
  rw [hboundary, mu1_dualAPCycleOne] at hzero
  exact one_ne_zero hzero

/-- A nonzero chain readout prevents the path packet from being zero. -/
theorem canonicalEulerAPPath_ne_zero_of_readout_ne_zero
    {endpoint : CanonicalEulerEndpoint}
    (hreadout : (canonicalEulerAPObservation endpoint).1 ≠ 0) :
    canonicalEulerAPPath endpoint ≠ 0 := by
  intro hzero
  apply hreadout
  calc
    (canonicalEulerAPObservation endpoint).1 =
        normalizedAPPathReadout (canonicalEulerAPPath endpoint) :=
      (canonicalEulerAPPath_readout endpoint).symm
    _ = normalizedAPPathReadout 0 := by rw [hzero]
    _ = 0 := normalizedAPPathReadout_zero

/-! ## Exact AP fillings -/

/-- One face filling in each normalized sixth-root sector. -/
abbrev NormalizedAPFaceFilling :=
  Fin 2 → EulerCAPFaceCurrent PhaseScalar

/-- Edge boundary packet of two AP face fillings. -/
def normalizedAPFaceBoundary
    (filling : NormalizedAPFaceFilling) :
    NormalizedChiralAPPath PhaseScalar :=
  fun sector => eulerCAPFaceBoundary (filling sector)

/-- Every normalized face-boundary packet has zero four-cocycle readout. -/
@[simp]
theorem normalizedAPPathReadout_faceBoundary
    (filling : NormalizedAPFaceFilling) :
    normalizedAPPathReadout (normalizedAPFaceBoundary filling) = 0 := by
  funext index
  fin_cases index
  · exact congrArg QuadraticAlgebra.re
      (apEdgePairing_faceBoundary_eq_zero
        (AP.mu1 (R := PhaseScalar)) AP.mu1_cocycle (filling 0))
  · exact congrArg QuadraticAlgebra.re
      (apEdgePairing_faceBoundary_eq_zero
        (AP.mu2 (R := PhaseScalar)) AP.mu2_cocycle (filling 0))
  · exact congrArg QuadraticAlgebra.re
      (apEdgePairing_faceBoundary_eq_zero
        (AP.mu1 (R := PhaseScalar)) AP.mu1_cocycle (filling 1))
  · exact congrArg QuadraticAlgebra.re
      (apEdgePairing_faceBoundary_eq_zero
        (AP.mu2 (R := PhaseScalar)) AP.mu2_cocycle (filling 1))

/-! ### Exactness is covariant under authenticated CAP substitution -/

/-- Edge refinement in each normalized AP sector. -/
def refineNormalizedAPPath
    (path : NormalizedChiralAPPath PhaseScalar) :
    NormalizedChiralAPPath PhaseScalar :=
  fun sector =>
    (AP.substitution1 (R := PhaseScalar)).mulVec (path sector)

/-- Face refinement in each normalized AP sector, derived from the
twenty-two authenticated CAP occurrences. -/
def refineNormalizedAPFilling
    (filling : NormalizedAPFaceFilling) : NormalizedAPFaceFilling :=
  fun sector => refineEulerCAPFaceCurrent (filling sector)

/-- The occurrence-derived CAP substitution commutes with the AP boundary
packet. -/
theorem normalizedAPFaceBoundary_refine
    (filling : NormalizedAPFaceFilling) :
    normalizedAPFaceBoundary (refineNormalizedAPFilling filling) =
      refineNormalizedAPPath (normalizedAPFaceBoundary filling) := by
  funext sector
  exact eulerCAPFaceBoundary_refine (filling sector)

/-- The canonical Euler AP path admits an AP face filling. -/
def CanonicalEulerAPPathIsExact
    (endpoint : CanonicalEulerEndpoint) : Prop :=
  ∃ filling : NormalizedAPFaceFilling,
    canonicalEulerAPPath endpoint = normalizedAPFaceBoundary filling

/-- Exactness forces all four canonical Hat-cohomology readings to vanish. -/
theorem canonicalEulerAPPath_exact_implies_H1_zero
    {endpoint : CanonicalEulerEndpoint}
    (hexact : CanonicalEulerAPPathIsExact endpoint) :
    (canonicalEulerAPObservation endpoint).1 = 0 := by
  rcases hexact with ⟨filling, hfilling⟩
  rw [← canonicalEulerAPPath_readout endpoint,
    hfilling, normalizedAPPathReadout_faceBoundary filling]

/-- Conversely, vanishing of all four readouts makes the explicitly
synthesized path packet zero, hence gives the zero face filling. -/
theorem canonicalEulerAPPath_H1_zero_implies_exact
    {endpoint : CanonicalEulerEndpoint}
    (hzero : (canonicalEulerAPObservation endpoint).1 = 0) :
    CanonicalEulerAPPathIsExact endpoint := by
  refine ⟨0, ?_⟩
  unfold canonicalEulerAPPath
  rw [hzero]
  funext sector edge
  fin_cases sector <;> fin_cases edge <;>
    ext <;> simp [apPathOfH1, h1SectorCoordinate, pureAPCoefficient,
      normalizedAPFaceBoundary, eulerCAPFaceBoundary,
      dualAPCycleOne, dualAPCycleTwo]

/-- Exact characterization of the topological gate. -/
theorem canonicalEulerAPPath_exact_iff_H1_zero
    (endpoint : CanonicalEulerEndpoint) :
    CanonicalEulerAPPathIsExact endpoint ↔
      (canonicalEulerAPObservation endpoint).1 = 0 :=
  ⟨canonicalEulerAPPath_exact_implies_H1_zero,
    canonicalEulerAPPath_H1_zero_implies_exact⟩

/-- Any exact canonical path remains exact after one authenticated Hat/CAP
refinement. -/
theorem canonicalEulerAPPath_exact_refines
    {endpoint : CanonicalEulerEndpoint}
    (hexact : CanonicalEulerAPPathIsExact endpoint) :
    ∃ filling : NormalizedAPFaceFilling,
      refineNormalizedAPPath (canonicalEulerAPPath endpoint) =
        normalizedAPFaceBoundary filling := by
  rcases hexact with ⟨filling, hfilling⟩
  refine ⟨refineNormalizedAPFilling filling, ?_⟩
  rw [hfilling, normalizedAPFaceBoundary_refine]

/-- On the proper Fold-legal endpoint sector, scalar seam closure plus a
genuine AP filling closes the complete endpoint vector. -/
theorem endpoint_eq_zero_of_scalarSeam_and_APExact
    (cutoff : ℕ) (s : ℂ)
    {endpoint : CanonicalEulerEndpoint}
    (hsector : endpoint ∈ canonicalEulerEndpointSector cutoff s)
    (hseam : canonicalEulerExteriorSeam endpoint = 0)
    (hexact : CanonicalEulerAPPathIsExact endpoint) :
    endpoint = 0 := by
  have hH1 := canonicalEulerAPPath_exact_implies_H1_zero hexact
  have hobservation : canonicalEulerAPObservation endpoint = 0 := by
    apply Prod.ext
    · exact hH1
    · change endpoint 5 = 0 at hseam
      simpa [canonicalEulerAPObservation] using hseam
  have hinjective := canonicalEulerAPObservation_separates_sector cutoff s
  have heq :
      (⟨endpoint, hsector⟩ : canonicalEulerEndpointSector cutoff s) =
      ⟨0, Submodule.zero_mem
        (canonicalEulerEndpointSector cutoff s)⟩ := by
    apply hinjective
    simpa using hobservation
  exact congrArg Subtype.val heq

/-- There is a nonzero Fold-legal canonical endpoint whose scalar exterior
seam closes but whose genuine AP path class is nonzero.  Hence scalar Xi-seam
closure cannot by itself be the required AP exactness theorem. -/
theorem exists_closedScalarSeam_with_nonzero_APPath
    (cutoff : ℕ) (s : ℂ) :
    ∃ endpoint : CanonicalEulerEndpoint,
      endpoint ∈ canonicalEulerEndpointSector cutoff s ∧
        canonicalEulerExteriorSeam endpoint = 0 ∧
        canonicalEulerAPPath endpoint ≠ 0 := by
  obtain ⟨endpoint, hendpoint, hsector, hseam⟩ :=
    exists_nonzero_canonicalEndpoint_with_zero_scalarSeam cutoff s
  have hH1 : (canonicalEulerAPObservation endpoint).1 ≠ 0 := by
    intro hzero
    have hobservation : canonicalEulerAPObservation endpoint = 0 := by
      apply Prod.ext
      · exact hzero
      · change endpoint 5 = 0 at hseam
        simpa [canonicalEulerAPObservation] using hseam
    have hinjective := canonicalEulerAPObservation_separates_sector cutoff s
    have heq :
        (⟨endpoint, hsector⟩ :
          canonicalEulerEndpointSector cutoff s) =
        ⟨0, by
          exact Submodule.zero_mem
            (canonicalEulerEndpointSector cutoff s)⟩ := by
      apply hinjective
      simpa using hobservation
    apply hendpoint
    exact congrArg Subtype.val heq
  exact ⟨endpoint, hsector, hseam,
    canonicalEulerAPPath_ne_zero_of_readout_ne_zero hH1⟩

/-! ## Exact execution result -/

/-- The AP path-current gate is constructed and duality is exact.  The final
arithmetic--topological closure remains distinct: ordinary scalar seam
closure does not imply path exactness. -/
theorem canonicalEulerRoleLabelledAPPathExecution
    (cutoff : ℕ) (s : ℂ) :
    (∀ endpoint : CanonicalEulerEndpoint,
      normalizedAPPathReadout (canonicalEulerAPPath endpoint) =
        (canonicalEulerAPObservation endpoint).1 ∧
        (CanonicalEulerAPPathIsExact endpoint ↔
          (canonicalEulerAPObservation endpoint).1 = 0)) ∧
      (∃ endpoint : CanonicalEulerEndpoint,
        endpoint ∈ canonicalEulerEndpointSector cutoff s ∧
          canonicalEulerExteriorSeam endpoint = 0 ∧
          canonicalEulerAPPath endpoint ≠ 0) := by
  refine ⟨?_,
    exists_closedScalarSeam_with_nonzero_APPath cutoff s⟩
  intro endpoint
  exact ⟨canonicalEulerAPPath_readout endpoint,
    canonicalEulerAPPath_exact_iff_H1_zero endpoint⟩

end

end NativeCanonicalEulerRoleLabelledAPPathExecution
end AnalyticEEP
end HatHull
end EEPRH
