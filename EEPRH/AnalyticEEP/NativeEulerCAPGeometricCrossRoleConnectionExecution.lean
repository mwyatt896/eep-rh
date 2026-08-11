import EEPRH.AnalyticEEP.NativeEulerCAPMixedCrossRoleScaleIncidenceExecution
import EEPRH.AnalyticEEP.NativeJointArithmeticHatConnection

/-!
# Execution of the geometric cross-role AP-connection gate

Wave 70 proved that the exact AP boundary and substitution remain local in
each of the five arithmetic roles.  The intended repair asks whether the
role-blind geometric seam data can nevertheless determine a nontrivial role
transport canonically.

This file formalizes the corresponding naturality test.  A transport derived
from geometry alone cannot depend on arbitrary names assigned to the five
arithmetic roles, so it must commute with every relabeling of those roles.
On a carrier with at least three roles, every permutation commuting pointwise
with all role relabelings is the identity.  The five-role EEP carrier therefore
admits no genuinely mixing geometry-only seam transport.

The result does not rule out an enriched EEP seam connection.  It proves that
such a connection must contain authenticated arithmetic-role data beyond the
currently role-blind AP edge/face tables.  This is the exact first
falsification gate of the approved intended proof.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPGeometricCrossRoleConnectionExecution

open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPTileFirst
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Role-blind geometric seam transport -/

/-- A role transport attached to each AP edge and natural under every
renaming of the five arithmetic roles.  The naturality law is the formal
content of saying that the construction uses only role-blind geometric AP
data. -/
structure GeometryOnlySeamConnection where
  transport : AP.Edge → Equiv.Perm CrossRoleScalePort
  relabel_natural :
    ∀ (edge : AP.Edge) (relabel : Equiv.Perm CrossRoleScalePort)
      (role : CrossRoleScalePort),
      transport edge (relabel role) = relabel (transport edge role)

/-- Among five roles there is always a third role distinct from any selected
pair. -/
theorem exists_third_crossRoleScalePort
    (left right : CrossRoleScalePort) :
    ∃ third : CrossRoleScalePort, third ≠ left ∧ third ≠ right := by
  fin_cases left <;> fin_cases right <;>
    first
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

/-- A geometry-only seam connection fixes every arithmetic role.  The proof
uses a relabeling that fixes the input role but swaps its alleged image with
a third role. -/
theorem geometryOnlySeamConnection_transport_apply
    (connection : GeometryOnlySeamConnection)
    (edge : AP.Edge) (role : CrossRoleScalePort) :
    connection.transport edge role = role := by
  by_contra hne
  let image : CrossRoleScalePort := connection.transport edge role
  have himage_ne : image ≠ role := by
    simpa [image] using hne
  obtain ⟨third, hthird_role, hthird_image⟩ :=
    exists_third_crossRoleScalePort role image
  have hfix : Equiv.swap image third role = role := by
    exact Equiv.swap_apply_of_ne_of_ne himage_ne.symm hthird_role.symm
  have hnatural := connection.relabel_natural edge
    (Equiv.swap image third) role
  rw [hfix] at hnatural
  change image = Equiv.swap image third image at hnatural
  rw [Equiv.swap_apply_left] at hnatural
  exact hthird_image hnatural.symm

/-- Hence every geometry-only role transport is the identity permutation on
every AP edge. -/
theorem geometryOnlySeamConnection_transport_eq_refl
    (connection : GeometryOnlySeamConnection)
    (edge : AP.Edge) :
    connection.transport edge = Equiv.refl CrossRoleScalePort := by
  apply Equiv.ext
  intro role
  exact geometryOnlySeamConnection_transport_apply connection edge role

/-- A seam transport genuinely mixes roles when some edge sends one role to
a different role. -/
def GenuinelyMixesRoles
    (transport : AP.Edge → Equiv.Perm CrossRoleScalePort) : Prop :=
  ∃ edge role, transport edge role ≠ role

/-- No connection derived solely from role-blind AP geometry genuinely mixes
the arithmetic roles. -/
theorem geometryOnlySeamConnection_not_genuinelyMixing
    (connection : GeometryOnlySeamConnection) :
    ¬ GenuinelyMixesRoles connection.transport := by
  rintro ⟨edge, role, hmix⟩
  exact hmix
    (geometryOnlySeamConnection_transport_apply connection edge role)

/-! ## What an enriched connection must add -/

/-- Candidate role transport before authentication. -/
abbrev CrossRoleSeamTransport :=
  AP.Edge → Equiv.Perm CrossRoleScalePort

/-- An enriched seam candidate records an actually nontrivial transport.  It
does not yet claim that the transport is derived from Hat/CAP incidence. -/
structure EnrichedCrossRoleSeamCandidate where
  transport : CrossRoleSeamTransport
  genuinelyMixes : GenuinelyMixesRoles transport

/-- Every genuinely mixing candidate must break the complete role-relabeling
symmetry of the bare AP geometry.  Thus it requires authenticated arithmetic
role information in addition to the current AP edge type. -/
theorem enrichedCandidate_requires_roleData
    (candidate : EnrichedCrossRoleSeamCandidate) :
    ¬ (∀ (edge : AP.Edge)
        (relabel : Equiv.Perm CrossRoleScalePort)
        (role : CrossRoleScalePort),
        candidate.transport edge (relabel role) =
          relabel (candidate.transport edge role)) := by
  intro hnatural
  let connection : GeometryOnlySeamConnection :=
    { transport := candidate.transport
      relabel_natural := hnatural }
  exact geometryOnlySeamConnection_not_genuinelyMixing connection
    candidate.genuinelyMixes

/-! ## Relabeling symmetry of the presently authenticated product data -/

/-- Relabel only the arithmetic-role coordinate of an AP face current. -/
def relabelRoleIndexedAPFaceState
    (relabel : Equiv.Perm CrossRoleScalePort)
    (state :
      NativeEulerCAPMixedCrossRoleScaleIncidenceExecution.RoleIndexedAPFace →
        AP.XiCoeff ℤ) :
    NativeEulerCAPMixedCrossRoleScaleIncidenceExecution.RoleIndexedAPFace →
      AP.XiCoeff ℤ :=
  fun output => state (relabel.symm output.1, output.2)

/-- Relabel only the arithmetic-role coordinate of an AP edge current. -/
def relabelRoleIndexedAPEdgeState
    (relabel : Equiv.Perm CrossRoleScalePort)
    (state :
      NativeEulerCAPMixedCrossRoleScaleIncidenceExecution.RoleIndexedAPEdge →
        AP.XiCoeff ℤ) :
    NativeEulerCAPMixedCrossRoleScaleIncidenceExecution.RoleIndexedAPEdge →
      AP.XiCoeff ℤ :=
  fun output => state (relabel.symm output.1, output.2)

/-- The existing AP boundary is equivariant under every permutation of the
arithmetic-role labels. -/
theorem roleIndexedAPFaceBoundary_relabel
    (relabel : Equiv.Perm CrossRoleScalePort)
    (state :
      NativeEulerCAPMixedCrossRoleScaleIncidenceExecution.RoleIndexedAPFace →
        AP.XiCoeff ℤ) :
    NativeEulerCAPMixedCrossRoleScaleIncidenceExecution.roleIndexedAPFaceBoundary
        (relabelRoleIndexedAPFaceState relabel state) =
      relabelRoleIndexedAPEdgeState relabel
        (NativeEulerCAPMixedCrossRoleScaleIncidenceExecution.roleIndexedAPFaceBoundary
          state) := by
  funext output
  rcases output with ⟨role, edge⟩
  rfl

/-- The occurrence-derived AP face substitution is likewise equivariant
under every arithmetic-role relabeling. -/
theorem roleIndexedAPFaceSubstitution_relabel
    (relabel : Equiv.Perm CrossRoleScalePort)
    (state :
      NativeEulerCAPMixedCrossRoleScaleIncidenceExecution.RoleIndexedAPFace →
        AP.XiCoeff ℤ) :
    NativeEulerCAPMixedCrossRoleScaleIncidenceExecution.roleIndexedAPFaceSubstitution
        (relabelRoleIndexedAPFaceState relabel state) =
      relabelRoleIndexedAPFaceState relabel
        (NativeEulerCAPMixedCrossRoleScaleIncidenceExecution.roleIndexedAPFaceSubstitution
          state) := by
  funext output
  rcases output with ⟨role, face⟩
  rfl

/-! ## The residual symmetry of the abstract Fold law -/

/-- Parameter-free nonlinear Fold legality on five role coordinates. -/
def SatisfiesAbstractFiveRoleFold
    (state : CrossRoleScalePort → PhaseScalar) : Prop :=
  state 3 = state 1 * state 0 ∧
    state 4 = state 2 * state 3

/-- Swap the two commutative inputs of the first Fold while retaining pole,
collar, and exterior coordinates. -/
def swapPrimeArchimedeanRoleState
    (state : CrossRoleScalePort → PhaseScalar) :
    CrossRoleScalePort → PhaseScalar :=
  fun role => state (Equiv.swap (0 : CrossRoleScalePort) 1 role)

/-- The parameter-free Fold equations cannot distinguish the prime and
Archimedean input labels: their swap is an exact structural symmetry. -/
theorem satisfiesAbstractFiveRoleFold_swapPrimeArchimedean_iff
    (state : CrossRoleScalePort → PhaseScalar) :
    SatisfiesAbstractFiveRoleFold
        (swapPrimeArchimedeanRoleState state) ↔
      SatisfiesAbstractFiveRoleFold state := by
  simp [SatisfiesAbstractFiveRoleFold,
    swapPrimeArchimedeanRoleState, Equiv.swap_apply_def, mul_comm]

/-- The combined role-local AP transport and parameter-free Fold form retain
at least the prime/Archimedean relabeling symmetry.  Therefore those
structures alone do not canonically attach the two arithmetic inputs to
different AP seam types. -/
theorem currentProductData_retains_primeArchimedean_symmetry
    (state : CrossRoleScalePort → PhaseScalar) :
    SatisfiesAbstractFiveRoleFold state →
      SatisfiesAbstractFiveRoleFold
        (swapPrimeArchimedeanRoleState state) := by
  exact
    (satisfiesAbstractFiveRoleFold_swapPrimeArchimedean_iff state).mpr

/-! ## Bundled first-gate result -/

/-- The authenticated occurrence connection remains role-local, while every
role-relabeling-natural AP seam permutation is trivial.  This bundles the
existing concrete locality theorem with the new abstract no-go theorem. -/
theorem geometricCrossRoleConnection_firstGate
    (connection : GeometryOnlySeamConnection)
    (state : NativeJointArithmeticHatConnection.JointArithmeticHatFineHilbert)
    (kind : EulerCAPCellKind)
    (hzero : ∀ occurrence : CAPOccurrence,
      state (kind, occurrence) = 0)
    (parent : MetaTile) :
    NativeJointArithmeticHatConnection.jointArithmeticHatConditionalConnection
        state (kind, parent) = 0 ∧
      ¬ GenuinelyMixesRoles connection.transport := by
  exact ⟨
    NativeJointArithmeticHatConnection.jointConnection_role_zero_of_fine_role_zero
      state kind hzero parent,
    geometryOnlySeamConnection_not_genuinelyMixing connection⟩

end

end NativeEulerCAPGeometricCrossRoleConnectionExecution
end AnalyticEEP
end HatHull
end EEPRH
