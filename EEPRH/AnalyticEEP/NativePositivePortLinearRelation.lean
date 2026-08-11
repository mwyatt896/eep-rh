import EEPRH.AnalyticEEP.NativeContinuousThetaCAPSelfAdjointBoundary

/-!
# Parameter-independent positive port relations

This file supplies the operator-relation layer required by the bilateral
theta/CAP construction.  A port profile carries an input observable, its
scale image, and two boundary traces.  The closed domain is defined by a
fixed, parameter-independent seam.  If the seam preserves the boundary
symplectic form and the primitive Green identity has no interior remainder,
the resulting graph relation is symmetric.

The construction deliberately uses a linear relation rather than an
ordinary operator.  It therefore retains source/reservoir representatives
which may have the same visible gauge.  No spectral parameter, Xi zero,
critical-line statement, or RH premise occurs in the carrier or closed
domain.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativePositivePortLinearRelation

noncomputable section

variable {Profile Hilbert Boundary : Type*}
  [AddCommGroup Profile] [Module ℂ Profile]
  [NormedAddCommGroup Hilbert] [InnerProductSpace ℂ Hilbert]
  [NormedAddCommGroup Boundary] [InnerProductSpace ℂ Boundary]

/-- The Hermitian symplectic form on a pair of boundary ports. -/
def boundaryGreenForm
    (left right : Boundary × Boundary) : ℂ :=
  inner ℂ left.2 right.1 - inner ℂ left.1 right.2

/-- Complete parameter-independent boundary data for a positive port.

`green_identity` is the global form of the primitive CAP incidence ledger:
the failure of interior symmetry is exactly the outgoing boundary form minus
the incoming boundary form. -/
structure PositivePortBoundarySystem where
  input : Profile →ₗ[ℂ] Hilbert
  output : Profile →ₗ[ℂ] Hilbert
  incoming : Profile →ₗ[ℂ] (Boundary × Boundary)
  outgoing : Profile →ₗ[ℂ] (Boundary × Boundary)
  seam : (Boundary × Boundary) ≃ₗ[ℂ] (Boundary × Boundary)
  seam_preserves_green : ∀ left right,
    boundaryGreenForm (seam left) (seam right) =
      boundaryGreenForm left right
  green_identity : ∀ left right,
    inner ℂ (output left) (input right) -
        inner ℂ (input left) (output right) =
      boundaryGreenForm (outgoing left) (outgoing right) -
        boundaryGreenForm (incoming left) (incoming right)

namespace PositivePortBoundarySystem

variable (system : PositivePortBoundarySystem
  (Profile := Profile) (Hilbert := Hilbert) (Boundary := Boundary))

/-- Profiles whose outgoing port is obtained from the incoming port by the
fixed CAP seam. -/
def closedDomain : Submodule ℂ Profile :=
  LinearMap.ker
    (system.outgoing - system.seam.toLinearMap.comp system.incoming)

/-- The defining seam equation of a closed-domain profile. -/
theorem outgoing_eq_seam_incoming
    (state : system.closedDomain) :
    system.outgoing state = system.seam (system.incoming state) := by
  have h := state.property
  change
    (system.outgoing - system.seam.toLinearMap.comp system.incoming)
        (state : Profile) = 0 at h
  simpa using sub_eq_zero.mp h

/-- Graph edge supplied by one closed port profile. -/
def closedGraphMap : system.closedDomain →ₗ[ℂ] (Hilbert × Hilbert) where
  toFun := fun state =>
    (system.input (state : Profile), system.output (state : Profile))
  map_add' := by
    intro left right
    simp
  map_smul' := by
    intro scalar state
    simp

/-- The parameter-independent closed port as a linear relation. -/
def closedRelation : Submodule ℂ (Hilbert × Hilbert) :=
  LinearMap.range system.closedGraphMap

/-- The Green form vanishes on any pair of closed profiles. -/
theorem closed_green_eq_zero
    (left right : system.closedDomain) :
    inner ℂ (system.output left) (system.input right) -
        inner ℂ (system.input left) (system.output right) = 0 := by
  rw [system.green_identity]
  rw [system.outgoing_eq_seam_incoming left,
    system.outgoing_eq_seam_incoming right,
    system.seam_preserves_green]
  exact sub_self _

/-- A linear relation is symmetric when it is contained in its Hilbert
adjoint relation. -/
def IsSymmetricRelation
    (relation : Submodule ℂ (Hilbert × Hilbert)) : Prop :=
  relation ≤ relation.adjoint

/-- Primitive Green transport plus a Green-preserving closed seam makes the
closed port relation symmetric. -/
theorem closedRelation_isSymmetric :
    IsSymmetricRelation system.closedRelation := by
  intro edge hedge
  rw [Submodule.mem_adjoint_iff]
  rintro first second htest
  rcases hedge with ⟨left, rfl⟩
  rcases htest with ⟨right, hright⟩
  have hfirst := congrArg Prod.fst hright
  have hsecond := congrArg Prod.snd hright
  change system.input (right : Profile) = first at hfirst
  change system.output (right : Profile) = second at hsecond
  change inner ℂ second
      (system.input (left : Profile)) -
    inner ℂ first (system.output (left : Profile)) = 0
  rw [← hfirst, ← hsecond]
  exact system.closed_green_eq_zero right left

/-- Self-adjointness of a linear relation. -/
def IsSelfAdjointRelation
    (relation : Submodule ℂ (Hilbert × Hilbert)) : Prop :=
  relation = relation.adjoint

/-- A self-adjoint relation is symmetric. -/
theorem IsSelfAdjointRelation.isSymmetric
    {relation : Submodule ℂ (Hilbert × Hilbert)}
    (hself : IsSelfAdjointRelation relation) :
    IsSymmetricRelation relation := by
  intro edge hedge
  rw [hself] at hedge
  exact hedge

/-- A nonzero eigen-edge in a symmetric positive relation has real
eigenvalue.  This is the relation-valued Hilbert--Polya calculation. -/
theorem eigenvalue_im_eq_zero_of_symmetricRelation
    {relation : Submodule ℂ (Hilbert × Hilbert)}
    (hsymmetric : IsSymmetricRelation relation)
    {alpha : ℂ} {state : Hilbert}
    (hedge : (state, (-alpha) • state) ∈ relation)
    (hstate : state ≠ 0) :
    alpha.im = 0 := by
  have hadjoint : (state, (-alpha) • state) ∈ relation.adjoint :=
    hsymmetric hedge
  rw [Submodule.mem_adjoint_iff] at hadjoint
  have hgreen := hadjoint state ((-alpha) • state) hedge
  rw [inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K] at hgreen
  have hnormReal : ‖state‖ ≠ 0 := norm_ne_zero_iff.mpr hstate
  have hnormComplex : ((‖state‖ : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hnormReal)
  have hcoefficient : starRingEnd ℂ (-alpha) = -alpha :=
    mul_right_cancel₀ hnormComplex (sub_eq_zero.mp hgreen)
  have himag := congrArg Complex.im hcoefficient
  simp at himag
  linarith

end PositivePortBoundarySystem

end

end NativePositivePortLinearRelation
end AnalyticEEP
end HatHull
end EEPRH
