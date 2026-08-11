import EEPRH.AnalyticEEP.NativeEulerCAPAuthenticatedOccurrenceHilbert
import EEPRH.AnalyticEEP.NativeEulerCAPCrossRoleScaleIncidence
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The graded Hat scale connection

The authenticated occurrence lift is already a real-linear Hilbert isometry.
This file retains the tensor degree of the two native Fold products instead of
collapsing all five roles into one degree-one scalar carrier.

The three primitive roles have degree one, the collar has degree two, and the
outer boundary has degree three.  Tensor functoriality then forces the scale
weights `(1,1,1,2,3)` and makes both Fold/refinement squares commute for every
parameter.  Coarsening is covariant with the same degrees, so zeros are
preserved under every nonzero scale-frame change.

The last section gives the exact positive boundary exposed by this repair.
The tensor occurrence lift is lossless for every state, while its
parameter-weighted version is contractive on a nonzero degree-two state if
and only if the hierarchy multiplier is at most one.  Thus the graded
connection repairs Fold compatibility, but does not manufacture the
remaining parameter-weighted passivity theorem.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPGradedScaleConnection

open scoped TensorProduct RealInnerProductSpace
open NativeCriticalStripDependency
open NativeEulerCAPAuthenticatedOccurrenceHilbert
open NativeEulerCAPCrossRoleScaleIncidence
open NativeEulerCAPInterRoleJunction
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## Tensor-degree Hilbert carriers -/

/-- The already-proved authenticated parent carrier is the atomic Hat scale
line used by all primitive Euler roles. -/
abbrev AtomicHatParentHilbert := AuthenticatedEulerParentHilbert

/-- One authenticated CAP refinement of the atomic Hat scale line. -/
abbrev AtomicHatOccurrenceHilbert := AuthenticatedEulerOccurrenceHilbert

/-- Degree-two parent carrier for the prime--Archimedean Fold. -/
abbrev DegreeTwoHatParentHilbert :=
  AtomicHatParentHilbert ⊗[ℝ] AtomicHatParentHilbert

/-- Degree-two occurrence carrier. -/
abbrev DegreeTwoHatOccurrenceHilbert :=
  AtomicHatOccurrenceHilbert ⊗[ℝ] AtomicHatOccurrenceHilbert

/-- Degree-three parent carrier for the pole--collar Fold. -/
abbrev DegreeThreeHatParentHilbert :=
  AtomicHatParentHilbert ⊗[ℝ] DegreeTwoHatParentHilbert

/-- Degree-three occurrence carrier. -/
abbrev DegreeThreeHatOccurrenceHilbert :=
  AtomicHatOccurrenceHilbert ⊗[ℝ] DegreeTwoHatOccurrenceHilbert

/-- Native arithmetic degree of the five Euler roles, in the order
`prime, Archimedean, pole, collar, boundary`. -/
def eulerRoleDegree : Fin 5 → ℕ := ![1, 1, 1, 2, 3]

@[simp] theorem eulerRoleDegree_prime : eulerRoleDegree 0 = 1 := rfl
@[simp] theorem eulerRoleDegree_archimedean : eulerRoleDegree 1 = 1 := rfl
@[simp] theorem eulerRoleDegree_pole : eulerRoleDegree 2 = 1 := rfl
@[simp] theorem eulerRoleDegree_collar : eulerRoleDegree 3 = 2 := rfl
@[simp] theorem eulerRoleDegree_boundary : eulerRoleDegree 4 = 3 := rfl

/-! ## Tensor powers of the authenticated occurrence isometry -/

/-- Degree-two authenticated occurrence transport. -/
def degreeTwoOccurrenceW :
    DegreeTwoHatParentHilbert →ₗᵢ[ℝ]
      DegreeTwoHatOccurrenceHilbert :=
  TensorProduct.mapIsometry
    authenticatedOccurrenceW authenticatedOccurrenceW

/-- Degree-three authenticated occurrence transport. -/
def degreeThreeOccurrenceW :
    DegreeThreeHatParentHilbert →ₗᵢ[ℝ]
      DegreeThreeHatOccurrenceHilbert :=
  TensorProduct.mapIsometry
    authenticatedOccurrenceW degreeTwoOccurrenceW

/-- Degree-two transport is exactly lossless. -/
@[simp]
theorem degreeTwoOccurrenceW_norm
    (state : DegreeTwoHatParentHilbert) :
    ‖degreeTwoOccurrenceW state‖ = ‖state‖ :=
  degreeTwoOccurrenceW.norm_map state

/-- Degree-three transport is exactly lossless. -/
@[simp]
theorem degreeThreeOccurrenceW_norm
    (state : DegreeThreeHatParentHilbert) :
    ‖degreeThreeOccurrenceW state‖ = ‖state‖ :=
  degreeThreeOccurrenceW.norm_map state

/-- Tensor-product coarsening of the degree-two occurrence carrier.  This is
the tensor lift of the already-authenticated atomic conditional expectation.
Using the explicit tensor map avoids introducing any new geometric data. -/
def degreeTwoOccurrenceP :
    DegreeTwoHatOccurrenceHilbert →ₗ[ℝ]
      DegreeTwoHatParentHilbert :=
  TensorProduct.map authenticatedOccurrenceP.toLinearMap
    authenticatedOccurrenceP.toLinearMap

/-- Tensor-product coarsening of the degree-three occurrence carrier. -/
def degreeThreeOccurrenceP :
    DegreeThreeHatOccurrenceHilbert →ₗ[ℝ]
      DegreeThreeHatParentHilbert :=
  TensorProduct.map authenticatedOccurrenceP.toLinearMap
    degreeTwoOccurrenceP

/-- Coarsening recovers every degree-two parent tensor. -/
@[simp]
theorem degreeTwoOccurrenceP_W
    (state : DegreeTwoHatParentHilbert) :
    degreeTwoOccurrenceP (degreeTwoOccurrenceW state) = state := by
  induction state using TensorProduct.induction_on with
  | zero =>
      change degreeTwoOccurrenceP
          (degreeTwoOccurrenceW 0) = 0
      rw [degreeTwoOccurrenceW.map_zero,
        degreeTwoOccurrenceP.map_zero]
  | tmul left right =>
      simp [degreeTwoOccurrenceP, degreeTwoOccurrenceW]
  | add left right hleft hright =>
      simp_all

/-- Coarsening recovers every degree-three parent tensor. -/
@[simp]
theorem degreeThreeOccurrenceP_W
    (state : DegreeThreeHatParentHilbert) :
    degreeThreeOccurrenceP (degreeThreeOccurrenceW state) = state := by
  induction state using TensorProduct.induction_on with
  | zero =>
      change degreeThreeOccurrenceP
          (degreeThreeOccurrenceW 0) = 0
      rw [degreeThreeOccurrenceW.map_zero,
        degreeThreeOccurrenceP.map_zero]
  | tmul left right =>
      simp [degreeThreeOccurrenceP, degreeThreeOccurrenceW]
  | add left right hleft hright =>
      simp_all

/-! ## Native tensor Folds -/

/-- The first Fold retains its two atomic factors. -/
def degreeTwoParentFold
    (archimedean prime : AtomicHatParentHilbert) :
    DegreeTwoHatParentHilbert :=
  archimedean ⊗ₜ[ℝ] prime

/-- The first Fold after one authenticated occurrence refinement. -/
def degreeTwoOccurrenceFold
    (archimedean prime : AtomicHatOccurrenceHilbert) :
    DegreeTwoHatOccurrenceHilbert :=
  archimedean ⊗ₜ[ℝ] prime

/-- The second Fold retains the primitive pole factor and both collar
factors. -/
def degreeThreeParentFold
    (pole : AtomicHatParentHilbert)
    (collar : DegreeTwoHatParentHilbert) :
    DegreeThreeHatParentHilbert :=
  pole ⊗ₜ[ℝ] collar

/-- The second Fold after one authenticated occurrence refinement. -/
def degreeThreeOccurrenceFold
    (pole : AtomicHatOccurrenceHilbert)
    (collar : DegreeTwoHatOccurrenceHilbert) :
    DegreeThreeHatOccurrenceHilbert :=
  pole ⊗ₜ[ℝ] collar

/-- Authenticated refinement commutes with the degree-two Fold. -/
@[simp]
theorem degreeTwoOccurrenceW_fold
    (archimedean prime : AtomicHatParentHilbert) :
    degreeTwoOccurrenceW
        (degreeTwoParentFold archimedean prime) =
      degreeTwoOccurrenceFold
        (authenticatedOccurrenceW archimedean)
        (authenticatedOccurrenceW prime) := by
  rfl

/-- Authenticated refinement commutes with the degree-three Fold. -/
@[simp]
theorem degreeThreeOccurrenceW_fold
    (pole : AtomicHatParentHilbert)
    (collar : DegreeTwoHatParentHilbert) :
    degreeThreeOccurrenceW
        (degreeThreeParentFold pole collar) =
      degreeThreeOccurrenceFold
        (authenticatedOccurrenceW pole)
        (degreeTwoOccurrenceW collar) := by
  rfl

/-- One complete graded parent state. -/
structure GradedEulerCAPParentState where
  prime : AtomicHatParentHilbert
  archimedean : AtomicHatParentHilbert
  pole : AtomicHatParentHilbert
  collar : DegreeTwoHatParentHilbert
  boundary : DegreeThreeHatParentHilbert

/-- One complete graded occurrence state. -/
structure GradedEulerCAPOccurrenceState where
  prime : AtomicHatOccurrenceHilbert
  archimedean : AtomicHatOccurrenceHilbert
  pole : AtomicHatOccurrenceHilbert
  collar : DegreeTwoHatOccurrenceHilbert
  boundary : DegreeThreeHatOccurrenceHilbert

@[ext]
theorem GradedEulerCAPParentState.ext
    {left right : GradedEulerCAPParentState}
    (hprime : left.prime = right.prime)
    (harchimedean : left.archimedean = right.archimedean)
    (hpole : left.pole = right.pole)
    (hcollar : left.collar = right.collar)
    (hboundary : left.boundary = right.boundary) :
    left = right := by
  cases left
  cases right
  simp_all

@[ext]
theorem GradedEulerCAPOccurrenceState.ext
    {left right : GradedEulerCAPOccurrenceState}
    (hprime : left.prime = right.prime)
    (harchimedean : left.archimedean = right.archimedean)
    (hpole : left.pole = right.pole)
    (hcollar : left.collar = right.collar)
    (hboundary : left.boundary = right.boundary) :
    left = right := by
  cases left
  cases right
  simp_all

/-- Build the two composite roles from three primitive parent currents. -/
def nativeTensorFoldParentState
    (prime archimedean pole : AtomicHatParentHilbert) :
    GradedEulerCAPParentState :=
  let collar := degreeTwoParentFold archimedean prime
  {
    prime := prime
    archimedean := archimedean
    pole := pole
    collar := collar
    boundary := degreeThreeParentFold pole collar
  }

/-- Build the two composite roles after occurrence refinement. -/
def nativeTensorFoldOccurrenceState
    (prime archimedean pole : AtomicHatOccurrenceHilbert) :
    GradedEulerCAPOccurrenceState :=
  let collar := degreeTwoOccurrenceFold archimedean prime
  {
    prime := prime
    archimedean := archimedean
    pole := pole
    collar := collar
    boundary := degreeThreeOccurrenceFold pole collar
  }

/-- Unweighted graded occurrence transport. -/
def gradedOccurrenceTransport
    (state : GradedEulerCAPParentState) :
    GradedEulerCAPOccurrenceState where
  prime := authenticatedOccurrenceW state.prime
  archimedean := authenticatedOccurrenceW state.archimedean
  pole := authenticatedOccurrenceW state.pole
  collar := degreeTwoOccurrenceW state.collar
  boundary := degreeThreeOccurrenceW state.boundary

/-- The complete native tensor Fold commutes with authenticated occurrence
transport. -/
theorem gradedOccurrenceTransport_nativeTensorFold
    (prime archimedean pole : AtomicHatParentHilbert) :
    gradedOccurrenceTransport
        (nativeTensorFoldParentState prime archimedean pole) =
      nativeTensorFoldOccurrenceState
        (authenticatedOccurrenceW prime)
        (authenticatedOccurrenceW archimedean)
        (authenticatedOccurrenceW pole) := by
  apply GradedEulerCAPOccurrenceState.ext <;> rfl

/-! ## The parameter-dependent graded scale connection -/

/-- Atomic parameter-weighted occurrence transport. -/
def scaledAtomicOccurrenceTransport
    (multiplier : ℝ) (state : AtomicHatParentHilbert) :
    AtomicHatOccurrenceHilbert :=
  multiplier • authenticatedOccurrenceW state

/-- Degree-two parameter-weighted occurrence transport. -/
def scaledDegreeTwoOccurrenceTransport
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    DegreeTwoHatOccurrenceHilbert :=
  multiplier ^ 2 • degreeTwoOccurrenceW state

/-- Degree-three parameter-weighted occurrence transport. -/
def scaledDegreeThreeOccurrenceTransport
    (multiplier : ℝ) (state : DegreeThreeHatParentHilbert) :
    DegreeThreeHatOccurrenceHilbert :=
  multiplier ^ 3 • degreeThreeOccurrenceW state

/-- Parameter-weighted graded transport of all five roles. -/
def scaledGradedOccurrenceTransport
    (multiplier : ℝ)
    (state : GradedEulerCAPParentState) :
    GradedEulerCAPOccurrenceState where
  prime := scaledAtomicOccurrenceTransport multiplier state.prime
  archimedean :=
    scaledAtomicOccurrenceTransport multiplier state.archimedean
  pole := scaledAtomicOccurrenceTransport multiplier state.pole
  collar := scaledDegreeTwoOccurrenceTransport multiplier state.collar
  boundary :=
    scaledDegreeThreeOccurrenceTransport multiplier state.boundary

/-- Degree-two scale transport commutes with the first Fold. -/
theorem scaledDegreeTwoOccurrenceTransport_fold
    (multiplier : ℝ)
    (archimedean prime : AtomicHatParentHilbert) :
    scaledDegreeTwoOccurrenceTransport multiplier
        (degreeTwoParentFold archimedean prime) =
      degreeTwoOccurrenceFold
        (scaledAtomicOccurrenceTransport multiplier archimedean)
        (scaledAtomicOccurrenceTransport multiplier prime) := by
  change
    multiplier ^ 2 •
        degreeTwoOccurrenceW
          (degreeTwoParentFold archimedean prime) =
      (multiplier • authenticatedOccurrenceW archimedean) ⊗ₜ[ℝ]
        (multiplier • authenticatedOccurrenceW prime)
  rw [degreeTwoOccurrenceW_fold,
    TensorProduct.smul_tmul_smul]
  simp only [degreeTwoOccurrenceFold, pow_two]

/-- Degree-three scale transport commutes with the second Fold. -/
theorem scaledDegreeThreeOccurrenceTransport_fold
    (multiplier : ℝ)
    (pole : AtomicHatParentHilbert)
    (collar : DegreeTwoHatParentHilbert) :
    scaledDegreeThreeOccurrenceTransport multiplier
        (degreeThreeParentFold pole collar) =
      degreeThreeOccurrenceFold
        (scaledAtomicOccurrenceTransport multiplier pole)
        (scaledDegreeTwoOccurrenceTransport multiplier collar) := by
  change
    multiplier ^ 3 •
        degreeThreeOccurrenceW
          (degreeThreeParentFold pole collar) =
      (multiplier • authenticatedOccurrenceW pole) ⊗ₜ[ℝ]
        (multiplier ^ 2 • degreeTwoOccurrenceW collar)
  rw [degreeThreeOccurrenceW_fold,
    TensorProduct.smul_tmul_smul]
  simp only [degreeThreeOccurrenceFold, pow_succ, mul_comm]

/-- The complete parameter-dependent scale connection is native to both
tensor Folds for every multiplier. -/
theorem scaledGradedOccurrenceTransport_nativeTensorFold
    (multiplier : ℝ)
    (prime archimedean pole : AtomicHatParentHilbert) :
    scaledGradedOccurrenceTransport multiplier
        (nativeTensorFoldParentState prime archimedean pole) =
      nativeTensorFoldOccurrenceState
        (scaledAtomicOccurrenceTransport multiplier prime)
        (scaledAtomicOccurrenceTransport multiplier archimedean)
        (scaledAtomicOccurrenceTransport multiplier pole) := by
  apply GradedEulerCAPOccurrenceState.ext
  · rfl
  · rfl
  · rfl
  · exact scaledDegreeTwoOccurrenceTransport_fold
      multiplier archimedean prime
  · change
      scaledDegreeThreeOccurrenceTransport multiplier
          (degreeThreeParentFold pole
            (degreeTwoParentFold archimedean prime)) =
        degreeThreeOccurrenceFold
          (scaledAtomicOccurrenceTransport multiplier pole)
          (degreeTwoOccurrenceFold
            (scaledAtomicOccurrenceTransport multiplier archimedean)
            (scaledAtomicOccurrenceTransport multiplier prime))
    rw [scaledDegreeThreeOccurrenceTransport_fold]
    rw [scaledDegreeTwoOccurrenceTransport_fold]

/-! ## Covariant coarsening/readout -/

/-- Coarsen every tensor degree with the adjoints of the authenticated
occurrence isometries. -/
def gradedOccurrenceCoarsen
    (state : GradedEulerCAPOccurrenceState) :
    GradedEulerCAPParentState where
  prime := authenticatedOccurrenceP state.prime
  archimedean := authenticatedOccurrenceP state.archimedean
  pole := authenticatedOccurrenceP state.pole
  collar := degreeTwoOccurrenceP state.collar
  boundary := degreeThreeOccurrenceP state.boundary

/-- Native graded scale action in the parent scale frame. -/
def gradedParentScaleAction
    (multiplier : ℝ)
    (state : GradedEulerCAPParentState) :
    GradedEulerCAPParentState where
  prime := multiplier • state.prime
  archimedean := multiplier • state.archimedean
  pole := multiplier • state.pole
  collar := multiplier ^ 2 • state.collar
  boundary := multiplier ^ 3 • state.boundary

/-- Coarsening the graded connection gives the exact degree-weighted parent
readout. -/
theorem gradedOccurrenceCoarsen_scaledTransport
    (multiplier : ℝ)
    (state : GradedEulerCAPParentState) :
    gradedOccurrenceCoarsen
        (scaledGradedOccurrenceTransport multiplier state) =
      gradedParentScaleAction multiplier state := by
  apply GradedEulerCAPParentState.ext <;>
    simp [gradedOccurrenceCoarsen, scaledGradedOccurrenceTransport,
      gradedParentScaleAction, scaledAtomicOccurrenceTransport,
      scaledDegreeTwoOccurrenceTransport,
      scaledDegreeThreeOccurrenceTransport]

/-- The degree-two parent readout is covariant with weight two. -/
theorem degreeTwoCoarsen_scaledTransport
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    degreeTwoOccurrenceP
        (scaledDegreeTwoOccurrenceTransport multiplier state) =
      multiplier ^ 2 • state := by
  simp [scaledDegreeTwoOccurrenceTransport]

/-- The degree-three parent readout is covariant with weight three. -/
theorem degreeThreeCoarsen_scaledTransport
    (multiplier : ℝ) (state : DegreeThreeHatParentHilbert) :
    degreeThreeOccurrenceP
        (scaledDegreeThreeOccurrenceTransport multiplier state) =
      multiplier ^ 3 • state := by
  simp [scaledDegreeThreeOccurrenceTransport]

/-- Every nonzero scale frame preserves the zero set of the collar readout. -/
theorem degreeTwoCoarsen_scaled_eq_zero_iff
    {multiplier : ℝ} (hmultiplier : multiplier ≠ 0)
    (state : DegreeTwoHatParentHilbert) :
    degreeTwoOccurrenceP
        (scaledDegreeTwoOccurrenceTransport multiplier state) = 0 ↔
      state = 0 := by
  rw [degreeTwoCoarsen_scaledTransport]
  simp [hmultiplier]

/-- Every nonzero scale frame preserves the zero set of the boundary
readout. -/
theorem degreeThreeCoarsen_scaled_eq_zero_iff
    {multiplier : ℝ} (hmultiplier : multiplier ≠ 0)
    (state : DegreeThreeHatParentHilbert) :
    degreeThreeOccurrenceP
        (scaledDegreeThreeOccurrenceTransport multiplier state) = 0 ↔
      state = 0 := by
  rw [degreeThreeCoarsen_scaledTransport]
  simp [hmultiplier]

/-! ## Positive degree-two ledger and the exact remaining boundary -/

/-- Orthogonal visible projection on the degree-two occurrence carrier. -/
def degreeTwoVisibleProjection
    (state : DegreeTwoHatOccurrenceHilbert) :
    DegreeTwoHatOccurrenceHilbert :=
  degreeTwoOccurrenceW (degreeTwoOccurrenceP state)

/-- Degree-two incidence detail. -/
def degreeTwoOccurrenceDetail
    (state : DegreeTwoHatOccurrenceHilbert) :
    DegreeTwoHatOccurrenceHilbert :=
  state - degreeTwoVisibleProjection state

/-- A genuine tensor occurrence lift has zero degree-two detail. -/
@[simp]
theorem degreeTwoOccurrenceDetail_W
    (state : DegreeTwoHatParentHilbert) :
    degreeTwoOccurrenceDetail (degreeTwoOccurrenceW state) = 0 := by
  unfold degreeTwoOccurrenceDetail degreeTwoVisibleProjection
  rw [degreeTwoOccurrenceP_W]
  exact sub_self _

/-- The exact norm of parameter-weighted degree-two transport. -/
theorem norm_scaledDegreeTwoOccurrenceTransport
    (multiplier : ℝ) (state : DegreeTwoHatParentHilbert) :
    ‖scaledDegreeTwoOccurrenceTransport multiplier state‖ =
      multiplier ^ 2 * ‖state‖ := by
  rw [scaledDegreeTwoOccurrenceTransport, norm_smul,
    degreeTwoOccurrenceW_norm, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg multiplier)]

/-- On a nonzero state, contractivity of the parameter-weighted degree-two
connection is exactly the scalar inequality `multiplier² ≤ 1`. -/
theorem scaledDegreeTwo_contractive_iff
    {multiplier : ℝ}
    {state : DegreeTwoHatParentHilbert} (hstate : state ≠ 0) :
    ‖scaledDegreeTwoOccurrenceTransport multiplier state‖ ≤ ‖state‖ ↔
      multiplier ^ 2 ≤ 1 := by
  rw [norm_scaledDegreeTwoOccurrenceTransport]
  have hnorm : 0 < ‖state‖ := norm_pos_iff.mpr hstate
  constructor <;> intro h
  · nlinarith
  · nlinarith

/-- For the native hierarchy multiplier, nonzero degree-two contractivity is
exactly the forward half of the critical-line conclusion.  This theorem is a
boundary audit, not an admission premise. -/
theorem hierarchyDegreeTwo_contractive_iff_upperHalf
    (point : SpectralPoint)
    {state : DegreeTwoHatParentHilbert} (hstate : state ≠ 0) :
    ‖scaledDegreeTwoOccurrenceTransport
        (hierarchyMultiplier point) state‖ ≤ ‖state‖ ↔
      point.1 ≤ (1 / 2 : ℝ) := by
  rw [scaledDegreeTwo_contractive_iff
    hstate]
  have hpositive : 0 < hierarchyMultiplier point :=
    hierarchyMultiplier_pos point
  have hsquare :
      hierarchyMultiplier point ^ 2 ≤ 1 ↔
        hierarchyMultiplier point ≤ 1 := by
    constructor
    · intro h
      nlinarith
    · intro h
      have hnonneg : 0 ≤ hierarchyMultiplier point := le_of_lt hpositive
      have hproduct :
          0 ≤ (1 - hierarchyMultiplier point) *
            (1 + hierarchyMultiplier point) :=
        mul_nonneg (sub_nonneg.mpr h) (by linarith)
      nlinarith
  rw [hsquare, hierarchyMultiplier_le_one_iff]

end

end NativeEulerCAPGradedScaleConnection
end AnalyticEEP
end HatHull
end EEPRH
