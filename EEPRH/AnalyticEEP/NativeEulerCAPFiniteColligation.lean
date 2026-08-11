import EEPRH.AnalyticEEP.NativeEulerCAPOccurrencePorts

/-!
# Finite CAP substitution as lift, route, and projection

The usual four-face CAP substitution is a compressed operator: all child
occurrences with the same output face have already been summed.  Here it is
factored through the twenty-two labelled occurrence ports.

The lift attaches the exact source orientation phase to every authenticated
parent/slot occurrence.  The projection forgets the parent and slot only at
the final step by summing ports with the same child face.  Their composite is
proved to be exactly the published CAP face substitution.

Combined with the positive occurrence-energy theorem, this identifies the
finite detail carrier explicitly: it is the occurrence information forgotten
by the final coarsening map, rather than an assumed square-root residual.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerCAPFiniteColligation

open scoped BigOperators QuadraticAlgebra
open MetaTile
open CAPSourceDisplacementTable
open NativeEulerCAPOccurrencePorts

noncomputable section

/-- Exact CAP face port over a scalar coefficient ring. -/
abbrev CAPFacePort (R : Type*) [CommRing R] :=
  AP.Face → AP.XiCoeff R

/-- Coefficient extension from the authenticated integral `ξ` ring. -/
def xiCoeffIntCast
    (R : Type*) [CommRing R] :
    AP.XiCoeff ℤ →+* AP.XiCoeff R where
  toFun value := ⟨(value.re : R), (value.im : R)⟩
  map_zero' := by
    ext <;> simp
  map_one' := by
    ext <;> simp
  map_add' left right := by
    ext <;> simp
  map_mul' left right := by
    ext <;>
      simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

@[simp]
theorem xiCoeffIntCast_xi
    {R : Type*} [CommRing R] :
    xiCoeffIntCast R (AP.xi : AP.XiCoeff ℤ) =
      (AP.xi : AP.XiCoeff R) := by
  ext <;> simp [xiCoeffIntCast, AP.xi]

/-- Exact phase-routed value on every authenticated occurrence port. -/
def orientedOccurrenceLift
    {R : Type*} [CommRing R]
    (current : CAPFacePort R) :
    OccurrenceCAPPort (AP.XiCoeff R) :=
  fun occurrence =>
    (AP.xi : AP.XiCoeff R) ^ occurrence.orientation.1 *
      current
        (CAPAPFaceSubstitution.metaTileFace occurrence.parent)

/-- Scalar extension of one occurrence-derived face-substitution entry. -/
def occurrenceFaceSubstitutionEntry
    (R : Type*) [CommRing R]
    (child parent : AP.Face) : AP.XiCoeff R :=
  ∑ slot : ChildSlot
      (CAPAPFaceSubstitution.faceMetaTile parent),
    if childType
          (CAPAPFaceSubstitution.faceMetaTile parent) slot =
        CAPAPFaceSubstitution.faceMetaTile child then
      (AP.xi : AP.XiCoeff R) ^
        (sourceChildOrientation
          (CAPAPFaceSubstitution.faceMetaTile parent) slot).1
    else 0

/-- The scalar occurrence sum is coefficient extension of the integral one. -/
theorem occurrenceFaceSubstitutionEntry_eq_intCast
    {R : Type*} [CommRing R]
    (child parent : AP.Face) :
    occurrenceFaceSubstitutionEntry R child parent =
      xiCoeffIntCast R
        (CAPAPFaceSubstitution.faceSubstitutionEntry child parent) := by
  unfold occurrenceFaceSubstitutionEntry
    CAPAPFaceSubstitution.faceSubstitutionEntry
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro slot _
  by_cases hchild :
      childType (CAPAPFaceSubstitution.faceMetaTile parent) slot =
        CAPAPFaceSubstitution.faceMetaTile child
  · simp [hchild]
  · simp [hchild]

set_option maxHeartbeats 1000000 in
/-- Integral authentication scalar-extends to the displayed CAP matrix. -/
theorem xiCoeffIntCast_faceSubstitutionEntry
    {R : Type*} [CommRing R]
    (child parent : AP.Face) :
    xiCoeffIntCast R
        (CAPAPFaceSubstitution.faceSubstitutionEntry child parent) =
      NativeEulerCAPTileFirst.capFaceSubstitutionOver R child parent := by
  change
    xiCoeffIntCast R
        (CAPAPFaceSubstitution.faceSubstitution child parent) = _
  rw [CAPAPFaceSubstitution.faceSubstitution_eq_displayed]
  fin_cases child <;> fin_cases parent <;>
    ext <;>
    simp [xiCoeffIntCast,
      NativeEulerCAPTileFirst.capFaceSubstitutionOver,
      AP.xi, pow_succ, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;>
    ring

/-- The scalar occurrence sum is the displayed CAP substitution entry. -/
theorem occurrenceFaceSubstitutionEntry_eq_capFaceSubstitutionOver
    {R : Type*} [CommRing R]
    (child parent : AP.Face) :
    occurrenceFaceSubstitutionEntry R child parent =
      NativeEulerCAPTileFirst.capFaceSubstitutionOver R child parent := by
  rw [occurrenceFaceSubstitutionEntry_eq_intCast,
    xiCoeffIntCast_faceSubstitutionEntry]

/--
Forget parent and slot labels only after routing: sum every occurrence whose
child has the requested CAP/AP face type.
-/
def coarsenOccurrencePorts
    {R : Type*} [CommRing R]
    (ports : OccurrenceCAPPort (AP.XiCoeff R)) :
    CAPFacePort R :=
  fun child =>
    ∑ occurrence : CAPOccurrence,
      if occurrence.child =
          CAPAPFaceSubstitution.faceMetaTile child then
        ports occurrence
      else
        0

/-- One entry of coarsening can be grouped by its parent face. -/
theorem coarsen_orientedOccurrenceLift_apply
    {R : Type*} [CommRing R]
    (current : CAPFacePort R)
    (child : AP.Face) :
    coarsenOccurrencePorts (orientedOccurrenceLift current) child =
      ∑ parent : AP.Face,
        occurrenceFaceSubstitutionEntry R child parent *
          current parent := by
  unfold coarsenOccurrencePorts orientedOccurrenceLift
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  let parentEquiv : MetaTile ≃ AP.Face :=
    { toFun := CAPAPFaceSubstitution.metaTileFace
      invFun := CAPAPFaceSubstitution.faceMetaTile
      left_inv := CAPAPFaceSubstitution.faceMetaTile_metaTileFace
      right_inv := CAPAPFaceSubstitution.metaTileFace_faceMetaTile }
  rw [← parentEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro parent _
  dsimp only [parentEquiv, Equiv.coe_fn_mk]
  rw [occurrenceFaceSubstitutionEntry]
  rw [CAPAPFaceSubstitution.faceMetaTile_metaTileFace]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro slot _
  by_cases hchild :
      CAPOccurrence.child ⟨parent, slot⟩ =
        CAPAPFaceSubstitution.faceMetaTile child
  · simp [CAPOccurrence.child, CAPOccurrence.orientation,
      CAPOccurrence.parent]
    rfl
  · simp [CAPOccurrence.child, CAPOccurrence.orientation,
      CAPOccurrence.parent]
    rfl

/--
The exact finite factorization of CAP substitution through its labelled
occurrence/detail carrier.
-/
theorem coarsen_orientedOccurrenceLift
    {R : Type*} [CommRing R]
    (current : CAPFacePort R) :
    coarsenOccurrencePorts (orientedOccurrenceLift current) =
      (NativeEulerCAPTileFirst.capFaceSubstitutionOver R).mulVec current := by
  funext child
  rw [coarsen_orientedOccurrenceLift_apply]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro parent _
  rw [occurrenceFaceSubstitutionEntry_eq_capFaceSubstitutionOver]

/-- The same factorization written using the source-authenticated matrix. -/
theorem coarsen_orientedOccurrenceLift_int
    (current : CAPFacePort ℤ) :
    coarsenOccurrencePorts (orientedOccurrenceLift current) =
      CAPAPFaceSubstitution.faceSubstitution.mulVec current := by
  rw [coarsen_orientedOccurrenceLift,
    NativeEulerCAPTileFirst.capFaceSubstitutionOver_int]

/-- Every one of the five Euler roles factors through the same port route. -/
theorem coarsen_orientedOccurrenceLift_eulerCell
    {R : Type*} [CommRing R]
    (cell : NativeEulerCAPTileFirst.EulerCAPCellKind → CAPFacePort R) :
    (fun kind =>
      coarsenOccurrencePorts
        (orientedOccurrenceLift (cell kind))) =
      fun kind =>
        (NativeEulerCAPTileFirst.capFaceSubstitutionOver R).mulVec
          (cell kind) := by
  funext kind
  exact coarsen_orientedOccurrenceLift (cell kind)

end

end NativeEulerCAPFiniteColligation
end AnalyticEEP
end HatHull
end EEPRH
