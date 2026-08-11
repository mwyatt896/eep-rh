import EEPRH.AnalyticEEP.NativeEulerAPReversibleRoleScaleTransfer
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The cotangent/symplectic lift of the reversible Euler--AP transfer

The authenticated Euler Fold is nonlinear, but its tangent at every legal
base state is an exact linear equivalence.  This file performs the canonical
cotangent lift

`(q,p) ↦ (Aq, p ∘ A⁻¹)`

of an arbitrary linear equivalence `A`.  The construction retains the whole
role current `q` and its dual boundary/flux current `p`; it does not collapse
the carrier to a scalar readout.  We prove directly that the canonical
alternating form is preserved and then instantiate the theorem with the
complete five-role Euler Fold tangent.

No spectral parameter, Xi zero, passivity, positivity, or RH statement is
used in this construction.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEulerAPCotangentSymplecticLift

open NativeEulerAPReversibleRoleScaleTransfer

noncomputable section

/-! ## Canonical cotangent carrier -/

/-- A state together with its full algebraic dual current. -/
abbrev CotangentCarrier
    (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :=
  V × Module.Dual R V

/-- The canonical alternating position--momentum pairing. -/
def canonicalCotangentForm
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (left right : CotangentCarrier R V) : R :=
  right.2 left.1 - left.2 right.1

@[simp]
theorem canonicalCotangentForm_self
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (state : CotangentCarrier R V) :
    canonicalCotangentForm state state = 0 := by
  simp [canonicalCotangentForm]

theorem canonicalCotangentForm_swap
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (left right : CotangentCarrier R V) :
    canonicalCotangentForm right left =
      -canonicalCotangentForm left right := by
  simp [canonicalCotangentForm]

/-! ## Functorial cotangent lift -/

/-- The canonical cotangent lift of a linear equivalence. -/
def cotangentLift
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (equivalence : V ≃ₗ[R] V) :
    CotangentCarrier R V ≃ₗ[R] CotangentCarrier R V where
  toFun state :=
    (equivalence state.1,
      equivalence.symm.dualMap state.2)
  invFun state :=
    (equivalence.symm state.1,
      equivalence.dualMap state.2)
  left_inv := by
    intro state
    rcases state with ⟨position, momentum⟩
    apply Prod.ext
    · simp
    · apply LinearMap.ext
      intro vector
      simp
  right_inv := by
    intro state
    rcases state with ⟨position, momentum⟩
    apply Prod.ext
    · simp
    · apply LinearMap.ext
      intro vector
      simp
  map_add' := by
    intro left right
    apply Prod.ext <;> simp
  map_smul' := by
    intro scalar state
    apply Prod.ext <;> simp

/-- The cotangent lift preserves the entire canonical alternating form. -/
theorem cotangentLift_preserves_canonicalForm
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (equivalence : V ≃ₗ[R] V)
    (left right : CotangentCarrier R V) :
    canonicalCotangentForm
        (cotangentLift equivalence left)
        (cotangentLift equivalence right) =
      canonicalCotangentForm left right := by
  simp [canonicalCotangentForm, cotangentLift]

/-- Cotangent lifting respects composition, expressed pointwise. -/
theorem cotangentLift_trans
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (first second : V ≃ₗ[R] V)
    (state : CotangentCarrier R V) :
    cotangentLift (first.trans second) state =
      cotangentLift second (cotangentLift first state) := by
  apply Prod.ext
  · rfl
  · apply LinearMap.ext
    intro vector
    rfl

/-! ## The authenticated five-role Euler Fold lift -/

/-- Position--momentum carrier for all five Euler roles. -/
abbrev EulerRoleCotangentCarrier (R : Type*) [CommRing R] :=
  CotangentCarrier R (ReversibleRoleState R)

/-- Cotangent lift of the exact Euler Fold tangent at a legal base state. -/
def reversibleEulerFoldCotangentLift
    {R : Type*} [CommRing R]
    (base : ReversibleRoleState R) :
    EulerRoleCotangentCarrier R ≃ₗ[R] EulerRoleCotangentCarrier R :=
  cotangentLift (reversibleEulerFoldJacobianEquiv base)

/-- The full Euler position--momentum current is lossless under one Fold. -/
theorem reversibleEulerFoldCotangentLift_symplectic
    {R : Type*} [CommRing R]
    (base : ReversibleRoleState R)
    (left right : EulerRoleCotangentCarrier R) :
    canonicalCotangentForm
        (reversibleEulerFoldCotangentLift base left)
        (reversibleEulerFoldCotangentLift base right) =
      canonicalCotangentForm left right :=
  cotangentLift_preserves_canonicalForm
    (reversibleEulerFoldJacobianEquiv base) left right

/-- The inverse lifted move is the cotangent lift of the inverse tangent. -/
theorem reversibleEulerFoldCotangentLift_inverse
    {R : Type*} [CommRing R]
    (base : ReversibleRoleState R)
    (state : EulerRoleCotangentCarrier R) :
    (reversibleEulerFoldCotangentLift base).symm
        (reversibleEulerFoldCotangentLift base state) = state := by
  simp

end

end NativeEulerAPCotangentSymplecticLift
end AnalyticEEP
end HatHull
end EEPRH
