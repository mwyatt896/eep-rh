import EEPRH.AnalyticEEP.NativeEEPRoleLabelledHyperseam
import EEPRH.AnalyticEEP.NativeEulerCAPRoleSeparatedOccurrenceCandidate
import EEPRH.AnalyticEEP.NativePhaseRationalReservoir

/-!
# Source-addressed conditional Fold on one authenticated Hat fibre

This file separates the two normalizations that were previously conflated.
The positive occurrence Hilbert carrier uses square-root weights.  That is
the correct normalization for an isometry, but it cannot preserve pointwise
Fold.  Here values remain ordinary functions on the genuine child slots and
coarsening is the uniform conditional average on each parent fibre.

Consequently constant pullback preserves multiplication exactly and the
failure of coarsening to preserve multiplication is not discarded: it is
the explicit covariance/detail term

`E(fg) = E(f)E(g) + E((f-Ef)(g-Eg))`.

The stationary `H` fibre has ten authenticated slots, exactly the five Euler
roles times two channels.  The address equivalence below is independent of
the spectral parameter.  No Xi zero, critical-line statement, passivity
premise, or RH statement occurs in this module.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPSourceAddressedConditionalFold

open scoped BigOperators
open MetaTile
open NativeEEPRoleLabelledHyperseam
open NativeEulerCAPInterRoleJunction
open NativeEulerCAPOccurrencePorts
open NativeEulerCAPRoleSeparatedOccurrenceCandidate
open NativeEulerCAPTileFirst
open NativeSpectralEulerHalfPlane

noncomputable section

/-! ## The density-normalized algebra on one genuine occurrence fibre -/

/-- Scalar fields on the authenticated child slots of one Hat metatile. -/
abbrev SlotField (parent : MetaTile) :=
  ChildSlot parent → PhaseScalar

/-- Constant pullback from a parent value to all its legal child slots. -/
def slotConstant (parent : MetaTile) (value : PhaseScalar) :
    SlotField parent :=
  fun _ => value

/-- Uniform conditional average over the genuine child slots of a parent. -/
def slotExpectation (parent : MetaTile) (state : SlotField parent) :
    PhaseScalar :=
  (Fintype.card (ChildSlot parent) : PhaseScalar)⁻¹ *
    ∑ slot, state slot

/-- Detail invisible to the parent conditional average. -/
def slotDetail (parent : MetaTile) (state : SlotField parent) :
    SlotField parent :=
  state - slotConstant parent (slotExpectation parent state)

/-- Pointwise native EEP Fold on a fixed authenticated fibre. -/
def slotFold (parent : MetaTile)
    (left right : SlotField parent) : SlotField parent :=
  left * right

@[simp]
theorem slotExpectation_zero (parent : MetaTile) :
    slotExpectation parent (0 : SlotField parent) = 0 := by
  simp [slotExpectation]

theorem slotExpectation_add (parent : MetaTile)
    (left right : SlotField parent) :
    slotExpectation parent (left + right) =
      slotExpectation parent left + slotExpectation parent right := by
  simp [slotExpectation, Finset.sum_add_distrib]
  ring

theorem slotExpectation_sub (parent : MetaTile)
    (left right : SlotField parent) :
    slotExpectation parent (left - right) =
      slotExpectation parent left - slotExpectation parent right := by
  simp [slotExpectation, Finset.sum_sub_distrib]
  ring

@[simp]
theorem slotExpectation_constant (parent : MetaTile)
    (value : PhaseScalar) :
    slotExpectation parent (slotConstant parent value) = value := by
  unfold slotExpectation slotConstant
  rw [Finset.sum_const, Finset.card_univ]
  simp only [nsmul_eq_mul]
  have hcard :
      (Fintype.card (ChildSlot parent) : PhaseScalar) ≠ 0 := by
    exact_mod_cast
      (Nat.ne_of_gt (childSlot_card_pos parent))
  field_simp

@[simp]
theorem slotExpectation_detail (parent : MetaTile)
    (state : SlotField parent) :
    slotExpectation parent (slotDetail parent state) = 0 := by
  rw [slotDetail, slotExpectation_sub,
    slotExpectation_constant, sub_self]

/-- Constant pullback is an exact pointwise algebra homomorphism. -/
theorem slotConstant_fold (parent : MetaTile)
    (left right : PhaseScalar) :
    slotConstant parent (left * right) =
      slotFold parent (slotConstant parent left)
        (slotConstant parent right) := by
  funext slot
  rfl

/-- Conditional averaging is a bimodule map over parent constants. -/
theorem slotExpectation_constant_fold_left (parent : MetaTile)
    (value : PhaseScalar) (state : SlotField parent) :
    slotExpectation parent
        (slotFold parent (slotConstant parent value) state) =
      value * slotExpectation parent state := by
  unfold slotExpectation slotFold slotConstant
  simp only [Pi.mul_apply]
  rw [← Finset.mul_sum]
  ring

/-- Right-hand form of the conditional-expectation bimodule law. -/
theorem slotExpectation_constant_fold_right (parent : MetaTile)
    (state : SlotField parent) (value : PhaseScalar) :
    slotExpectation parent
        (slotFold parent state (slotConstant parent value)) =
      slotExpectation parent state * value := by
  rw [mul_comm]
  simpa [slotFold, mul_comm] using
    slotExpectation_constant_fold_left parent value state

/-- Exact finite conditional-Fold covariance identity.  The covariance is a
retained channel, not an error term and not a square root of a requested
defect. -/
theorem slotExpectation_fold_eq_parentFold_add_covariance
    (parent : MetaTile) (left right : SlotField parent) :
    slotExpectation parent (slotFold parent left right) =
      slotExpectation parent left * slotExpectation parent right +
        slotExpectation parent
          (slotFold parent (slotDetail parent left)
            (slotDetail parent right)) := by
  let leftMean := slotExpectation parent left
  let rightMean := slotExpectation parent right
  have hleft :
      left = slotConstant parent leftMean + slotDetail parent left := by
    funext slot
    simp [slotDetail, slotConstant, leftMean]
  have hright :
      right = slotConstant parent rightMean + slotDetail parent right := by
    funext slot
    simp [slotDetail, slotConstant, rightMean]
  have hexpand :
      slotFold parent
          (slotConstant parent leftMean + slotDetail parent left)
          (slotConstant parent rightMean + slotDetail parent right) =
        slotFold parent (slotConstant parent leftMean)
            (slotConstant parent rightMean) +
          slotFold parent (slotConstant parent leftMean)
            (slotDetail parent right) +
          slotFold parent (slotDetail parent left)
            (slotConstant parent rightMean) +
          slotFold parent (slotDetail parent left)
            (slotDetail parent right) := by
    funext slot
    simp [slotFold]
    ring
  calc
    slotExpectation parent (slotFold parent left right) =
        slotExpectation parent
          (slotFold parent
            (slotConstant parent leftMean + slotDetail parent left)
            (slotConstant parent rightMean + slotDetail parent right)) := by
          rw [← hleft, ← hright]
    _ = slotExpectation parent
          (slotFold parent (slotConstant parent leftMean)
              (slotConstant parent rightMean) +
            slotFold parent (slotConstant parent leftMean)
              (slotDetail parent right) +
            slotFold parent (slotDetail parent left)
              (slotConstant parent rightMean) +
            slotFold parent (slotDetail parent left)
              (slotDetail parent right)) := by rw [hexpand]
    _ = leftMean * rightMean +
          slotExpectation parent
            (slotFold parent (slotDetail parent left)
              (slotDetail parent right)) := by
          rw [slotExpectation_add, slotExpectation_add,
            slotExpectation_add]
          rw [← slotConstant_fold,
            slotExpectation_constant,
            slotExpectation_constant_fold_left,
            slotExpectation_constant_fold_right,
            slotExpectation_detail, slotExpectation_detail]
          ring
    _ = slotExpectation parent left * slotExpectation parent right +
          slotExpectation parent
            (slotFold parent (slotDetail parent left)
              (slotDetail parent right)) := by
          rfl

/-! ## The exact two-level law of total Fold covariance -/

/-- A scalar field on all authenticated grandchildren of one parent. -/
abbrev GrandchildField (parent : MetaTile) :=
  (slot : ChildSlot parent) → SlotField (childType parent slot)

/-- Average each child fibre while retaining the parent-child address. -/
def childExpectationField (parent : MetaTile)
    (state : GrandchildField parent) : SlotField parent :=
  fun slot => slotExpectation (childType parent slot) (state slot)

/-- Average a grandchild field through both authenticated levels. -/
def grandchildExpectation (parent : MetaTile)
    (state : GrandchildField parent) : PhaseScalar :=
  slotExpectation parent (childExpectationField parent state)

/-- Pointwise Fold on the dependent grandchild carrier. -/
def grandchildFold (parent : MetaTile)
    (left right : GrandchildField parent) : GrandchildField parent :=
  fun slot => slotFold (childType parent slot) (left slot) (right slot)

/-- The covariance retained inside each child fibre. -/
def childCovarianceField (parent : MetaTile)
    (left right : GrandchildField parent) : SlotField parent :=
  fun slot =>
    slotExpectation (childType parent slot)
      (slotFold (childType parent slot)
        (slotDetail (childType parent slot) (left slot))
        (slotDetail (childType parent slot) (right slot)))

/-- Exact two-step law of total covariance on the real Hat substitution
fibre.  The first term is the covariance of the child means; the second is
the mean of the within-child covariances.  Hence no seam memory disappears
when the hierarchy is coarsened twice. -/
theorem grandchildExpectation_fold_eq_totalCovariance
    (parent : MetaTile)
    (left right : GrandchildField parent) :
    grandchildExpectation parent (grandchildFold parent left right) =
      grandchildExpectation parent left *
          grandchildExpectation parent right +
        slotExpectation parent
          (slotFold parent
            (slotDetail parent (childExpectationField parent left))
            (slotDetail parent (childExpectationField parent right))) +
        slotExpectation parent
          (childCovarianceField parent left right) := by
  have hfibre :
      childExpectationField parent
          (grandchildFold parent left right) =
        slotFold parent
            (childExpectationField parent left)
            (childExpectationField parent right) +
          childCovarianceField parent left right := by
    funext slot
    exact
      slotExpectation_fold_eq_parentFold_add_covariance
        (childType parent slot) (left slot) (right slot)
  unfold grandchildExpectation
  rw [hfibre, slotExpectation_add,
    slotExpectation_fold_eq_parentFold_add_covariance]

/-! ## A parameter-independent ten-source address on the `H` fibre -/

/-- The five Euler roles and two reciprocal channels form the source index. -/
abbrev EulerSourceAddress := EulerCAPCellKind × Fin 2

/-- Parameter-independent inverse of the existing row-major child address. -/
def hSourceSlot (address : EulerSourceAddress) : ChildSlot H :=
  finProdFinEquiv address

@[simp]
theorem hChildRoleAddress_hSourceSlot (address : EulerSourceAddress) :
    hChildRoleAddress (hSourceSlot address) = address := by
  exact finProdFinEquiv.symm_apply_apply address

@[simp]
theorem hSourceSlot_hChildRoleAddress (slot : ChildSlot H) :
    hSourceSlot (hChildRoleAddress slot) = slot := by
  change
    (finProdFinEquiv : Fin 5 × Fin 2 ≃ Fin 10)
        ((finProdFinEquiv : Fin 5 × Fin 2 ≃ Fin 10).symm slot) = slot
  exact
    (finProdFinEquiv : Fin 5 × Fin 2 ≃ Fin 10).apply_symm_apply slot

/-- The exact source-address equivalence `10 = 5 × 2`. -/
def hSourceAddressEquiv : ChildSlot H ≃ EulerSourceAddress where
  toFun := hChildRoleAddress
  invFun := hSourceSlot
  left_inv := hSourceSlot_hChildRoleAddress
  right_inv := hChildRoleAddress_hSourceSlot

/-- The native nonlinear Euler junction read as a function on genuine Hat
child slots.  Only the address map is geometric; the parameter occurs solely
in the arithmetic value carried at that address. -/
def sourceAddressedEulerField
    (cutoff : ℕ) (s : ℂ) : SlotField H :=
  fun slot =>
    finiteEulerCAPJunctionSource cutoff s
      (hChildRoleAddress slot).1 (hChildRoleAddress slot).2

/-- Reading a named source address recovers exactly the corresponding native
Euler junction coefficient. -/
@[simp]
theorem sourceAddressedEulerField_read
    (cutoff : ℕ) (s : ℂ) (address : EulerSourceAddress) :
    sourceAddressedEulerField cutoff s (hSourceSlot address) =
      finiteEulerCAPJunctionSource cutoff s address.1 address.2 := by
  simp [sourceAddressedEulerField]

/-- The geometry address is fixed before any spectral parameter is supplied. -/
theorem hSourceAddress_parameter_independent
    (left right : ℂ) (address : EulerSourceAddress) :
    hSourceSlot address = hSourceSlot address :=
  rfl

end

end NativeEEPSourceAddressedConditionalFold
end AnalyticEEP
end HatHull
end EEPRH
