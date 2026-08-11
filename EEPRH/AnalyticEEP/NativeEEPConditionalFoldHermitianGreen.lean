import EEPRH.AnalyticEEP.NativeEEPConditionalFoldPositiveGreen

/-!
# Hermitian finite Green form of the conditional Hat fibre

The real positive Green face is upgraded to the native complex phase carrier
without adding a spectral or zero-location premise.  The construction is
componentwise in the two real phase coordinates and is therefore manifestly
positive.
-/

namespace EEPRH
namespace HatHull
namespace AnalyticEEP
namespace NativeEEPConditionalFoldHermitianGreen

open NativeEEPSourceAddressedConditionalFold
open NativeEEPConditionalFoldPositiveGreen
open NativeEulerCAPOccurrencePorts
open NativeSpectralEulerHalfPlane
open NativePhaseRationalReservoir
open MetaTile

noncomputable section

/-- Real coordinate field of one native phase-valued Hat field. -/
def slotRealPart (parent : MetaTile) (state : SlotField parent) :
    RealSlotField parent :=
  fun slot => phaseRe (state slot)

/-- Imaginary coordinate field of one native phase-valued Hat field. -/
def slotImagPart (parent : MetaTile) (state : SlotField parent) :
    RealSlotField parent :=
  fun slot => phaseIm (state slot)

/-- Componentwise conditional mean on the native complex phase carrier. -/
def hermitianSlotExpectation (parent : MetaTile)
    (state : SlotField parent) : PhaseScalar :=
  phaseMk
    (realSlotExpectation parent (slotRealPart parent state))
    (realSlotExpectation parent (slotImagPart parent state))

/-- Componentwise detail orthogonal to the constant phase channel. -/
def hermitianSlotDetail (parent : MetaTile)
    (state : SlotField parent) : SlotField parent :=
  fun slot =>
    phaseMk
      (realSlotDetail parent (slotRealPart parent state) slot)
      (realSlotDetail parent (slotImagPart parent state) slot)

/-- Hermitian probability energy on one authenticated finite Hat fibre. -/
def hermitianSlotEnergy (parent : MetaTile)
    (state : SlotField parent) : ℝ :=
  realSlotEnergy parent (slotRealPart parent state) +
    realSlotEnergy parent (slotImagPart parent state)

/-- Positive Hermitian Green energy retained by one coarsening step. -/
def hermitianConditionalGreenEnergy (parent : MetaTile)
    (state : SlotField parent) : ℝ :=
  conditionalGreenEnergy parent (slotRealPart parent state) +
    conditionalGreenEnergy parent (slotImagPart parent state)

@[simp]
theorem hermitianSlotExpectation_re (parent : MetaTile)
    (state : SlotField parent) :
    phaseRe (hermitianSlotExpectation parent state) =
      realSlotExpectation parent (slotRealPart parent state) :=
  rfl

@[simp]
theorem hermitianSlotExpectation_im (parent : MetaTile)
    (state : SlotField parent) :
    phaseIm (hermitianSlotExpectation parent state) =
      realSlotExpectation parent (slotImagPart parent state) :=
  rfl

@[simp]
theorem phaseRe_slotExpectation
    (parent : MetaTile) (state : SlotField parent) :
    phaseRe (slotExpectation parent state) =
      realSlotExpectation parent (slotRealPart parent state) := by
  unfold slotExpectation realSlotExpectation slotRealPart
  have hinv :
      ((Fintype.card (ChildSlot parent) : PhaseScalar)⁻¹) =
        realToPhaseHom
          ((Fintype.card (ChildSlot parent) : ℝ)⁻¹) := by
    calc
      ((Fintype.card (ChildSlot parent) : PhaseScalar)⁻¹) =
          (realToPhaseHom
            (Fintype.card (ChildSlot parent) : ℝ))⁻¹ := by
              rw [map_natCast]
      _ = realToPhaseHom
          ((Fintype.card (ChildSlot parent) : ℝ)⁻¹) := by
            exact (map_inv₀ realToPhaseHom _).symm
  have hsum :
      phaseRe (∑ slot, state slot) =
        ∑ slot, phaseRe (state slot) := by
    induction (Finset.univ : Finset (ChildSlot parent))
        using Finset.induction_on with
    | empty => simp
    | @insert slot slots hslot ih => simp [hslot, ih]
  rw [hinv, realToPhaseHom_apply, phaseRe_mul]
  simp only [phaseRe_mk, phaseIm_mk, zero_mul, sub_zero]
  exact congrArg
    (fun value : ℝ =>
      (Fintype.card (ChildSlot parent) : ℝ)⁻¹ * value)
    hsum

@[simp]
theorem phaseIm_slotExpectation
    (parent : MetaTile) (state : SlotField parent) :
    phaseIm (slotExpectation parent state) =
      realSlotExpectation parent (slotImagPart parent state) := by
  unfold slotExpectation realSlotExpectation slotImagPart
  have hinv :
      ((Fintype.card (ChildSlot parent) : PhaseScalar)⁻¹) =
        realToPhaseHom
          ((Fintype.card (ChildSlot parent) : ℝ)⁻¹) := by
    calc
      ((Fintype.card (ChildSlot parent) : PhaseScalar)⁻¹) =
          (realToPhaseHom
            (Fintype.card (ChildSlot parent) : ℝ))⁻¹ := by
              rw [map_natCast]
      _ = realToPhaseHom
          ((Fintype.card (ChildSlot parent) : ℝ)⁻¹) := by
            exact (map_inv₀ realToPhaseHom _).symm
  have hsum :
      phaseIm (∑ slot, state slot) =
        ∑ slot, phaseIm (state slot) := by
    induction (Finset.univ : Finset (ChildSlot parent))
        using Finset.induction_on with
    | empty => simp
    | @insert slot slots hslot ih => simp [hslot, ih]
  rw [hinv, realToPhaseHom_apply, phaseIm_mul]
  simp only [phaseRe_mk, phaseIm_mk, zero_mul, add_zero]
  exact congrArg
    (fun value : ℝ =>
      (Fintype.card (ChildSlot parent) : ℝ)⁻¹ * value)
    hsum

/-- The componentwise mean is exactly the existing native phase conditional
expectation. -/
theorem hermitianSlotExpectation_eq_slotExpectation
    (parent : MetaTile) (state : SlotField parent) :
    hermitianSlotExpectation parent state =
      slotExpectation parent state := by
  rw [eq_phaseMk_coordinates (slotExpectation parent state)]
  simp [hermitianSlotExpectation]

/-- The componentwise Hermitian detail is the already defined native complex
detail. -/
theorem hermitianSlotDetail_eq_slotDetail
    (parent : MetaTile) (state : SlotField parent) :
    hermitianSlotDetail parent state = slotDetail parent state := by
  funext slot
  unfold hermitianSlotDetail slotDetail
  change
    phaseMk
        (realSlotDetail parent (slotRealPart parent state) slot)
        (realSlotDetail parent (slotImagPart parent state) slot) =
      state slot - slotExpectation parent state
  rw [eq_phaseMk_coordinates (state slot),
    eq_phaseMk_coordinates (slotExpectation parent state)]
  dsimp [realSlotDetail, realSlotConstant, slotRealPart, slotImagPart]
  simp [sub_eq_add_neg]

/-- Exact Hermitian finite Pythagorean/Green decomposition. -/
theorem hermitianSlotEnergy_eq_mean_add_green
    (parent : MetaTile) (state : SlotField parent) :
    hermitianSlotEnergy parent state =
      nativePhaseNormSq (hermitianSlotExpectation parent state) +
        hermitianConditionalGreenEnergy parent state := by
  have hre := realSlotEnergy_eq_mean_add_green
    parent (slotRealPart parent state)
  have him := realSlotEnergy_eq_mean_add_green
    parent (slotImagPart parent state)
  unfold hermitianSlotEnergy hermitianConditionalGreenEnergy
  rw [hre, him]
  simp [nativePhaseNormSq, hermitianSlotExpectation]
  ring

/-- The finite Hermitian conditional Green energy is nonnegative. -/
theorem hermitianConditionalGreenEnergy_nonneg
    (parent : MetaTile) (state : SlotField parent) :
    0 ≤ hermitianConditionalGreenEnergy parent state := by
  unfold hermitianConditionalGreenEnergy
  exact add_nonneg
    (conditionalGreenEnergy_nonneg parent (slotRealPart parent state))
    (conditionalGreenEnergy_nonneg parent (slotImagPart parent state))

/-- Coarsening cannot increase the squared Hermitian visible mean. -/
theorem normSq_hermitianSlotExpectation_le_energy
    (parent : MetaTile) (state : SlotField parent) :
    nativePhaseNormSq (hermitianSlotExpectation parent state) ≤
      hermitianSlotEnergy parent state := by
  rw [hermitianSlotEnergy_eq_mean_add_green]
  exact le_add_of_nonneg_right
    (hermitianConditionalGreenEnergy_nonneg parent state)

/-- The complete parameter-free Hermitian finite Green package. -/
structure HermitianConditionalGreenFace (parent : MetaTile)
    (state : SlotField parent) : Prop where
  pythagorean :
    hermitianSlotEnergy parent state =
      nativePhaseNormSq (hermitianSlotExpectation parent state) +
        hermitianConditionalGreenEnergy parent state
  greenNonnegative :
    0 ≤ hermitianConditionalGreenEnergy parent state
  nativeMean :
    hermitianSlotExpectation parent state = slotExpectation parent state

theorem nativeHermitianConditionalGreenFace
    (parent : MetaTile) (state : SlotField parent) :
    HermitianConditionalGreenFace parent state :=
  ⟨hermitianSlotEnergy_eq_mean_add_green parent state,
    hermitianConditionalGreenEnergy_nonneg parent state,
    hermitianSlotExpectation_eq_slotExpectation parent state⟩

end

end NativeEEPConditionalFoldHermitianGreen
end AnalyticEEP
end HatHull
end EEPRH
